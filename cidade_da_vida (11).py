"""Cidade 3D: mundo aberto em Kivy, a pé, de carro ou de moto, com missões.

Celular: joystick à esquerda, arraste à direita para girar a câmera, botões na tela.
Toque no minimapa para abrir o mapa da cidade; o botão MENU tem estatísticas, truques e salvar.
PC: WASD ou setas, E entra/sai, F ataca, Q troca de arma, B loja, M mapa, P menu, Shift corre,
Espaço pula, freia ou abre o paraquedas, R/C sobe e desce, N nitro, H hidráulica, J serviço.
"""
import json
import select
import socket
import struct
import threading
import math
import traceback
import os
import random
import wave
import base64
from array import array

from kivy.app import App
from kivy.clock import Clock
from kivy.core.audio import SoundLoader
from kivy.core.text import Label as CoreLabel
from kivy.core.window import Window
from kivy.graphics import (BindTexture, Callback, ClearBuffers, ClearColor, Color, Ellipse, Fbo, InstructionGroup,
                           Line, Mesh, PopMatrix, PushMatrix, Quad, Rectangle, RenderContext, Rotate, Scale,
                           Translate, Triangle)
from kivy.graphics.opengl import GL_DEPTH_TEST, glDisable, glEnable
from kivy.graphics.texture import Texture
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.gridlayout import GridLayout
from kivy.uix.button import Button
from kivy.uix.label import Label
from kivy.uix.widget import Widget
from kivy.uix.textinput import TextInput

# limites ao seu redor (o trânsito e os pedestres sempre acompanham você): aumente ou diminua à vontade
TRANSITO_CARROS = 10    # carros andando
TRANSITO_MOTOS = 3      # motos andando
PEDESTRES = 10          # pessoas nas calçadas
MAX_CHAMADOS = 3        # veículos extras criados pelos truques

B = 60.0                # tamanho de uma quadra (rua a rua)
N = 7                   # ruas vão de -N a N: mapa de 840 x 840 m
RUA = 6.0               # meia largura da rua
CALC = 3.5              # largura da calçada
LIM = N * B

_s = math.sqrt(0.7 ** 2 + 0.62 ** 2 + 0.35 ** 2)
SOL = (-0.7 / _s, 0.62 / _s, -0.35 / _s)


# ---------------------------------------------------------------- ruas curvas
# Tudo é planejado numa grade reta e depois "entortado" por uma função suave.
def suav(a, b, v):
    t = max(0.0, min(1.0, (v - a) / (b - a)))
    return t * t * (3 - 2 * t)


def curva_x(z):
    return 30 * suav(-200, -110, z) - 30 * suav(60, 150, z)


def curva_z(x):
    return 24 * suav(-90, -10, x) - 36 * suav(180, 280, x)


def mundo(x, z):
    return x + curva_x(z), z + curva_z(x)


def grade(X, Z):
    x, z = X, Z
    for _ in range(6):
        x = X - curva_x(z)
        z = Z - curva_z(x)
    return x, z


# ---------------------------------------------------------------- relevo (coordenadas da grade)
PICOS = ((-330.0, 270.0), (330.0, 270.0))     # montanhas, raio 88 e altura 12


def terreno(x, z):
    """Altura do solo, plana em volta das casas de assalto para elas encaixarem."""
    h = terreno_natural(x, z)
    for i, j in BLOCOS_ASSALTO:
        cx, cz = i * B + B / 2, j * B + B / 2
        dx, dz = abs(x - cx) - 19.0, abs(z - cz) - 8.0        # fora do platô
        if dx < 8.0 and dz < 8.0:
            peso = 1.0 - suav(0.0, 8.0, math.hypot(max(dx, 0.0), max(dz, 0.0)))
            h += (terreno_natural(cx, cz) - h) * peso
    return h


def terreno_natural(x, z):
    """Altura do solo: sobe e desce de leve no mapa todo, mais duas montanhas baixas."""
    borda = suav(0, 110, LIM + RUA - max(abs(x), abs(z)))        # nível do mar na beirada
    h = (2.4 + 1.2 * math.sin(x / 31 + .5) * math.sin(z / 37 + 1.3) + 0.7 * math.sin((x + .6 * z) / 29)
         + 0.5 * math.sin((z - .5 * x) / 23 + 2)) * borda
    for cx, cz in PICOS:
        t = 1 - ((x - cx) ** 2 + (z - cz) ** 2) / 7744
        if t > 0:
            h += 12 * t * t
    return h


def chao_mundo(X, Z):
    return terreno(*grade(X, Z))


def pistas(x):
    """Sem viaduto: nenhuma pista elevada e nenhum pilar."""
    return (), 0.0


def altura_extra(x, z, y):
    """Altura do chão nos morros e no viaduto. Embaixo do viaduto continua no chão."""
    centros, h = pistas(x)
    if h - y < 1.2 and any(abs(z - c) < 2.4 for c in centros):
        return h
    return 0.0


def rumo(x, z, dx, dz):
    ax, az = mundo(x, z)
    bx, bz = mundo(x + dx * .5, z + dz * .5)
    return math.atan2(bx - ax, bz - az)


def dif_ang(a, b):
    return (a - b + math.pi) % math.tau - math.pi


# ---------------------------------------------------------------- traçado
PARQUES = {(1, 1), (-2, -2), (-6, -5), (5, -1), (-4, 1), (-3, 1), (2, -4), (2, -3), (3, 3), (4, 3), (-5, 5)}
PARQUES |= {(0, 4), (0, 5)} | {(i, j) for i in (-7, -6, -5, 4, 5, 6) for j in (3, 4, 5)}
SEM_RUA = {('v', -3, 1), ('h', 2, -3), ('v', 4, 3), ('h', 2, 1)}   # parques grandes: 2 quadras juntas
ESPECIAIS = {(0, 0): 'praca', (-1, 0): 'oficina', (0, -1): 'pizzaria', (-1, -1): 'posto', (0, 1): 'armas',
             (-2, 0): 'roupas', (1, -1): 'lanches', (1, 0): 'hospital', (-2, -1): 'delegacia', (-1, 1): 'casa',
             (2, -1): 'academia', (-3, 0): 'barbeiro', (0, 2): 'bombeiros', (2, 0): 'aeroporto', (2, 1): 'aeroporto'}
NOMES = {'praca': 'PRAÇA CENTRAL', 'oficina': 'OFICINA', 'pizzaria': 'PIZZARIA', 'posto': 'POSTO',
         'armas': 'LOJA DE ARMAS', 'roupas': 'LOJA DE ROUPAS', 'lanches': 'LANCHONETE', 'hospital': 'HOSPITAL',
         'delegacia': 'DELEGACIA', 'casa': 'SUA CASA', 'academia': 'ACADEMIA', 'barbeiro': 'BARBEARIA',
         'bombeiros': 'BOMBEIROS', 'aeroporto': 'AEROPORTO'}
BAIRROS = {'centro': 'CENTRO', 'comercio': 'COMÉRCIO', 'casas': 'BAIRRO DAS CASAS',
           'industria': 'ZONA INDUSTRIAL', 'parque': 'PARQUE', 'praia': 'PRAIA', 'estacionamento': 'ESTACIONAMENTO',
           'quadra': 'QUADRA DE ESPORTES', 'obra': 'CANTEIRO DE OBRAS'}


def tipo_quadra(i, j):
    if (i, j) in ESPECIAIS:
        return ESPECIAIS[(i, j)]
    if (i, j) in PARQUES:
        return 'parque'
    if i <= -6:
        return 'praia'
    if max(abs(i), abs(j)) >= 3 and (i * 7 + j * 11) % 9 < 3:
        return ('estacionamento', 'quadra', 'obra')[(i * 7 + j * 11) % 9]
    if max(abs(i + .5), abs(j + .5)) < 2.6:
        return 'centro'
    if i >= 3 and j <= -4:
        return 'industria'
    return 'comercio' if (i * 3 + j * 5) % 7 < 2 else 'casas'


def tem_rua(a, b, dx, dz):
    na, nb = a + dx, b + dz
    if abs(na) > N or abs(nb) > N or abs(a) > N or abs(b) > N:
        return False
    chave = ('h', min(a, na), b) if dx else ('v', a, min(b, nb))
    return chave not in SEM_RUA


def _fechar_ruas():
    rnd = random.Random(42)
    grau = lambda a, b: sum(tem_rua(a, b, *d) for d in ((1, 0), (-1, 0), (0, 1), (0, -1)))
    for _ in range(90):
        t, a, b = rnd.choice('hv'), rnd.randrange(-N + 1, N - 1), rnd.randrange(-N + 1, N - 1)
        c, d = (a + 1, b) if t == 'h' else (a, b + 1)
        if max(abs(a), abs(b)) >= 3 and (t, a, b) not in SEM_RUA and grau(a, b) > 2 and grau(c, d) > 2:
            SEM_RUA.add((t, a, b))


_fechar_ruas()


def fazer_palmeira():
    m = Malha()
    for k in range(5):
        m.cil(k * k * .05, k * 1.1, 0, .24 - k * .025, 1.15, (.9, .75, .55), tile=MADEIRA, lados=6, tampa=False)
    for k in range(7):
        c, d = math.cos(k * .9), math.sin(k * .9)
        m.face([(.8, 5.5, 0), (.8 + c * 1.5 - d * .5, 6.0, d * 1.5 + c * .5), (.8 + c * 3.2, 4.8, d * 3.2),
                (.8 + c * 1.5 + d * .5, 6.0, d * 1.5 - c * .5)], [(.5, .5)] * 4, (.2, .55, .15), fora=(0, 1, 0))
    return m


RAMPAS = [(i, j) for i in range(-N, N) for j in range(-N, N) if tipo_quadra(i, j) == 'estacionamento']


# ---------------------------------------------------------------- texturas
# Atlas 4x4 de 128 px: cor + canal alfa (vidro, recorte das folhas, traços do rosto).
RUA_T, ASFALTO, FAIXA, CALCADA, GRAMA, TIJOLO, VIDRO, REBOCO = range(8)
LOJA, LAJE, TELHA, MADEIRA, FOLHAS, ROSTOS, BRANCO, AGUA = range(8, 16)


class Tela:
    def __init__(self, rnd, cor=(255, 255, 255), ruido=0, a=255):
        self.rnd = rnd
        self.d = bytearray(128 * 128 * 4)
        self.ret(0, 0, 128, 128, cor, a, ruido)

    def ponto(self, x, y, cor, a=255):
        k = (y * 128 + x) * 4
        self.d[k:k + 4] = bytes((cor[0], cor[1], cor[2], a))

    def ret(self, x0, y0, x1, y1, cor, a=255, ruido=0):
        r = self.rnd.random
        for y in range(max(0, y0), min(128, y1)):
            if not ruido:
                k = (y * 128 + max(0, x0)) * 4
                n = min(128, x1) - max(0, x0)
                self.d[k:k + n * 4] = bytes((cor[0], cor[1], cor[2], a)) * n
                continue
            for x in range(max(0, x0), min(128, x1)):
                v = int((r() - .5) * ruido)
                self.ponto(x, y, [min(255, max(0, c + v)) for c in cor], a)

    def elipse(self, cx, cy, rx, ry, cor, a=255):
        for y in range(max(0, int(cy - ry)), min(128, int(cy + ry) + 1)):
            t = 1 - ((y - cy) / ry) ** 2
            if t > 0:
                w = rx * math.sqrt(t)
                self.ret(int(cx - w), y, int(cx + w) + 1, y + 1, cor, a)


def janela(t, x0, y0, x1, y1, moldura=(225, 222, 212)):
    t.ret(x0 - 5, y0 - 5, x1 + 5, y1 + 5, moldura)
    t.ret(x0, y0, x1, y1, (50, 70, 100), 0)
    xm, ym = (x0 + x1) // 2, y0 + (y1 - y0) * 2 // 3
    t.ret(xm - 2, y0, xm + 2, y1, moldura)
    t.ret(x0, ym - 2, x1, ym + 2, moldura)
    t.ret(x0 - 9, y0 - 10, x1 + 9, y0 - 4, (180, 176, 168))


def pintar_azulejos():
    rnd = random.Random(11)
    T = []
    # rua: bordas brancas e faixa dupla amarela
    t = Tela(rnd, (66, 66, 72), 16)
    t.ret(5, 0, 9, 128, (200, 200, 195), 255, 30)
    t.ret(119, 0, 123, 128, (200, 200, 195), 255, 30)
    t.ret(59, 0, 62, 128, (225, 175, 30), 255, 25)
    t.ret(66, 0, 69, 128, (225, 175, 30), 255, 25)
    T.append(t)
    T.append(Tela(rnd, (66, 66, 72), 16))
    t = Tela(rnd, (66, 66, 72), 16)                                  # faixa de pedestres
    for u in range(8, 120, 20):
        t.ret(u, 26, u + 11, 106, (215, 215, 210), 255, 22)
    T.append(t)
    t = Tela(rnd, (158, 152, 142), 14)                               # calçada
    for k in range(0, 128, 32):
        t.ret(k, 0, k + 2, 128, (108, 104, 96))
        t.ret(0, k, 128, k + 2, (108, 104, 96))
    T.append(t)
    t = Tela(rnd, (76, 122, 48), 34)                                 # grama
    for _ in range(500):
        x, y = rnd.randrange(127), rnd.randrange(123)
        t.ret(x, y, x + 1, y + rnd.randrange(3, 6), rnd.choice([(108, 156, 62), (54, 98, 36), (128, 160, 70)]))
    T.append(t)
    t = Tela(rnd, (190, 180, 170))                                   # tijolo com janela
    for f in range(16):
        for x in range(-16 if f % 2 else 0, 128, 32):
            v = rnd.randrange(-18, 19)
            t.ret(x + 1, f * 8 + 1, x + 31, f * 8 + 7, (166 + v, 82 + v // 2, 60 + v // 2), 255, 16)
    janela(t, 36, 36, 92, 104)
    T.append(t)
    t = Tela(rnd, (60, 85, 120), 0, 0)                               # torre de vidro
    for y in range(24, 128):
        t.ret(0, y, 128, y + 1, (40 + y // 5, 62 + y // 4, 96 + y // 3), 0)
    t.ret(0, 0, 128, 24, (176, 180, 188), 255, 8)
    t.ret(0, 0, 5, 128, (190, 194, 200))
    t.ret(62, 24, 66, 128, (150, 154, 162))
    T.append(t)
    t = Tela(rnd, (232, 226, 212), 10)                               # reboco com venezianas
    janela(t, 40, 38, 88, 100, (245, 243, 236))
    for x0 in (16, 94):
        t.ret(x0, 34, x0 + 18, 104, (60, 120, 100))
        for y in range(38, 102, 7):
            t.ret(x0 + 2, y, x0 + 16, y + 3, (42, 88, 74))
    T.append(t)
    t = Tela(rnd, (92, 78, 70), 8)                                   # vitrine de loja
    t.ret(8, 10, 80, 88, (60, 78, 100), 0)
    t.ret(42, 10, 46, 88, (40, 34, 32))
    t.ret(88, 0, 120, 90, (58, 38, 26))
    t.ret(93, 40, 115, 84, (60, 80, 104), 0)
    t.elipse(94, 32, 3, 3, (230, 190, 70))
    t.ret(0, 98, 128, 122, (190, 52, 44), 255, 10)
    x = 14
    while x < 108:
        w = rnd.randrange(5, 11)
        t.ret(x, 103, x + w, 117, (250, 240, 220))
        t.ret(x + 2, 108, x + w - 2, 112, (190, 52, 44))
        x += w + 4
    T.append(t)
    t = Tela(rnd, (138, 136, 132), 26)                               # laje
    T.append(t)
    t = Tela(rnd, (172, 78, 48), 12)                                 # telhas
    for f in range(8):
        t.ret(0, f * 16, 128, f * 16 + 3, (92, 40, 26))
        for x in range(8 if f % 2 else 0, 128, 16):
            t.ret(x, f * 16 + 3, x + 2, f * 16 + 16, (112, 50, 32))
            t.ret(x + 6, f * 16 + 4, x + 10, f * 16 + 16, (200, 100, 62))
    T.append(t)
    t = Tela(rnd, (120, 82, 50), 18)                                 # madeira
    for _ in range(60):
        x, y = rnd.randrange(126), rnd.randrange(100)
        t.ret(x, y, x + 2, y + rnd.randrange(14, 50), (78, 50, 30))
    T.append(t)
    t = Tela(rnd, (50, 100, 30), 0, 0)                               # folhas (alfa)
    for _ in range(330):
        t.elipse(rnd.randrange(128), rnd.randrange(128), rnd.uniform(4, 8), rnd.uniform(3, 6),
                 rnd.choice([(62, 126, 36), (86, 150, 44), (44, 98, 30), (118, 170, 56)]))
    T.append(t)
    t = Tela(rnd, (200, 150, 120), 0, 0)                             # 4 rostos de 64 px
    for q in range(4):
        ox, oy = (q % 2) * 64, (q // 2) * 64
        sobr = (52, 32, 20)
        for dx in (21, 43):
            t.elipse(ox + dx, oy + 33, 7, 5, (250, 248, 242))
            t.elipse(ox + dx, oy + 33, 3.6, 4, (60, 100, 150) if q == 1 else (58, 34, 18))
            t.elipse(ox + dx, oy + 33, 1.6, 2, (12, 8, 8))
            t.ret(ox + dx - 8, oy + 40, ox + dx + 8, oy + 43, sobr)
            if q == 1:
                t.ret(ox + dx - 8, oy + 37, ox + dx + 8, oy + 39, (20, 12, 10))
        t.ret(ox + 30, oy + 22, ox + 35, oy + 31, (150, 96, 74), 150)
        t.ret(ox + 28, oy + 21, ox + 37, oy + 23, (130, 80, 62), 210)
        boca = (190, 50, 70) if q == 1 else (132, 62, 54)
        t.ret(ox + 24, oy + 12, ox + 41, oy + 16, boca)
        t.ret(ox + 21, oy + 15, ox + 25, oy + 17, boca)
        t.ret(ox + 40, oy + 15, ox + 44, oy + 17, boca)
        if q == 2:                                                    # barba
            t.elipse(ox + 32, oy + 8, 20, 9, (60, 40, 26))
            t.ret(ox + 22, oy + 17, ox + 43, oy + 21, (60, 40, 26))
            t.ret(ox + 25, oy + 12, ox + 40, oy + 15, boca)
        if q == 3:                                                    # óculos
            for dx in (21, 43):
                for x0, y0, x1, y1 in ((-10, -8, 10, -6), (-10, 6, 10, 8), (-10, -8, -8, 8), (8, -8, 10, 8)):
                    t.ret(ox + dx + x0, oy + 33 + y0, ox + dx + x1, oy + 33 + y1, (24, 24, 30))
            t.ret(ox + 30, oy + 35, ox + 34, oy + 37, (24, 24, 30))
    T.append(t)
    T.append(Tela(rnd))
    t = Tela(rnd, (38, 96, 130), 14)                                 # água
    for _ in range(90):
        x, y = rnd.randrange(110), rnd.randrange(126)
        t.ret(x, y, x + rnd.randrange(8, 18), y + 2, (96, 160, 186))
    T.append(t)
    return T


def criar_textura(tam, dados, filtro='linear'):
    tex = Texture.create(size=(tam, tam), colorfmt='rgba')

    def enviar(tx):
        tx.blit_buffer(dados, colorfmt='rgba', bufferfmt='ubyte')

    enviar(tex)
    tex.add_reload_observer(enviar)      # Android: recarrega ao voltar para o app
    tex.mag_filter = tex.min_filter = filtro
    return tex


def gerar_atlas():
    azulejos = pintar_azulejos()
    cor = bytearray(512 * 512 * 4)
    borrado = bytearray(64 * 64 * 4)
    normais = bytearray(256 * 256 * 4)
    relevo = {RUA_T: .6, ASFALTO: .9, FAIXA: .6, CALCADA: 1.6, GRAMA: 1.0, TIJOLO: 1.8, REBOCO: 1.0,
              LOJA: .6, LAJE: .8, TELHA: 2.0, MADEIRA: 1.5, VIDRO: .3}
    for n, t in enumerate(azulejos):
        ox, oy = n % 4, n // 4
        for y in range(128):
            k = ((oy * 128 + y) * 512 + ox * 128) * 4
            cor[k:k + 512] = t.d[y * 512:y * 512 + 512]
        for y in range(16):                                           # versão borrada (longe)
            for x in range(16):
                soma = [0, 0, 0, 0]
                for yy in range(y * 8, y * 8 + 8, 2):
                    for xx in range(x * 8, x * 8 + 8, 2):
                        p = (yy * 128 + xx) * 4
                        for c in range(4):
                            soma[c] += t.d[p + c]
                p = ((oy * 16 + y) * 64 + ox * 16 + x) * 4
                borrado[p:p + 4] = bytes(s // 16 for s in soma)
        alt = [t.d[((y * 2) * 128 + x * 2) * 4 + 1] / 255 for y in range(64) for x in range(64)]
        f = relevo.get(n, 0)
        for y in range(64):                                           # mapa de normais
            for x in range(64):
                dx = (alt[y * 64 + (x + 1) % 64] - alt[y * 64 + (x - 1) % 64]) * f
                dy = (alt[((y + 1) % 64) * 64 + x] - alt[((y - 1) % 64) * 64 + x]) * f
                m = math.sqrt(dx * dx + dy * dy + 1)
                p = ((oy * 64 + y) * 256 + ox * 64 + x) * 4
                normais[p:p + 4] = bytes((int((.5 - dx / m * .5) * 255), int((.5 - dy / m * .5) * 255), 255, 255))
    return criar_textura(512, bytes(cor)), criar_textura(256, bytes(normais)), criar_textura(64, bytes(borrado))


# ---------------------------------------------------------------- geometria
FMT = [(b'vPos', 3, 'float'), (b'vNor', 3, 'float'), (b'vUV', 2, 'float'), (b'vCor', 3, 'float'),
       (b'vInfo', 3, 'float')]
# materiais
FOSCO, ASFALTO_M, PINTURA, FACHADA, LUZ, FOLHA, POEIRA, ROSTO, REFLEXIVO, SOMBRA_M, FEIXE, AGUA_M, LETREIRO, SIRENE, FUMACA, FOGO, CHUVA_M, RASTRO_M, RESPINGO_M, RESSACA_M = range(20)
DA_INSTANCIA = (-1.0, 0.0, 0.0)     # cor que vem de cada instância


DETALHE = 1.0      # quão redondo é tudo; se o celular engasgar, use 1.0


class Malha:
    def __init__(self, entortar=False):
        self.lotes, self.v, self.i = [], [], []
        self.entortar = entortar
        self.nivel = None      # altura fixa: deixa os prédios em pé e nivelados
        self._meshes = None

    def face(self, pts, uvs, cor, mat=FOSCO, tile=BRANCO, anim=0, ns=None, fora=None):
        if len(self.i) > 64000:
            self.fechar()
        if self.entortar:
            pts = [(p[0] + curva_x(p[2]), p[1] + (terreno(p[0], p[2]) if self.nivel is None else self.nivel), p[2] + curva_z(p[0])) for p in pts]
        if ns is None:
            a, b, c = pts[0], pts[1], pts[2]
            ux, uy, uz = b[0] - a[0], b[1] - a[1], b[2] - a[2]
            c = pts[-1] if len(pts) > 3 else c
            vx, vy, vz = c[0] - a[0], c[1] - a[1], c[2] - a[2]
            nx, ny, nz = uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx
            if fora and nx * fora[0] + ny * fora[1] + nz * fora[2] < 0:
                nx, ny, nz = -nx, -ny, -nz
            m = math.sqrt(nx * nx + ny * ny + nz * nz) or 1
            ns = [(nx / m, ny / m, nz / m)] * len(pts)
        k = len(self.v) // 14
        for p, uv, n in zip(pts, uvs, ns):
            self.v += (p[0], p[1], p[2], n[0], n[1], n[2], uv[0], uv[1], cor[0], cor[1], cor[2], mat, tile, anim)
        for t in range(1, len(pts) - 1):
            self.i += (k, k + t, k + t + 1)

    def chao(self, x0, z0, x1, z1, y, tile, cor=(1, 1, 1), mat=FOSCO, rep=4.0, passo=6.0):
        nx, nz = max(1, round((x1 - x0) / passo)), max(1, round((z1 - z0) / passo))
        dx, dz = (x1 - x0) / nx, (z1 - z0) / nz
        for a in range(nx):
            for b in range(nz):
                xa, za = x0 + a * dx, z0 + b * dz
                p = [(xa, y, za), (xa + dx, y, za), (xa + dx, y, za + dz), (xa, y, za + dz)]
                u0, v0 = (a * dx / rep) % 1, (b * dz / rep) % 1
                uv = [(u0, v0), (u0 + dx / rep, v0), (u0 + dx / rep, v0 + dz / rep), (u0, v0 + dz / rep)]
                self.face(p, uv, cor, mat, tile, fora=(0, 1, 0))

    def caixa(self, x, y, z, lx, ly, lz, cor, mat=FOSCO, tile=BRANCO, anim=0, rep=(3.0, 3.0), topo=True,
              tile_topo=None, cor_topo=None):
        a, c = lx / 2, lz / 2
        cantos = [(x - a, z - c), (x + a, z - c), (x + a, z + c), (x - a, z + c)]
        foras = [(0, 0, -1), (1, 0, 0), (0, 0, 1), (-1, 0, 0)]
        for k in range(4):
            (ax, az), (bx, bz) = cantos[k], cantos[(k + 1) % 4]
            comp = lx if k % 2 == 0 else lz
            partes = max(1, math.ceil(comp / 9)) if self.entortar else 1
            for s in range(partes):
                t0, t1 = s / partes, (s + 1) / partes
                p0 = (ax + (bx - ax) * t0, az + (bz - az) * t0)
                p1 = (ax + (bx - ax) * t1, az + (bz - az) * t1)
                pts = [(p0[0], y, p0[1]), (p1[0], y, p1[1]), (p1[0], y + ly, p1[1]), (p0[0], y + ly, p0[1])]
                if rep:
                    u0, u1, v1 = comp * t0 / rep[0], comp * t1 / rep[0], ly / rep[1]
                else:
                    u0, u1, v1 = .01, .99, .99
                self.face(pts, [(u0, 0), (u1, 0), (u1, v1), (u0, v1)], cor, mat, tile, anim, fora=foras[k])
        if topo:
            tt = tile if tile_topo is None else tile_topo
            ct = cor if cor_topo is None else cor_topo
            px = max(1, math.ceil(lx / 9)) if self.entortar else 1
            pz = max(1, math.ceil(lz / 9)) if self.entortar else 1
            for i in range(px):
                for j in range(pz):
                    xa, xb = x - a + lx * i / px, x - a + lx * (i + 1) / px
                    za, zb = z - c + lz * j / pz, z - c + lz * (j + 1) / pz
                    pts = [(xa, y + ly, za), (xb, y + ly, za), (xb, y + ly, zb), (xa, y + ly, zb)]
                    self.face(pts, [(0, 0), (.99, 0), (.99, .99), (0, .99)], ct, FOSCO if mat == FACHADA else mat,
                              tt, anim, fora=(0, 1, 0))

    def cil(self, x, y, z, r, h, cor, mat=FOSCO, tile=BRANCO, anim=0, lados=8, r2=None, achatar=1.0,
            eixo='y', tampa=True):
        r2 = r if r2 is None else r2
        if lados >= 6:
            lados = round(lados * DETALHE)
        anel = [(math.cos(math.tau * k / lados), math.sin(math.tau * k / lados)) for k in range(lados + 1)]

        def pt(c, s, t, raio):
            if eixo == 'x':
                return (x + t, y + c * raio, z + s * raio)
            return (x + c * raio, y + t, z + s * raio * achatar)

        def nor(c, s):
            return (0, c, s) if eixo == 'x' else (c, 0, s)

        for k in range(lados):
            (c0, s0), (c1, s1) = anel[k], anel[k + 1]
            u0, u1 = k / lados * 2, (k + 1) / lados * 2
            self.face([pt(c0, s0, 0, r), pt(c1, s1, 0, r), pt(c1, s1, h, r2), pt(c0, s0, h, r2)],
                      [(u0, 0), (u1, 0), (u1, h / 2), (u0, h / 2)], cor, mat, tile, anim,
                      ns=None if self.entortar else [nor(c0, s0), nor(c1, s1), nor(c1, s1), nor(c0, s0)],
                      fora=nor(c0, s0))
        if tampa:
            for t, raio, sinal in ((0, r, -1), (h, r2, 1)):
                pts = [pt(c, s, t, raio) for c, s in anel[:lados]]
                self.face(pts, [(.5 + c * .49, .5 + s * .49) for c, s in anel[:lados]], cor, mat, tile, anim,
                          fora=(sinal, 0, 0) if eixo == 'x' else (0, sinal, 0))

    def esf(self, cx, cy, cz, rx, ry, rz, cor, mat=FOSCO, tile=BRANCO, anim=0, nu=10, nv=6,
            lon=(-math.pi, math.pi), lat=(-math.pi / 2, math.pi / 2), uvf=None):
        nu, nv = round(nu * DETALHE), round(nv * DETALHE)
        def pt(i, j):
            lo = lon[0] + (lon[1] - lon[0]) * i / nu
            la = lat[0] + (lat[1] - lat[0]) * j / nv
            n = (math.cos(la) * math.sin(lo), math.sin(la), math.cos(la) * math.cos(lo))
            p = (cx + rx * n[0], cy + ry * n[1], cz + rz * n[2])
            uv = uvf(p) if uvf else (i / nu * 3, j / nv * 2)
            return p, uv, n

        for i in range(nu):
            for j in range(nv):
                q = [pt(i, j), pt(i + 1, j), pt(i + 1, j + 1), pt(i, j + 1)]
                self.face([a[0] for a in q], [a[1] for a in q], cor, mat, tile, anim,
                          ns=None if self.entortar else [a[2] for a in q], fora=q[0][2])

    def perfil(self, pontos, l0, l1, cor, mat=PINTURA):
        """Extrusão lateral (carroceria): pontos (z, y); largura l0 embaixo, l1 em cima."""
        ys = [p[1] for p in pontos]
        y0, y1 = min(ys), max(ys)

        def meia(y):
            return (l0 + (l1 - l0) * (y - y0) / (y1 - y0)) / 2

        cz = sum(p[0] for p in pontos) / len(pontos)
        cy = sum(ys) / len(ys)
        for lado in (-1, 1):
            self.face([(lado * meia(y), y, z) for z, y in pontos], [(.5, .5)] * len(pontos), cor, mat,
                      fora=(lado, 0, 0))
        for k, (za, ya) in enumerate(pontos):
            zb, yb = pontos[(k + 1) % len(pontos)]
            self.face([(-meia(ya), ya, za), (meia(ya), ya, za), (meia(yb), yb, zb), (-meia(yb), yb, zb)],
                      [(.5, .5)] * 4, cor, mat, fora=(0, (ya + yb) / 2 - cy, (za + zb) / 2 - cz))

    def disco_sombra(self, lx, lz, y=.05):
        self.face([(-lx / 2, y, -lz / 2), (lx / 2, y, -lz / 2), (lx / 2, y, lz / 2), (-lx / 2, y, lz / 2)],
                  [(0, 0), (1, 0), (1, 1), (0, 1)], (0, 0, 0), SOMBRA_M, fora=(0, 1, 0))

    def fechar(self):
        if self.i:
            self.lotes.append((self.v, self.i))
        self.v, self.i = [], []

    def meshes(self):
        """Um só conjunto de Mesh na placa, desenhado várias vezes (uma por instância)."""
        if self._meshes is None:
            self.fechar()
            self._meshes = [Mesh(vertices=v, indices=i, fmt=FMT, mode='triangles') for v, i in self.lotes]
            self.lotes = []
        return self._meshes


# ---------------------------------------------------------------- personagens
def cabeca(m, y, z, pele, cabelo, estilo, rosto):
    u0, v0 = (rosto % 2) * .5, (rosto // 2) * .5

    def uv(p):
        return (u0 + (p[0] / .34 + .5) * .49 + .002, v0 + ((p[1] - y) / .40 + .5) * .49 + .002)

    m.cil(0, y - .25, z, .065, .1, pele, lados=6, tampa=False)
    m.esf(0, y, z, .17, .2, .17, pele, ROSTO, ROSTOS, nu=8, nv=8, lon=(-math.pi / 2, math.pi / 2), uvf=uv)
    m.esf(0, y, z, .17, .2, .17, pele, nu=8, nv=6, lon=(math.pi / 2, math.pi * 1.5))
    for x in (-.17, .17):
        m.esf(x, y - .01, z, .03, .05, .035, pele, nu=5, nv=3)
    if estilo == 'capacete':
        m.esf(0, y + .03, z - .01, .215, .22, .225, cabelo, PINTURA, nu=10, nv=4, lat=(.15, math.pi / 2))
        m.esf(0, y, z - .02, .21, .22, .215, cabelo, PINTURA, nu=8, nv=5, lon=(math.pi * .42, math.pi * 1.58),
              lat=(-.7, .2))
        return
    if estilo == 'careca':
        return
    m.esf(0, y + .035, z - .012, .185, .18, .188, cabelo, nu=10, nv=4, lat=(.34, math.pi / 2))
    baixo = -1.25 if estilo == 'longo' else -.35
    larg = .21 if estilo == 'longo' else .182
    m.esf(0, y, z - .018, larg, .215, .19, cabelo, nu=8, nv=5, lon=(math.pi * .53, math.pi * 1.47),
          lat=(baixo, .5))
    if estilo == 'bone':
        m.esf(0, y + .055, z - .005, .19, .17, .195, (.85, .08, .06), nu=10, nv=4, lat=(.25, math.pi / 2))
        m.caixa(0, y + .095, z + .2, .2, .025, .14, (.85, .08, .06))


def tronco(m, y, z, camisa, pele, sentado=False, mira=None):
    m.cil(0, y, z, .19, .26, camisa, lados=10, r2=.2, achatar=.64, tampa=False)
    m.cil(0, y + .26, z, .2, .22, camisa, lados=10, r2=.25, achatar=.62, tampa=False)
    m.esf(0, y + .48, z, .25, .09, .155, camisa, nu=10, nv=3, lat=(0, math.pi / 2))
    for lado, anim in ((-1, 3), (1, 4)):
        if sentado:
            m.caixa(lado * .28, y + .22, z + .16, .11, .11, .34, camisa)
            m.esf(lado * .28, y + .27, z + .38, .065, .065, .07, pele, nu=6, nv=4)
            m.cil(lado * .27, y + .24, z, .065, .24, camisa, lados=6, r2=.08)
        else:
            x = lado * .31
            m.cil(x, y - .06, z, .05, .26, pele, anim=anim, lados=6, r2=.06)
            m.cil(x, y + .2, z, .068, .28, camisa, anim=anim, lados=6, r2=.085)
            m.esf(x, y - .1, z, .058, .07, .058, pele, anim=anim, nu=6, nv=4)
            if mira and mira != 'soco' and lado == 1:
                longo = {'pistola': .24, 'smg': .42}.get(mira, .62)
                m.caixa(x, y - .1 - longo, z, .06, longo, .09, (.03, .03, .035), REFLEXIVO, anim=anim)
                m.caixa(x, y - .15, z - .1, .05, .07, .15, (.03, .03, .035), anim=anim)


def boneco(pele, calca, cabelo, estilo, rosto, camisa=DA_INSTANCIA, sapato=(.05, .04, .04), mira=None,
           saia=False, extra=()):
    m = Malha()
    m.disco_sombra(.9, .9, .02)
    perna = pele if saia else calca
    for x, anim in ((-.11, 1), (.11, 2)):
        m.cil(x, .1, 0, .06, .4, perna, anim=anim, lados=9, r2=.085)        # canela
        m.esf(x, .5, 0, .086, .08, .086, perna, anim=anim, nu=8, nv=4)      # joelho
        m.cil(x, .5, 0, .085, .42, perna, anim=anim, lados=9, r2=.11)       # coxa
        m.caixa(x, .025, .045, .14, .1, .24, sapato, anim=anim)
        m.esf(x, .07, .17, .07, .055, .08, sapato, anim=anim, nu=8, nv=4)   # bico
        m.caixa(x, 0, .055, .16, .03, .29, (.75, .73, .7), anim=anim)       # sola
    if saia:
        m.cil(0, .62, 0, .27, .38, calca, lados=12, r2=.2, achatar=.7, tampa=False)
    m.cil(0, .86, 0, .2, .14, calca, lados=12, achatar=.62)
    m.cil(0, .965, 0, .197, .045, (.08, .05, .03), lados=12, achatar=.65, tampa=False)
    m.caixa(0, .965, .13, .06, .045, .015, (.8, .65, .2))                   # fivela
    tronco(m, .99, 0, camisa, pele, mira=mira)
    for x in (-.25, .25):
        m.esf(x, 1.47, 0, .1, .085, .1, camisa, nu=8, nv=5)                 # ombros
    cabeca(m, 1.73, 0, pele, cabelo, estilo, rosto)
    m.esf(0, 1.71, .172, .024, .038, .03, pele, nu=6, nv=4)                 # nariz
    if 'oculos' in extra:
        for x in (-.06, .06):
            m.caixa(x, 1.74, .178, .075, .045, .012, (.02, .02, .03), REFLEXIVO)
        m.caixa(0, 1.772, .178, .2, .012, .012, (.02, .02, .03))
    if 'barba' in extra:
        m.esf(0, 1.615, .08, .11, .075, .095, cabelo, nu=8, nv=5)
    if 'mochila' in extra:
        m.caixa(0, 1.08, -.22, .32, .38, .15, (.1, .25, .15))
    for x in (-.165, .165):                                                 # orelhas
        m.esf(x, 1.73, 0, .025, .045, .03, pele, nu=6, nv=4)
    for x, anim in ((-.11, 1), (.11, 2)):                                   # cadarços e bolsos
        m.caixa(x, .126, .09, .07, .008, .08, (.85, .85, .85), anim=anim)
        m.caixa(x, .63, -.098, .08, .1, .012, (.1, .1, .12), anim=anim)
    return m


def piloto(pele, calca, camisa, capacete, rosto):
    """Personagem sentado na moto."""
    m = Malha()
    for x in (-.14, .14):
        m.caixa(x, .78, -.08, .15, .16, .5, calca)
        m.caixa(x * 1.45, .36, .17, .13, .5, .14, calca)
        m.caixa(x * 1.45, .27, .23, .14, .11, .24, (.05, .04, .04))
    m.cil(0, .8, -.28, .2, .15, calca, lados=10, achatar=.7)
    tronco(m, .93, -.2, camisa, pele, sentado=True)
    cabeca(m, 1.66, -.17, pele, capacete, 'capacete', rosto)
    return m


PELES = [(.95, .7, .52), (.72, .48, .32), (.45, .28, .17), (.98, .77, .62), (.6, .38, .24)]
CAMISAS = [(.8, .1, .08), (.05, .25, .75), (.9, .65, .05), (.1, .55, .2), (.85, .85, .85), (.55, .1, .6),
           (.05, .05, .06), (.95, .4, .55), (.05, .55, .6)]


def fazer_pedestres():
    base = [(0, (.06, .09, .2), (.1, .05, .02), 'curto', 0, False, ('oculos',)),
            (1, (.1, .1, .1), (.04, .02, .01), 'longo', 1, True, ()),
            (2, (.3, .25, .18), (.02, .02, .02), 'curto', 2, False, ('barba',)),
            (3, (.08, .15, .35), (.75, .55, .2), 'longo', 1, False, ('mochila',)),
            (4, (.15, .15, .17), (.3, .3, .3), 'careca', 3, False, ('barba', 'oculos')),
            (0, (.35, .3, .22), (.35, .15, .05), 'bone', 0, False, ('mochila',)),
            (2, (.55, .08, .2), (.03, .02, .02), 'longo', 1, True, ('oculos',)),
            (1, (.12, .1, .08), (.08, .04, .02), 'curto', 3, False, ())]
    return [boneco(PELES[p], c, cab, e, r, saia=sa, extra=ex) for p, c, cab, e, r, sa, ex in base]


def carroceria(tipo):
    m = Malha()
    tinta = {'taxi': (.95, .68, .02), 'policia': (.9, .9, .93)}.get(tipo, DA_INSTANCIA)
    preto, cromo, vidro = (.02, .02, .022), (.62, .64, .68), (.05, .08, .13)
    m.disco_sombra(2.7, 5.2)
    if tipo == 'suv':
        baixo = [(-2.15, .4), (2.1, .4), (2.22, .7), (2.05, .98), (1.05, 1.14), (-2.15, 1.16)]
        cab = [(-2.1, 1.14), (.98, 1.14), (.42, 1.82), (-1.98, 1.82)]
    elif tipo == 'hatch':
        baixo = [(-1.92, .36), (2.05, .36), (2.18, .62), (2.0, .86), (1.0, 1.0), (-1.95, 1.02)]
        cab = [(-1.9, 1.0), (.95, 1.0), (.22, 1.58), (-1.65, 1.58)]
    elif tipo == 'picape':
        baixo = [(-2.3, .42), (2.15, .42), (2.27, .72), (2.08, .98), (1.05, 1.1), (-2.3, 1.02)]
        cab = [(-.45, 1.06), (1.0, 1.06), (.45, 1.76), (-.4, 1.76)]
    else:
        baixo = [(-2.18, .36), (2.15, .36), (2.27, .62), (2.05, .86), (1.0, .99), (-1.45, 1.01), (-2.2, .94)]
        cab = [(-1.42, .99), (.96, .99), (.28, 1.55), (-.86, 1.55)]
    m.perfil(baixo, 1.94, 1.84, tinta)
    m.perfil(cab, 1.76, 1.46, vidro, REFLEXIVO)
    topo, ya = cab[2][1], cab[0][1]
    za, zb = cab[3][0], cab[2][0]
    m.caixa(0, topo - .01, (za + zb) / 2, 1.52, .09, zb - za + .06, tinta, PINTURA)
    for lado in (-1, 1):                                             # colunas
        for zbase, ztopo in ((cab[1][0], cab[2][0]), (cab[0][0], cab[3][0]), ((za + zb) / 2, (za + zb) / 2)):
            m.face([(lado * .895, ya, zbase - .05), (lado * .895, ya, zbase + .05),
                    (lado * .742, topo, ztopo + .05), (lado * .742, topo, ztopo - .05)],
                   [(.5, .5)] * 4, tinta, PINTURA, fora=(lado, 0, 0))
    if tipo == 'picape':
        for x in (-.88, .88):
            m.caixa(x, 1.0, -1.4, .1, .32, 1.8, tinta, PINTURA)
        m.caixa(0, 1.0, -2.26, 1.86, .32, .08, tinta, PINTURA)
    zt, zf = baixo[0][0], max(p[0] for p in baixo)
    for x in (-.89, .89):
        lado = 1 if x > 0 else -1
        for z in (zt + .75, zf - .82):
            roda(m, x, .39, z, .39, .28, (lado,))
            for k in range(8):                                       # caixa de roda
                a, b = k * math.pi / 8, (k + 1) * math.pi / 8
                m.face([(lado * .99, .39 + math.sin(q) * r, z + math.cos(q) * r)
                        for q, r in ((a, .42), (a, .52), (b, .52), (b, .42))],
                       [(.5, .5)] * 4, preto, fora=(lado, 0, 0))
        meio = (cab[0][0] + cab[1][0]) / 2
        for z in (cab[0][0] + .12, meio, cab[1][0] - .08):            # recortes das portas
            m.caixa(lado * .965, .55, z, .02, ya - .57, .022, preto)
        for z in (meio - .32, meio + .7):                             # maçanetas
            m.caixa(lado * .97, ya - .17, z - .35, .035, .045, .17, cromo, REFLEXIVO)
        m.caixa(lado * .93, .3, (zt + zf) / 2, .1, .14, zf - zt - 2.5, preto)   # saia
        m.caixa(lado * .966, ya - .02, (cab[0][0] + cab[1][0]) / 2, .02, .045, cab[1][0] - cab[0][0], cromo, REFLEXIVO)
    for k in range(4):                                               # grade dianteira
        m.caixa(0, .46 + k * .07, zf + .03, .7, .022, .03, cromo, REFLEXIVO)
    m.caixa(0, .4, zf + .075, .5, .14, .02, (.85, .85, .85))         # placa
    m.caixa(.62, .34, zt - .07, .13, .11, .16, cromo, REFLEXIVO)     # escapamento
    for x in (-.68, .68):                                            # aro dos faróis
        m.caixa(x, .63, zf - .04, .5, .21, .08, cromo, REFLEXIVO)
    (z1, y1), (z2, y2) = cab[1], cab[2]                              # limpadores
    for x in (-.45, .2):
        m.face([(x, y1 + .04, z1 + .02), (x + .03, y1 + .04, z1 + .02),
                (x + .4, (y1 + y2) / 2, (z1 + z2) / 2 + .03), (x + .37, (y1 + y2) / 2, (z1 + z2) / 2 + .03)],
               [(.5, .5)] * 4, preto, fora=(0, .5, 1))
    m.caixa(.55, topo + .06, za + .12, .02, .45, .02, preto)         # antena
    m.caixa(0, .36, zt - .01, 1.98, .24, .16, preto)
    m.caixa(0, .36, zf - .06, 1.98, .24, .16, preto)
    m.caixa(0, .52, zf - .01, .8, .2, .06, preto)
    m.caixa(0, .62, zt - .03, .55, .17, .03, (.85, .85, .85))
    for x in (-.68, .68):
        m.caixa(x, .66, zf - .02, .42, .15, .08, (1, .94, .72), LUZ)
        m.caixa(x, .72, zt - .01, .4, .17, .06, (.9, .02, .02), LUZ)
        m.caixa(x * 1.55, ya + .04, cab[1][0] - .05, .2, .15, .14, tinta, PINTURA)
    for x in (-.72, .72):                                            # faróis de neblina
        m.caixa(x, .42, zf + .03, .2, .08, .04, (1, .9, .5), LUZ)
    m.caixa(0, topo + .07, za + .03, .5, .05, .05, (.9, .02, .02), LUZ)  # luz de freio alta
    if tipo in ('sedan', 'hatch'):                                   # aerofólio
        z = za if tipo == 'hatch' else zt + .2
        y = topo + .1 if tipo == 'hatch' else ya + .12
        for x in (-.6, .6):
            m.caixa(x, y - .14, z, .06, .14, .1, preto)
        m.caixa(0, y, z, 1.6, .05, .3, tinta, PINTURA)
    if tipo == 'suv':                                                # bagageiro
        for x in (-.62, .62):
            m.caixa(x, topo + .14, (za + zb) / 2, .06, .06, zb - za, cromo, REFLEXIVO)
    if tipo == 'taxi':
        m.caixa(0, topo + .08, -.3, .6, .22, .26, (1, .85, .3), LUZ)
        for x in (-.975, .975):
            m.caixa(x, .72, 0, .02, .1, 2.6, preto)
    if tipo == 'policia':
        for x in (-.975, .975):
            m.caixa(x, .5, -.1, .02, .46, 1.9, preto, PINTURA)
        m.caixa(-.28, topo + .08, -.3, .5, .14, .24, (1, .03, .03), SIRENE)
        m.caixa(.28, topo + .08, -.3, .5, .14, .24, (.05, .2, 1), SIRENE)
    return m


def roda(m, x, y, z, r, larg, lados_vistos=(-1, 1), raios=5, vazada=False):
    """Pneu com aro e raios (usada em carros, caminhões e motos)."""
    preto, cromo, n = (.02, .02, .022), (.68, .7, .74), 12
    m.cil(x - larg / 2, y, z, r, larg, preto, eixo='x', lados=n, tampa=False)
    for d in lados_vistos:
        sx = x + d * larg / 2

        def pt(q, raio, fora=0.0):
            return (sx + d * fora, y + math.sin(q) * raio, z + math.cos(q) * raio)

        for k in range(n):
            a, b = k * math.tau / n, (k + 1) * math.tau / n
            m.face([pt(a, r * .66), pt(a, r), pt(b, r), pt(b, r * .66)], [(.5, .5)] * 4, preto, fora=(d, 0, 0))
            m.face([pt(a, r * .57, .006), pt(a, r * .66, .006), pt(b, r * .66, .006), pt(b, r * .57, .006)],
                   [(.5, .5)] * 4, cromo, REFLEXIVO, fora=(d, 0, 0))
        if not vazada:
            m.face([pt(k * math.tau / n, r * .59) for k in range(n)], [(.5, .5)] * n, (.12, .12, .13), fora=(d, 0, 0))
        if not vazada:
            m.face([pt(k * math.tau / 12, r * .42, .004) for k in range(12)], [(.5, .5)] * 12, (.35, .36, .38), REFLEXIVO, fora=(d, 0, 0))
            m.face([pt(q, q2, .008) for q, q2 in ((2.4, r * .2), (2.4, r * .5), (3.3, r * .5), (3.3, r * .2))], [(.5, .5)] * 4, (.8, .05, .03), fora=(d, 0, 0))
        for k in range(raios):
            a = k * math.tau / raios
            m.face([pt(a - .5, r * .1, .012), pt(a - .1, r * .6, .012), pt(a + .1, r * .6, .012), pt(a + .5, r * .1, .012)],
                   [(.5, .5)] * 4, cromo, REFLEXIVO, fora=(d, 0, 0))
        m.cil(sx - .025, y, z, r * .14, .06, cromo, REFLEXIVO, eixo='x', lados=8)


def fazer_cachorro():
    m = Malha()
    pelo, escuro = (.45, .28, .12), (.12, .07, .04)
    m.disco_sombra(.7, 1.2)
    m.esf(0, .5, 0, .22, .22, .45, pelo, nu=10, nv=6)
    m.esf(0, .78, .45, .17, .17, .18, pelo, nu=10, nv=6)
    m.esf(0, .73, .62, .08, .07, .12, escuro, nu=8, nv=4)
    for x in (-.1, .1):
        m.caixa(x, .9, .42, .07, .16, .05, escuro)
        for z in (-.28, .28):
            m.caixa(x * 1.3, 0, z, .09, .42, .09, pelo)
    m.caixa(0, .6, -.48, .06, .3, .06, escuro)
    return m


def fazer_passaro():
    m = Malha()
    m.caixa(0, 0, 0, .14, .12, .42, (.92, .92, .95))
    for d in (-1, 1):
        for cima in (-1, 1):
            m.face([(0, .08, .12), (d * .75, .22, -.08), (0, .08, -.1)], [(.5, .5)] * 3, (.8, .8, .84), fora=(0, cima, 0))
    return m


def fazer_caminhao():
    m = Malha()
    preto, cromo, vidro = (.02, .02, .022), (.62, .64, .68), (.05, .08, .13)
    bau = (.86, .86, .84)
    m.disco_sombra(3.0, 7.0)
    m.caixa(0, .55, 0, 1.7, .25, 6.2, preto)                                  # chassi
    m.perfil([(1.55, .8), (3.12, .8), (3.18, 1.55), (2.94, 2.55), (2.6, 2.68), (1.55, 2.68)], 2.26, 2.12, DA_INSTANCIA)
    m.face([(-.96, 1.66, 3.175), (.96, 1.66, 3.175), (.92, 2.45, 2.985), (-.92, 2.45, 2.985)],
           [(.5, .5)] * 4, vidro, REFLEXIVO, fora=(0, .3, 1))                 # para-brisa
    m.caixa(0, 1.66, 3.16, .05, .75, .04, preto)
    for d in (-1, 1):
        m.face([(d * 1.115, 1.7, 2.05), (d * 1.11, 1.7, 2.93), (d * 1.09, 2.38, 2.8), (d * 1.09, 2.38, 2.05)],
               [(.5, .5)] * 4, vidro, REFLEXIVO, fora=(d, 0, 0))             # janela
        m.caixa(d * 1.13, .9, 1.95, .02, 1.55, .03, preto)                    # porta
        m.caixa(d * 1.14, 1.5, 2.2, .04, .05, .2, cromo, REFLEXIVO)
        m.caixa(d * 1.32, 1.95, 2.92, .38, .05, .05, preto)                   # retrovisor
        m.caixa(d * 1.5, 1.65, 2.92, .12, .5, .16, preto)
        m.caixa(d * 1.0, .45, 2.4, .3, .1, 1.0, cromo, REFLEXIVO)             # estribo
        m.cil(d * .98, .8, 1.42, .09, 2.2, cromo, REFLEXIVO, lados=8)         # escapamento
        m.caixa(d * .9, .42, .7, .45, .45, 1.1, cromo, REFLEXIVO)             # tanque
        m.caixa(d * .78, 1.0, 3.14, .34, .2, .06, (1.0, .95, .7), LUZ)        # farol
        m.caixa(d * .9, 1.0, -3.0, .3, .18, .05, (.9, .02, .02), LUZ)         # lanterna
        m.caixa(d * .9, .25, -2.98, .45, .55, .05, preto)                     # para-barro
        for z in (2.35, -1.35, -2.45):
            roda(m, d * 1.0, .52, z, .52, .34, (d,), raios=6)
    m.perfil([(1.6, 2.68), (2.55, 2.68), (1.6, 3.12)], 2.0, 1.9, DA_INSTANCIA)   # defletor
    for d in (-1, 1):
        for k in range(5):
            m.caixa(d * 1.2, .9, -2.6 + k, .03, .09, .14, (1.0, .55, .05), LUZ)
    m.caixa(0, .95, 3.14, 1.05, .6, .05, preto)                               # grade
    for k in range(5):
        m.caixa(0, 1.0 + k * .11, 3.17, .95, .035, .03, cromo, REFLEXIVO)
    m.caixa(0, .5, 3.1, 2.3, .3, .22, cromo, REFLEXIVO)                       # para-choque
    for x in (-.7, -.35, 0, .35, .7):
        m.caixa(x, 2.68, 2.55, .12, .08, .1, (1.0, .6, .1), LUZ)              # luzes do teto
    m.caixa(0, .85, -.75, 2.3, 2.3, 4.4, bau)                                 # baú
    for d in (-1, 1):
        for k in range(7):
            m.caixa(d * 1.165, .85, -2.85 + k * .7, .03, 2.3, .06, (.68, .69, .7))
        m.caixa(d * 1.19, 1.55, -.75, .02, .42, 4.4, DA_INSTANCIA, PINTURA)   # faixa
    for z in (-2.96, 1.46):
        m.caixa(0, 3.08, z, 2.36, .1, .06, cromo, REFLEXIVO)
    for x in (-.55, 0, .55):
        m.caixa(x, .9, -2.97, .04, 2.15, .03, preto)                          # portas traseiras
    return m


def fazer_moto():
    m = Malha()
    preto, cromo = (.025, .025, .028), (.62, .64, .68)
    m.disco_sombra(1.1, 2.6)
    for z in (-.72, .74):
        roda(m, 0, .36, z, .36, .14, raios=8, vazada=True)
        for k in range(6):                                                    # para-lama
            a, b = .45 + k * .37, .45 + (k + 1) * .37
            m.face([(x, .36 + math.sin(q) * .42, z + math.cos(q) * .42)
                    for x, q in ((-.1, a), (.1, a), (.1, b), (-.1, b))],
                   [(.5, .5)] * 4, DA_INSTANCIA, PINTURA, fora=(0, 1, 0))
    m.caixa(0, .34, .05, .28, .3, .62, (.12, .12, .13), REFLEXIVO)            # motor
    for k in range(4):
        m.caixa(0, .38 + k * .065, .12, .36, .025, .38, cromo, REFLEXIVO)     # aletas
    m.caixa(0, .6, -.05, .2, .16, 1.0, preto)
    m.caixa(0, .48, .42, .34, .26, .06, cromo, REFLEXIVO)                     # radiador
    for x in (-.14, .14):
        m.esf(x, .62, -.3, .05, .14, .26, DA_INSTANCIA, PINTURA, nu=8, nv=4)  # tampas laterais
    m.esf(0, .84, .17, .21, .18, .36, DA_INSTANCIA, PINTURA, nu=12, nv=7)     # tanque
    m.esf(0, 1.0, .2, .055, .035, .055, cromo, REFLEXIVO, nu=6, nv=3)
    m.caixa(0, .74, -.36, .28, .11, .66, preto)                               # banco
    m.esf(0, .76, -.74, .17, .13, .3, DA_INSTANCIA, PINTURA, nu=10, nv=5)     # rabeta
    for x in (-.11, .11):
        for k in range(5):
            m.caixa(x, .38 + k * .14, .76 - k * .045, .05, .16, .06, cromo, REFLEXIVO)
        m.caixa(x * 2.9, 1.08, .52, .15, .07, .07, preto)                     # manoplas
        m.caixa(x * 2.6, 1.1, .56, .03, .18, .03, preto)
        m.esf(x * 2.6, 1.3, .57, .07, .045, .03, preto, nu=8, nv=4)           # retrovisor
        m.caixa(x * 1.9, .32, -.02, .14, .04, .07, cromo, REFLEXIVO)          # pedaleira
        m.esf(x * 1.3, .93, .72, .03, .03, .04, (1.0, .55, .05), LUZ, nu=6, nv=3)
    m.caixa(0, 1.07, .53, .62, .05, .05, cromo, REFLEXIVO)
    m.esf(0, .93, .65, .15, .15, .14, DA_INSTANCIA, PINTURA, nu=10, nv=6)     # carenagem
    m.esf(0, .93, .76, .09, .09, .05, (1, .94, .7), LUZ, nu=8, nv=4)
    m.face([(-.13, 1.05, .72), (.13, 1.05, .72), (.09, 1.3, .6), (-.09, 1.3, .6)],
           [(.5, .5)] * 4, (.1, .16, .24), REFLEXIVO, fora=(0, .5, 1))        # bolha
    m.caixa(0, .76, -1.02, .13, .09, .05, (.9, .02, .02), LUZ)
    m.caixa(0, .55, -1.04, .2, .14, .02, (.85, .85, .85))                     # placa
    m.caixa(.2, .34, -.5, .11, .11, .8, cromo, REFLEXIVO)                     # escapamento
    m.caixa(.2, .33, -.98, .14, .14, .22, preto)
    return m


TIPOS_CARRO = ['caminhao', 'caminhao', 'sedan', 'sedan', 'hatch', 'hatch', 'suv', 'picape', 'taxi', 'sedan', 'suv', 'policia']
TINTAS = [(.75, .02, .02), (.03, .18, .7), (.82, .82, .85), (.9, .55, .02), (.02, .38, .18), (.04, .04, .05),
          (.45, .47, .5), (.4, .03, .35), (.02, .45, .55)]


# ---------------------------------------------------------------- objetos
def fazer_arvore():
    m = Malha()
    m.cil(0, 0, 0, .28, 2.8, (1, 1, 1), tile=MADEIRA, lados=8, r2=.17)
    for x, y, z, r, c in ((0, 3.4, 0, 1.55, (.95, 1, .9)), (.9, 4.0, .3, 1.15, (1.1, 1.15, .9)),
                          (-.7, 4.5, -.4, 1.35, (1.2, 1.22, .95)),
                          (-.9, 3.5, .7, .95, (.8, .92, .75)), (.6, 3.6, -.9, 1.0, (.9, 1.05, .8)),
                          (.1, 5.3, .1, .9, (1.35, 1.35, 1.0))):
        m.esf(x, y, z, r, r * .84, r, c, FOLHA, FOLHAS, nu=8, nv=5)
        if y < 4.2:
            m.esf(x, y, z, r * .62, r * .52, r * .62, (.25, .34, .18), tile=GRAMA, nu=5, nv=3)
    return m


def fazer_poste():
    m = Malha()
    ferro = (.09, .1, .11)
    m.cil(0, 0, 0, .13, 5.2, ferro, lados=6, r2=.08, tampa=False)
    m.caixa(0, 5.12, .4, .09, .09, .9, ferro)
    m.esf(0, 5.05, .85, .22, .14, .28, (1, .82, .48), LUZ, nu=6, nv=3)
    return m


def fazer_feixe():
    m = Malha()
    m.cil(0, 0, 0, 1.15, 12, (1.0, .75, .05), FEIXE, lados=18, tampa=False)
    for r2, y, h in ((.55, 3.1, .75), (0.0, 3.85, .55)):
        m.cil(0, y, 0, 0 if r2 else .55, h, (1, .72, .05), LUZ, lados=4, r2=r2)
    return m


def fazer_pacote():
    m = Malha()
    m.disco_sombra(1.0, 1.0, .02)
    m.caixa(0, .25, 0, .6, .5, .6, (1.2, .9, .6), tile=MADEIRA, rep=None)
    m.caixa(0, .755, 0, .12, .01, .62, (1, .8, .1), LUZ)
    m.caixa(0, .755, 0, .62, .012, .12, (1, .8, .1), LUZ)
    return m


def fazer_poeira():
    rnd = random.Random(5)
    m = Malha()
    for _ in range(36):
        m.caixa(0, 0, 0, .2, .2, .2, (rnd.random(), rnd.random(), 0), POEIRA)
    return m


# ---------------------------------------------------------------- cidade
ESTACOES = {'metro_centro': ('CENTRO', 22, 7.8), 'metro_norte': ('NORTE', 22, 247.8),
            'metro_sul': ('SUL', 22, -232.2), 'metro_leste': ('LESTE', 262, 7.8),
            'metro_oeste': ('OESTE', -278, 7.8)}


def relevo(m, i, j):
    for cx, cz in PICOS:
        if (int(cx // B), int(cz // B)) == (i, j):
            for r0, r1 in ((0, 4), (4, 8), (8, 12)):             # neve no topo
                for k in range(16):
                    a, b = k * math.tau / 16, (k + 1) * math.tau / 16
                    m.face([(cx + math.cos(q) * r, .3, cz + math.sin(q) * r)
                            for q, r in ((a, r0), (a, r1), (b, r1), (b, r0))],
                           [(0, 0), (0, 1), (1, 1), (1, 0)], (.93, .95, .98), FOSCO, BRANCO, fora=(0, 1, 0))
        for k in range(60):                                      # pinheiros na encosta
            a, d = k * 2.4, 15 + k * 1.2
            px, pz = cx + math.cos(a) * d, cz + math.sin(a) * d
            if (int(px // B), int(pz // B)) == (i, j) and 11 < px % B < B - 11 and 11 < pz % B < B - 11:
                m.cil(px, 0, pz, 1.4, 4.0, (.07, .27, .1), lados=7, r2=.05)
    for k in range(10):
        x, x2 = i * B + k * 6, i * B + k * 6 + 6
        (a, h), (b, h2) = pistas(x), pistas(x2)
        if not a or not b:
            continue
        for n, c in enumerate(a):
            c2 = b[min(n, len(b) - 1)]
            if int(c // B) != j:
                continue
            for c2 in (b if len(a) < len(b) else (c2,)):
                m.face([(x, h + .05, c - 1.8), (x2, h2 + .05, c2 - 1.8), (x2, h2 + .05, c2 + 1.8), (x, h + .05, c + 1.8)],
                       [(0, 0), (1, 0), (1, 1), (0, 1)], (.45, .45, .48), FOSCO, BRANCO, fora=(0, 1, 0))
                for lado in (-1.85, 1.85):
                    m.face([(x, h, c + lado), (x2, h2, c2 + lado), (x2, h2 + .6, c2 + lado), (x, h + .6, c + lado)],
                           [(0, 0), (1, 0), (1, 1), (0, 1)], (.75, .73, .68), FOSCO, BRANCO, fora=(0, 0, lado))
            if k % 5 == 0 and h > 2:
                m.cil(x, 0, c, .5, h, (.6, .6, .58), lados=8)
    for nome, ex, ez in ESTACOES.values():
        if (int(ex // B), int(ez // B)) == (i, j):
            for dx in (-1.6, 1.6):
                m.caixa(ex + dx, .14, ez + 1.2, .2, 2.6, .2, (.2, .2, .22))
            m.caixa(ex, 2.7, ez + 1.2, 3.8, .5, 1.6, (.05, .25, .75))


# casas em que dá para entrar (coordenadas da grade), duas por quadra
BLOCOS_ASSALTO = ((-2, 1), (1, 2), (-1, 2))
CASAS_ASSALTO = [(i * B + B / 2 + d, j * B + B / 2) for i, j in BLOCOS_ASSALTO for d in (-11, 11)]
SAQUES = ((-3.6, -.2, 'O DINHEIRO', 250), (3.0, 3.0, 'AS JOIAS', 500), (0.0, 2.8, 'O VIDEOGAME', 150))
PAREDES = ((0, 4, 10.3, .3), (-5, 0, .3, 8), (5, 0, .3, 8), (-3.05, -4, 3.9, .3), (3.05, -4, 3.9, .3))


def casa_por_dentro(m, caixas, cx, cz):
    """A casa inteira: piso, paredes até o forro, janelas, móveis e telhado."""
    m.nivel = None
    m.chao(cx - 5, cz - 4, cx + 5, cz + 4, .17, MADEIRA, passo=2.0)
    reboco = (1.0, .9, .7)

    def bloco(x, z, lx, lz, h, cor, tile=REBOCO):
        m.caixa(cx + x, .14, cz + z, lx, h, lz, cor, tile=tile)
        caixas.append((cx + x - lx / 2, cz + z - lz / 2, cx + x + lx / 2, cz + z + lz / 2, 1.0))

    for x, z, lx, lz in PAREDES:
        bloco(x, z, lx, lz, .76, reboco)
        m.caixa(cx + x, .9, cz + z, lx, 1.9, lz, reboco, tile=REBOCO)
    bloco(-3.6, 2.4, 2.0, 2.8, .6, (.2, .3, .8), BRANCO)       # cama
    bloco(3.0, 1.5, 1.8, 1.2, .8, (.6, .4, .2), MADEIRA)       # mesa
    bloco(3.8, -1.8, 1.0, 2.4, .7, (.7, .15, .15), BRANCO)     # sofá

    m.caixa(cx, 2.2, cz - 4, 2.2, .6, .3, reboco, tile=REBOCO)     # em cima da porta
    for a in (-2.5, 2.5):                                                                   # forro
        for b in (-2.0, 2.0):
            m.face([(cx + a - 2.5, 2.79, cz + b - 2), (cx + a + 2.5, 2.79, cz + b - 2),
                    (cx + a + 2.5, 2.79, cz + b + 2), (cx + a - 2.5, 2.79, cz + b + 2)],
                   [(0, 0), (1, 0), (1, 1), (0, 1)], (.9, .86, .8), tile=BRANCO, fora=(0, -1, 0))
    m.caixa(cx, 2.68, cz, .7, .1, .7, (1.0, .85, .55), LUZ)                                  # lâmpada
    m.caixa(cx, 2.8, cz, 11, .3, 9, (.8, .25, .2), tile=TELHA)
    m.caixa(cx, 3.1, cz, 8, .6, 5.5, (.8, .25, .2), tile=TELHA)


def casa_em(x, z, meio_x, meio_z):
    """Centro da casa de assalto em volta do ponto (grade), ou None."""
    for cx, cz in CASAS_ASSALTO:
        if abs(x - cx) < meio_x and abs(z - cz) < meio_z:
            return cx, cz
    return None


class Cidade:
    """Gera cada quadra só quando o jogador chega perto."""

    def __init__(self):
        self.quadras = {}
        self.obst = {}
        self.frageis = {}
        self.arvore, self.poste = fazer_arvore(), fazer_poste()
        self.palmeira = fazer_palmeira()
        for m in (self.arvore, self.poste, self.palmeira):
            m.fechar()

    def meshes(self, i, j):
        if (i, j) not in self.quadras:
            m = Malha(entortar=True)
            self.gerar(m, i, j)
            self.quadras[(i, j)] = m.meshes()
        return self.quadras[(i, j)]

    # ---- colisão (em coordenadas da grade)
    def marca(self, m):
        """Começo de um objeto que poderá ser derrubado."""
        if len(m.i) > 56000:
            m.fechar()
        return len(m.lotes), len(m.v), len(m.i)

    def fragil(self, m, i, j, ini, x, z, r):
        lote, v0, i0 = ini
        self.frageis[(i, j)].append(dict(x=x, z=z, r=r, lote=lote, v0=v0, v1=len(m.v), i0=i0, i1=len(m.i)))

    def bate(self, x, z, r, frageis=True):
        i, j = int(x // B), int(z // B)
        if (i, j) not in self.obst and -N <= i < N and -N <= j < N:
            self.meshes(i, j)
        caixas, circulos = self.obst.get((i, j), ((), ()))
        for x0, z0, x1, z1, _ in caixas:
            if x0 - r < x < x1 + r and z0 - r < z < z1 + r:
                return True
        for cx, cz, cr in circulos:
            if (x - cx) ** 2 + (z - cz) ** 2 < (cr + r) ** 2:
                return True
        if frageis:
            for o in self.frageis.get((i, j), ()):
                if (x - o['x']) ** 2 + (z - o['z']) ** 2 < (o['r'] + r) ** 2:
                    return True
        return False

    def altura_em(self, x, z):
        i, j = int(x // B), int(z // B)
        caixas = self.obst.get((i, j), ((), ()))[0]
        for x0, z0, x1, z1, h in caixas:
            if x0 < x < x1 and z0 < z < z1:
                return h
        return 0

    # ---- instanciamento de árvores e postes (mesmo modelo, outra posição)
    def instanciar(self, m, proto, x, z, escala=1.0, giro=0.0, y=.14):
        c, s = math.cos(giro), math.sin(giro)
        X, Z = mundo(x, z)
        y += terreno(x, z)
        for pv, pi in proto.lotes:
            if len(m.i) + len(pi) > 64000:
                m.fechar()
            k = len(m.v) // 14
            for a in range(0, len(pv), 14):
                px, py, pz, nx, ny, nz = pv[a:a + 6]
                m.v += (X + (px * c + pz * s) * escala, y + py * escala, Z + (pz * c - px * s) * escala,
                        nx * c + nz * s, ny, nz * c - nx * s)
                m.v += pv[a + 6:a + 14]
            m.i += [k + n for n in pi]

    def gerar(self, m, i, j):
        rnd = random.Random(i * 7919 + j * 104729 + 3)
        caixas, circulos = [], []
        self.obst[(i, j)] = (caixas, circulos)
        self.frageis[(i, j)] = []

        def solto(x, z, r, *formas):
            ini = self.marca(m)
            for f in formas:
                f()
            self.fragil(m, i, j, ini, x, z, r)
        ox, oz = i * B, j * B
        x0, z0, x1, z1 = ox + RUA, oz + RUA, ox + B - RUA, oz + B - RUA
        self.ruas(m, i, j)
        relevo(m, i, j)
        # calçada elevada + meio-fio
        cz = (1.0, 1.0, 1.0)
        rua = (tem_rua(i, j, 1, 0), tem_rua(i, j + 1, 1, 0), tem_rua(i, j, 0, 1), tem_rua(i + 1, j, 0, 1))
        for tem, faixa, passo in zip(rua, ((x0, z0, x1, z0 + CALC), (x0, z1 - CALC, x1, z1),
                                           (x0, z0 + CALC, x0 + CALC, z1 - CALC),
                                           (x1 - CALC, z0 + CALC, x1, z1 - CALC)), (6.0, 6.0, 6.833, 6.833)):
            m.chao(*faixa, .14, CALCADA if tem else GRAMA, cz, passo=passo)
        for k in range(8):
            a, b = k * 6, k * 6 + 6
            for tem, (p0, p1, fora) in zip(rua, (((x0 + a, z0), (x0 + b, z0), (0, 0, -1)), ((x0 + a, z1), (x0 + b, z1), (0, 0, 1)),
                                 ((x0, z0 + a), (x0, z0 + b), (-1, 0, 0)), ((x1, z0 + a), (x1, z0 + b), (1, 0, 0)))):
                if tem:
                    m.face([(p0[0], 0, p0[1]), (p1[0], 0, p1[1]), (p1[0], .14, p1[1]), (p0[0], .14, p0[1])],
                           [(0, 0), (.99, 0), (.99, .1), (0, .1)], (1.25, 1.22, 1.15), tile=CALCADA, fora=fora)
        ix0, iz0, ix1, iz1 = x0 + CALC, z0 + CALC, x1 - CALC, z1 - CALC
        mx, mz = (ix0 + ix1) / 2, (iz0 + iz1) / 2
        for k in (() if tipo_quadra(i, j) == 'aeroporto' else (12, 36)):   # postes
            for px, pz, giro in ((x0 + k, z0 + .7, math.pi), (x0 + .7, z0 + k, -math.pi / 2),
                                 (x0 + k, z1 - .7, 0.0), (x1 - .7, z0 + k, math.pi / 2)):
                solto(px, pz, .15, lambda: self.instanciar(m, self.poste, px, pz, giro=giro))

        if (i, j) in BLOCOS_ASSALTO:
            m.nivel = None
            m.chao(ix0, iz0, ix1, iz1, .14, GRAMA, passo=2.0)
            for cx, cz_ in CASAS_ASSALTO:
                if (int(cx // B), int(cz_ // B)) == (i, j):
                    casa_por_dentro(m, caixas, cx, cz_)
            return

        def arvore(x, z, esc=None):
            esc = esc or rnd.uniform(.8, 1.3)
            solto(x, z, .3 * esc, lambda: self.instanciar(m, self.arvore, x, z, esc, rnd.uniform(0, 6.3)))

        def assentar(cx, cz_, lx, lz):   # piso no ponto mais alto, alicerce até o mais baixo
            h = [terreno(cx + a * lx / 4, cz_ + b * lz / 4) for a in range(-2, 3) for b in range(-2, 3)]
            m.nivel = max(h)
            return max(h) - min(h) + .3

        def predio(cx, cz_, lx, lz, alt, tile, cor, loja=True):
            d = assentar(cx, cz_, lx, lz)
            m.caixa(cx, .14 - d, cz_, lx + .1, d + .02, lz + .1, (.5, .46, .42), tile=LAJE, topo=False)
            base = 3.6 if loja else 0.0
            if loja:
                m.caixa(cx, .14, cz_, lx + .2, base, lz + .2, (rnd.uniform(.8, 1.2),) * 3, FACHADA, LOJA,
                        rep=(6.0, base), tile_topo=LAJE)
            rep = (3.0, 3.0) if tile != VIDRO else (2.6, 3.0)
            andares = max(1, int((alt - base) / 3))
            h = andares * 3.0
            m.caixa(cx, .14 + base, cz_, lx, h, lz, cor, FACHADA, tile, rep=rep, tile_topo=LAJE,
                    cor_topo=(.8, .8, .8))
            y = .14 + base + h
            beiral = tuple(c * .7 for c in cor)
            for dx, dz, ax, az in ((0, -lz / 2, lx + .5, .4), (0, lz / 2, lx + .5, .4),
                                   (-lx / 2, 0, .4, lz - .3), (lx / 2, 0, .4, lz - .3)):
                m.caixa(cx + dx, y - .1, cz_ + dz, ax, .7, az, beiral, tile=LAJE)
            for _ in range(rnd.randint(1, 3)):
                m.caixa(cx + rnd.uniform(-lx, lx) * .3, y, cz_ + rnd.uniform(-lz, lz) * .3,
                        rnd.uniform(1.5, 3), rnd.uniform(.8, 1.8), rnd.uniform(1.5, 3), (.65, .67, .7), tile=LAJE)
            # detalhes (sorteio próprio: o desenho da cidade continua o mesmo)
            rd = random.Random(int(cx * 7 + cz_ * 13))
            claro = tuple(min(1.0, c * 1.05) for c in cor)
            for dx in (-lx / 2, lx / 2):                               # colunas nos cantos
                for dz in (-lz / 2, lz / 2):
                    m.caixa(cx + dx, .14 + base, cz_ + dz, .45, h, .45, claro, tile=LAJE, topo=False)
            for a in range(0, andares, 3 if andares > 6 else 2):       # frisos entre andares
                m.caixa(cx, .14 + base + a * 3.0 - .1, cz_, lx + .35, .2, lz + .35, beiral, tile=LAJE)
            if tile != VIDRO and not loja and andares > 1:             # sacadas
                for a in range(1, andares):
                    for lado in (-1, 1):
                        yy = .14 + base + a * 3.0
                        fz = cz_ + lado * (lz / 2 + .4)
                        m.caixa(cx, yy, fz, lx * .55, .12, .8, (.75, .74, .72), tile=LAJE)
                        m.caixa(cx, yy + .95, fz + lado * .37, lx * .55, .07, .07, (.1, .1, .12))
                        for k in range(7):
                            m.caixa(cx - lx * .27 + k * lx * .09, yy + .1, fz + lado * .37, .06, .88, .06, (.1, .1, .12))
            if loja:                                                   # vitrines, porta e toldo
                tom = rd.choice([(.75, .06, .05), (.05, .3, .6), (.08, .42, .2), (.9, .5, .02)])
                for lado in (-1, 1):
                    fz = cz_ + lado * (lz / 2 + .12)
                    m.caixa(cx, .14, fz, 2.0, 2.5, .08, (.1, .1, .11))
                    for x in (-.45, .45):
                        m.caixa(cx + x, .24, fz + lado * .05, .8, 2.3, .03, (.1, .18, .26), REFLEXIVO)
                        m.caixa(cx + x * .25, 1.2, fz + lado * .09, .06, .35, .05, (.8, .7, .35), REFLEXIVO)
                    for d in (-1, 1):
                        vx = cx + d * (lx / 4 + .5)
                        larg = lx / 2 - 2.0
                        m.caixa(vx, .6, fz, larg, 1.9, .06, (.12, .2, .3), REFLEXIVO)
                        for yy in (.52, 2.5):
                            m.caixa(vx, yy, fz + lado * .03, larg + .16, .1, .1, (.8, .8, .82))
                        for k in range(4):
                            m.caixa(vx - larg / 2 + k * larg / 3, .6, fz + lado * .03, .09, 1.9, .1, (.8, .8, .82))
                    n_listras = max(4, int(lx / .9))
                    for k in range(n_listras):
                        xa = cx - lx / 2 + k * lx / n_listras
                        xb = xa + lx / n_listras
                        zb = fz + lado * 1.1
                        listra = tom if k % 2 == 0 else (.93, .91, .86)
                        m.face([(xa, 3.0, fz), (xb, 3.0, fz), (xb, 2.68, zb), (xa, 2.68, zb)],
                               [(.5, .5)] * 4, listra, fora=(0, 1, lado * .4))
                        m.face([(xa, 2.68, zb), (xb, 2.68, zb), (xb, 2.48, zb), (xa, 2.48, zb)],
                               [(.5, .5)] * 4, listra, fora=(0, 0, lado))
            tx, tz = cx - lx * .28, cz_ + lz * .22                     # caixa d'água e antena
            for dx in (-.6, .6):
                for dz in (-.6, .6):
                    m.caixa(tx + dx, y, tz + dz, .14, 1.0, .14, (.3, .3, .32), topo=False)
            m.cil(tx, y + 1.0, tz, 1.0, 1.4, (.3, .5, .7), lados=10)
            m.cil(tx, y + 2.4, tz, 1.05, .35, (.22, .36, .52), lados=10, r2=.1)
            if alt > 12:
                m.caixa(cx + lx * .3, y, cz_ - lz * .3, .12, 4.0, .12, (.5, .5, .52))
                for k in (1.5, 2.6, 3.4):
                    m.caixa(cx + lx * .3, y + k, cz_ - lz * .3, 1.0, .06, .06, (.5, .5, .52))
                m.caixa(cx + lx * .3, y + 4.0, cz_ - lz * .3, .22, .22, .22, (1, .05, .05), LUZ)
            caixas.append((cx - lx / 2 - .2, cz_ - lz / 2 - .2, cx + lx / 2 + .2, cz_ + lz / 2 + .2, y))
            m.nivel = None

        def casa(cx, cz_, cor):
            lx, lz, alt = rnd.uniform(9, 12), rnd.uniform(8, 10), 3.3
            d = assentar(cx, cz_, lx, lz + 3)
            m.caixa(cx, .14, cz_, lx, alt, lz, cor, FACHADA, REBOCO, rep=(lx / 3, alt), topo=False)
            y, topo = .14 + alt, .14 + alt + 2.6
            a, c = lx / 2 + .6, lz / 2 + .7
            telha = rnd.choice([(1, 1, 1), (.75, .8, .9), (1.1, .9, .8), (.55, .5, .5)])
            for lado in (-1, 1):
                m.face([(cx - a, y, cz_ + lado * c), (cx + a, y, cz_ + lado * c), (cx + a, topo, cz_),
                        (cx - a, topo, cz_)], [(0, 0), (lx / 2, 0), (lx / 2, 3), (0, 3)], telha, tile=TELHA,
                       fora=(0, 1, lado))
                m.face([(cx + lado * lx / 2, y, cz_ - lz / 2), (cx + lado * lx / 2, y, cz_ + lz / 2),
                        (cx + lado * lx / 2, topo - .2, cz_)], [(0, 0), (.99, 0), (.5, .99)], cor,
                       fora=(lado, 0, 0))
            frente = -1 if cz_ < mz else 1
            m.caixa(cx + lx * .0, .14, cz_ + frente * (lz / 2 + .06), 1.3, 2.3, .14, (1, .8, .6), tile=MADEIRA,
                    rep=(1.3, 2.3))
            m.caixa(cx + lx * .28, y + .6, cz_, .8, 2.0, .8, (1, .8, .7), tile=TIJOLO)
            branco, verde = (.95, .94, .9), random.Random(int(cx + cz_ * 3)).choice(
                [(.1, .35, .25), (.5, .1, .08), (.08, .2, .45), (.35, .22, .1)])

            def janela_casa(px, pz, nx, nz):               # moldura, vidro, peitoril e venezianas
                ax, az = abs(nz), abs(nx)                  # direção ao longo da parede

                def peca(lado, alto, larg, h, saida, tom, mat=FOSCO):
                    m.caixa(px + ax * lado + nx * saida, alto, pz + az * lado + nz * saida,
                            larg if ax else .07, h, larg if az else .07, tom, mat)

                peca(0, 1.04, 1.5, 1.32, .02, branco)
                peca(0, 1.12, 1.3, 1.16, .05, (.1, .18, .28), REFLEXIVO)
                peca(0, 1.12, .07, 1.16, .08, branco)
                peca(0, 1.68, 1.3, .07, .08, branco)
                peca(0, .94, 1.75, .12, .1, (.7, .68, .64))
                for d in (-1.02, 1.02):
                    peca(d, 1.08, .42, 1.24, .05, verde)

            for d in (-1, 1):
                for lado in (-1, 1):
                    janela_casa(cx + d * lx * .29, cz_ + lado * (lz / 2), 0, lado)
                janela_casa(cx + d * lx / 2, cz_, d, 0)
            zp = cz_ + frente * (lz / 2 + .8)                                  # varanda da porta
            m.face([(cx - 1.3, 2.95, zp - frente * .8), (cx + 1.3, 2.95, zp - frente * .8),
                    (cx + 1.3, 2.6, zp + frente * .5), (cx - 1.3, 2.6, zp + frente * .5)],
                   [(0, 0), (1.3, 0), (1.3, 1), (0, 1)], telha, tile=TELHA, fora=(0, 1, frente * .3))
            for x in (-1.15, 1.15):
                m.caixa(cx + x, .14 - d, zp + frente * .35, .14, 2.52 + d, .14, branco)
            m.caixa(cx, .14 - d, zp - frente * .2, 2.6, .12 + d, 1.4, (.6, .58, .55), tile=LAJE)     # degrau
            m.caixa(cx + .42, 1.2, cz_ + frente * (lz / 2 + .15), .1, .1, .08, (.85, .7, .25), REFLEXIVO)
            m.caixa(cx, .14 - d, cz_, lx + .14, .35 + d, lz + .14, (.5, .46, .42), tile=LAJE, topo=False)   # rodapé
            for lado in (-1, 1):
                m.caixa(cx, y - .06, cz_ + lado * c, 2 * a, .14, .14, branco)                 # calha
            m.caixa(cx, topo - .06, cz_, 2 * a, .14, .26, (.55, .2, .12))                     # cumeeira
            m.caixa(cx + lx * .28, y + 2.6, cz_, 1.05, .14, 1.05, (.5, .5, .52), tile=LAJE)  # chaminé
            m.cil(cx - lx * .25, topo - .45, cz_, .55, .9, (.08, .32, .72), lados=10)     # caixa d'água
            m.cil(cx - lx * .25, topo + .42, cz_, .6, .12, (.06, .24, .58), lados=10)
            caixas.append((cx - lx / 2, cz_ - lz / 2, cx + lx / 2, cz_ + lz / 2, topo))
            m.nivel = None
        def lote(tile, cor=(1, 1, 1), mat=FOSCO):
            if tile in (CALCADA, LAJE) and tipo != 'quadra':
                tile, cor = BRANCO, (.62, .62, .6)
            m.chao(ix0, iz0, ix1, iz1, .14, tile, cor, mat, passo=8.2)

        tipo = tipo_quadra(i, j)
        if tipo == 'praia':
            lote(REBOCO, (1.05, .9, .6))
            for _ in range(7):
                px, pz = rnd.uniform(ix0 + 4, ix1 - 4), rnd.uniform(iz0 + 4, iz1 - 4)
                solto(px, pz, .3, lambda: self.instanciar(m, self.palmeira, px, pz, rnd.uniform(.8, 1.2),
                                                          rnd.uniform(0, 6.3)))
            for _ in range(6):
                px, pz = rnd.uniform(ix0 + 3, ix1 - 3), rnd.uniform(iz0 + 3, iz1 - 3)
                solto(px, pz, .2, lambda: m.cil(px, .14, pz, .06, 2.2, (.9, .9, .9), lados=5),
                      lambda: m.cil(px, 2.1, pz, 1.5, .5, rnd.choice(CAMISAS), lados=10, r2=.05))
        elif tipo == 'estacionamento':
            lote(ASFALTO, (.8, .8, .8))
            for k in range(8):
                for dz in (-15, 15):
                    m.chao(ix0 + 3 + k * 5, mz + dz - 4, ix0 + 3.2 + k * 5, mz + dz + 4, .16, BRANCO)
            p = [(mx - 4, .15, mz - 2), (mx + 4, 1.8, mz - 2), (mx + 4, 1.8, mz + 2), (mx - 4, .15, mz + 2)]
            m.face(p, [(0, 0), (.99, 0), (.99, .99), (0, .99)], (1, .7, .1), tile=MADEIRA, fora=(0, 1, 0))
        elif tipo == 'quadra':
            lote(CALCADA, (1.2, .6, .4))
            for dz in (-12, 0, 12):
                m.chao(mx - 18, mz + dz - .2, mx + 18, mz + dz + .2, .16, BRANCO)
            for dx in (-18, 18):
                solto(mx + dx, mz, .3, lambda: m.cil(mx + dx, .14, mz, .15, 3.5, (.2, .2, .2), lados=6),
                      lambda: m.caixa(mx + dx, 3.2, mz, .2, 1.2, 2.0, (.95, .95, .95)))
        elif tipo == 'obra':
            lote(LAJE, (1.1, .9, .65))
            for dx in (-10, 0, 10):
                for dz in (-8, 8):
                    m.caixa(mx + dx, .14, mz + dz, .8, 12, .8, (.7, .7, .7), tile=LAJE)
                    circulos.append((mx + dx, mz + dz, .6))
            for y in (4, 8, 12):
                m.caixa(mx, y, mz, 21, .35, 17, (.75, .73, .7), tile=LAJE)
            m.caixa(mx + 16, .14, mz, 1, 24, 1, (1, .7, .05))
            m.caixa(mx + 6, 24, mz, 26, .7, .7, (1, .7, .05))
            circulos.append((mx + 16, mz, .8))
        elif tipo == 'aeroporto':
            lote(ASFALTO, (.95, .95, .95))
            for k in range(5):
                m.chao(mx - .25, iz0 + 3 + k * 8, mx + .25, iz0 + 7 + k * 8, .16, BRANCO, (1, 1, .9))
            for dx in (-13, 13):
                m.chao(mx + dx - .2, iz0, mx + dx + .2, iz1, .16, BRANCO, (1, .7, .05))
            if j == 1:
                predio(mx + 17, mz + 6, 8, 18, 7, REBOCO, (.85, .9, 1), loja=False)
                letreiro(m, 'AEROPORTO', mx + 17, 4.4, mz - 3.3, 7.6, 1.0, (.04, .12, .4))
        elif tipo in ('academia', 'barbeiro', 'bombeiros'):
            nome, cor, tile, fundo = {
                'academia': ('ACADEMIA', (.7, .75, .85), TIJOLO, (.08, .08, .1)),
                'barbeiro': ('BARBEARIA', (.7, 1.0, .95), REBOCO, (.02, .25, .3)),
                'bombeiros': ('BOMBEIROS', (1.0, .5, .42), TIJOLO, (.6, .03, .02))}[tipo]
            lote(CALCADA, (.9, .9, .92))
            predio(mx, mz + 4, 24, 16, 9.6, tile, cor)
            letreiro(m, nome, mx, 3.55, mz - 4.3, 18, 1.2, fundo)
            for dx in (-15, 15):
                arvore(mx + dx, mz - 12, .8)
        elif tipo == 'centro':
            lote(CALCADA, (.8, .8, .85))
            estilo = lambda: rnd.choice([(VIDRO, (1, 1, 1)), (VIDRO, (.8, 1.2, 1.1)), (VIDRO, (1.3, 1.05, .8)),
                                         (TIJOLO, (1, 1, 1)), (TIJOLO, (1.1, 1.0, .85)), (REBOCO, (.95, .85, .65)),
                                         (REBOCO, (.65, .75, .85))])
            if rnd.random() < .45:
                t, c = estilo()
                predio(mx, mz, 30, 30, rnd.uniform(24, 46), t, c)
            else:
                for dz in (-9.5, 9.5):
                    t, c = estilo()
                    predio(mx, mz + dz, 34, 15, rnd.uniform(12, 34), t, c)
            for dx in (-18.8, 18.8):
                arvore(mx + dx, mz + rnd.uniform(-14, 14), .75)
        elif tipo == 'comercio':
            lote(CALCADA, (.9, .85, .8))
            for dx in (-11, 11):
                for dz in (-11, 11):
                    c = rnd.choice([(1, .85, .6), (.7, .85, 1), (.95, .65, .55), (.75, .95, .7), (1, 1, 1)])
                    predio(mx + dx, mz + dz, 15, 15, rnd.uniform(7, 11), rnd.choice([REBOCO, TIJOLO, REBOCO]), c)
                    toldo = rnd.choice(CAMISAS)
                    s = 1 if dz > 0 else -1
                    zf = mz + dz + s * 7.6
                    m.face([(mx + dx - 6, 3.3, zf), (mx + dx + 6, 3.3, zf), (mx + dx + 6, 2.7, zf + s * 1.6),
                            (mx + dx - 6, 2.7, zf + s * 1.6)], [(.5, .5)] * 4, toldo, fora=(0, 1, s))
        elif tipo == 'casas':
            lote(GRAMA)
            for dx in (-10.5, 10.5):
                for dz in (-10.5, 10.5):
                    casa(mx + dx, mz + dz, rnd.choice([(1, .9, .7), (.75, .9, 1), (1, .75, .65), (.8, 1, .8),
                                                       (1, 1, 1), (1, .95, .55)]))
            for dx, dz in ((0, -13), (0, 0), (0, 13), (-17.5, 0), (17.5, 0)):
                arvore(mx + dx, mz + dz + rnd.uniform(-2, 2), rnd.uniform(.65, 1.0))
        elif tipo == 'industria':
            lote(LAJE, (.75, .72, .68))
            for dz in (-10, 10):
                m.caixa(mx - 5, .14, mz + dz, 28, 7, 15, (.8, .95, 1.15), tile=LAJE, rep=(3, 3))
                for y in (2.4, 4.8, 6.95):
                    m.caixa(mx - 5, y, mz + dz, 28.2, .18, 15.2, (.45, .52, .62), tile=LAJE, topo=False)
                m.caixa(mx - 5, .14, mz + dz - 7.65, 7, 5, .1, (.25, .25, .28), tile=LAJE)
                caixas.append((mx - 19, mz + dz - 7.6, mx + 9, mz + dz + 7.5, 7.1))
                m.cil(mx + 15, .14, mz + dz, 3.6, 8 + dz * .2, (.85, .85, .8), PINTURA, lados=14)
                circulos.append((mx + 15, mz + dz, 3.7))
        elif tipo in ('parque', 'praca'):
            for a in range(5):
                for b in range(5):
                    caminho = a == 2 or b == 2
                    w = 41 / 5
                    m.chao(ix0 + a * w, iz0 + b * w, ix0 + (a + 1) * w, iz0 + (b + 1) * w, .14,
                           CALCADA if caminho else GRAMA, passo=8.2)
            m.cil(mx, .14, mz, 3.6, .55, (.85, .82, .76), tile=CALCADA, lados=16, tampa=False)
            m.cil(mx, .45, mz, 3.45, .02, (1, 1, 1), AGUA_M, AGUA, lados=16)
            m.cil(mx, .14, mz, .5, 1.8, (.8, .78, .72), tile=CALCADA, lados=10, r2=.25)
            m.esf(mx, 2.1, mz, .5, .5, .5, (.9, .95, 1), REFLEXIVO)
            circulos.append((mx, mz, 3.7))
            for dx, dz in ((-13, -13), (13, -13), (-13, 13), (13, 13), (-15, -6), (15, 7), (7, -15), (-7, 15)):
                arvore(mx + dx + rnd.uniform(-2, 2), mz + dz + rnd.uniform(-2, 2))
            for dx, dz in ((-9, 3.4), (9, -3.4)):
                ini = self.marca(m)
                m.caixa(mx + dx, .55, mz + dz, 2.4, .12, .7, (1.2, .9, .6), tile=MADEIRA)
                m.caixa(mx + dx, .67, mz + dz + (.32 if dz > 0 else -.32), 2.4, .6, .1, (1.2, .9, .6), tile=MADEIRA)
                for x in (-1, 1):
                    m.caixa(mx + dx + x, .14, mz + dz, .12, .42, .6, (.1, .1, .1))
                self.fragil(m, i, j, ini, mx + dx, mz + dz, .9)
        elif tipo in ('hospital', 'delegacia', 'armas', 'roupas', 'lanches'):
            nome, cor, tile, fundo = {
                'hospital': ('HOSPITAL', (1.05, 1.05, 1.05), REBOCO, (.8, .05, .05)),
                'delegacia': ('DELEGACIA', (.45, .6, 1.0), REBOCO, (.02, .1, .4)),
                'armas': ('ARMAS', (.55, .7, .45), TIJOLO, (.05, .25, .08)),
                'roupas': ('ROUPAS', (1.0, .65, .9), REBOCO, (.5, .05, .45)),
                'lanches': ('LANCHES', (1.0, .9, .45), REBOCO, (.85, .3, .02))}[tipo]
            lote(CALCADA, (.9, .9, .92))
            alto = 16 if tipo == 'hospital' else 9.6
            predio(mx, mz + 4, 24, 16, alto, tile, cor)
            letreiro(m, nome, mx, 3.55, mz - 4.3, 18, 1.2, fundo)
            if tipo == 'hospital':
                m.caixa(mx, 11, mz - 4.15, 1.0, 3.4, .1, (1, .03, .03), LUZ)
                m.caixa(mx, 12.2, mz - 4.15, 3.4, 1.0, .1, (1, .03, .03), LUZ)
            for dx in (-15, 15):
                arvore(mx + dx, mz - 12, .8)
        elif tipo == 'casa':
            lote(GRAMA)
            casa(mx - 2, mz + 10, (1, .95, .8))
            letreiro(m, 'SUA CASA', mx - 2, 2.75, mz + 3.6, 12, .8, (.02, .3, .3))
            m.cil(mx + 10, .14, mz - 10, 5.0, .03, (.55, .55, .58), tile=LAJE, lados=20)
            for dx in (-1.2, 1.2):
                m.caixa(mx + 10 + dx, .18, mz - 10, .5, .02, 3.4, (1, .8, .1), LUZ)
            m.caixa(mx + 10, .18, mz - 10, 2.4, .02, .5, (1, .8, .1), LUZ)
            for dx, dz in ((-17, 17), (17, 17), (-17, 2), (17, 2)):
                arvore(mx + dx, mz + dz)
        elif tipo == 'posto':
            lote(ASFALTO, (1.2, 1.2, 1.2))
            letreiro(m, 'POSTO', mx, 4.6, mz + 11.6, 14, .9, (.6, .04, .02), 1)
            m.caixa(mx, 4.6, mz + 5, 22, .9, 13, (1, .12, .05), PINTURA)
            m.caixa(mx, 4.55, mz + 5, 20, .06, 11, (.9, .95, 1), LUZ)
            for dx in (-8, 8):
                for dz in (1, 9):
                    m.cil(mx + dx, .14, mz + dz, .22, 4.5, (.85, .85, .85), lados=8)
                    circulos.append((mx + dx, mz + dz, .3))
            for dx in (-4, 4):
                ini = self.marca(m)
                m.caixa(mx + dx, .14, mz + 5, .9, 1.7, .6, (.95, .95, .95), PINTURA)
                m.caixa(mx + dx, 1.2, mz + 5.33, .6, .4, .04, (.3, .9, .4), LUZ)
                self.fragil(m, i, j, ini, mx + dx, mz + 5, .6)
            predio(mx, mz - 13, 18, 9, 4, REBOCO, (1, 1, 1))
        elif tipo == 'oficina':
            lote(LAJE, (.8, .78, .74))
            predio(mx, mz + 9, 30, 16, 8, TIJOLO, (1, .9, .8), loja=False)
            for dx in (-8, 8):
                m.caixa(mx + dx, .14, mz + .9, 8, 4.2, .2, (1.1, 1.12, 1.2), tile=LAJE)
                for k in range(1, 6):
                    m.caixa(mx + dx, .14 + k * .7, mz + .78, 8, .07, .05, (.25, .27, .3))
            letreiro(m, 'OFICINA', mx, 4.7, mz + .7, 18, 1.3, (.85, .35, .02))
            for k in range(3):
                solto(mx - 15 + k * 1.3, mz - 6, .55,
                      lambda: m.cil(mx - 15 + k * 1.3, .14, mz - 6, .55, 1.1, (.1, .35, .7), PINTURA, lados=10))
        elif tipo == 'pizzaria':
            lote(CALCADA, (1.0, .82, .7))
            predio(mx, mz - 5, 24, 18, 9.6, REBOCO, (1, .42, .32))
            m.esf(mx, 12.4, mz + 3.7, 2.6, 2.6, .25, (1, .72, .25), LUZ, nu=16, nv=8)     # pizza na fachada
            for dx, dy in ((-1.2, -.4), (.9, .2), (-.3, 1.2), (1.1, -1.2), (.0, -.1)):
                m.esf(mx + dx, 12.4 + dy, mz + 3.95, .42, .42, .12, (.8, .05, .02), LUZ, nu=8, nv=4)
            letreiro(m, 'PIZZARIA', mx, 3.6, mz + 4.35, 16, 1.1, (.7, .03, .02), 1)
            for dx in (-12, 12):
                ini = self.marca(m)
                m.cil(mx + dx, .14, mz + 10, .9, .08, (.95, .95, .95), lados=10)
                m.cil(mx + dx, .14, mz + 10, .07, 2.5, (.2, .2, .2), lados=6)
                m.cil(mx + dx, 2.3, mz + 10, 1.7, .7, (.9, .1, .05), lados=10, r2=.05)
                self.fragil(m, i, j, ini, mx + dx, mz + 10, .9)

    def ruas(self, m, i, j):
        ox, oz = i * B, j * B

        def trecho(a, b, vertical, existe):
            """Trecho entre dois cruzamentos, começando no nó (a, b)."""
            x, z = a * B, b * B
            if not existe:
                if vertical:
                    m.chao(x - RUA, z + RUA, x + RUA, z + B - RUA, .14, GRAMA)
                else:
                    pista = tipo_quadra(a, b) == 'aeroporto'
                    m.chao(x + RUA, z - RUA, x + B - RUA, z + RUA, .14, ASFALTO if pista else GRAMA)
                return
            linha, longe = (a if vertical else b), max(abs(a), abs(b))
            tile_rua, tom, mat = RUA_T, (1, 1, 1), ASFALTO_M
            if longe >= 5 and linha % 2:
                tile_rua, tom, mat = ASFALTO, (1.7, 1.2, .75), FOSCO        # terra
            elif linha in (1, -1, 5):
                tile_rua, tom = CALCADA, (.62, .56, .52)                    # pedra
            elif linha in (2, -5):
                tile_rua = ASFALTO                                          # sem faixa
            if linha in (-4, 3):                                            # avenida com canteiro
                for k in range(8):
                    t = RUA + k * 6
                    cx, cz = (x, z + t) if vertical else (x + t, z)
                    if 0 < k < 7:
                        m.chao(cx - (.7 if vertical else 0), cz - (0 if vertical else .7),
                               cx + (.7 if vertical else 6), cz + (6 if vertical else .7), .08, GRAMA)
                    if k in (2, 5):
                        px, pz = (x + .3, cz) if vertical else (cx, z + .3)
                        ini = self.marca(m)
                        self.instanciar(m, self.palmeira, px, pz, y=0)
                        self.fragil(m, i, j, ini, px, pz, .3)
            for s in range(8):
                t = RUA + s * 6
                tile = FAIXA if s in (0, 7) and mat == ASFALTO_M else tile_rua
                for k, (la, lb) in enumerate(((-RUA, 0), (0, RUA))):
                    u0, u1 = .003 + k * .5, .497 + k * .5
                    if vertical:
                        p = [(x + la, 0, z + t), (x + lb, 0, z + t), (x + lb, 0, z + t + 6), (x + la, 0, z + t + 6)]
                    else:
                        p = [(x + t, 0, z + la), (x + t, 0, z + lb), (x + t + 6, 0, z + lb), (x + t + 6, 0, z + la)]
                    m.face(p, [(u0, .003), (u1, .003), (u1, .997), (u0, .997)], tom, mat, tile,
                           fora=(0, 1, 0))

        def cruzamento(a, b):
            m.chao(a * B - RUA, b * B - RUA, a * B + RUA, b * B + RUA, 0, ASFALTO, mat=ASFALTO_M)
            x, z = a * B, b * B
            m.cil(x + 1.8, 0, z + 1.4, .55, .015, (.14, .13, .12), lados=12)
            m.cil(x + 1.8, 0, z + 1.4, .4, .022, (.24, .23, .22), lados=12)
            for d in (-1, 1):
                for k in range(4):
                    m.caixa(x + d * (RUA - .5), 0, z + d * (RUA - 1.6) + k * .22, .6, .014, .1, (.03, .03, .035))

        trecho(i, j, True, tem_rua(i, j, 0, 1))
        trecho(i, j, False, tem_rua(i, j, 1, 0))
        cruzamento(i, j)
        if i == N - 1:
            trecho(N, j, True, True)
            cruzamento(N, j)
        if j == N - 1:
            trecho(i, N, False, True)
            cruzamento(i, N)
            if i == N - 1:
                cruzamento(N, N)
        fora = LIM + RUA                                             # mar em volta do mapa
        xa = -fora - 90 if i == -N else ox - (RUA if i == -N else 0)
        xa, xb = (-fora - 90 if i == -N else ox), (fora + 90 if i == N - 1 else ox + B)
        if j == -N:
            m.chao(xa, -fora - 90, xb, -fora, -.6, AGUA, mat=AGUA_M, rep=8, passo=3.5)
        if j == N - 1:
            m.chao(xa, fora, xb, fora + 90, -.6, AGUA, mat=AGUA_M, rep=8, passo=3.5)
        za, zb = (-fora if j == -N else oz), (fora if j == N - 1 else oz + B)
        if i == -N:
            m.chao(-fora - 90, za, -fora, zb, -.6, AGUA, mat=AGUA_M, rep=8, passo=3.5)
        if i == N - 1:
            m.chao(fora, za, fora + 90, zb, -.6, AGUA, mat=AGUA_M, rep=8, passo=3.5)


# ---------------------------------------------------------------- shaders
VS = '''
#ifdef GL_ES
precision highp float;
#endif
attribute vec3 vPos; attribute vec3 vNor; attribute vec2 vUV; attribute vec3 vCor; attribute vec3 vInfo;
uniform mat4 modelview_mat;   // posição e giro da instância
uniform vec4 color;           // cor da instância (a = balanço de braços e pernas)
uniform vec3 cam; uniform vec2 rot; uniform float asp; uniform float espelho; uniform float tempo;
uniform float vs_modo; uniform vec4 vs_sombra;
uniform float vs_chuva;
uniform vec2 incl;
varying float vA;             // altura acima do chão
varying vec4 vD;              // posição no modelo + código do estrago
vec4 zonas(vec3 l, float c){          // força em frente, trás, esquerda, direita
  vec4 n = vec4(mod(c, 4.0), mod(floor(c/4.0), 4.0), mod(floor(c/16.0), 4.0), mod(floor(c/64.0), 4.0))/3.0;
  float alto = smoothstep(0.72, 0.92, l.y);
  return n*vec4(smoothstep(1.3, 2.2, l.z), smoothstep(1.3, 2.2, -l.z),
                smoothstep(0.6, 0.95, -l.x)*alto, smoothstep(0.6, 0.95, l.x)*alto);
}
float mar(vec2 p, float w){
  return 0.20*sin(dot(p, vec2(0.21, 0.13)) + w*25.0) + 0.12*sin(dot(p, vec2(-0.17, 0.36)) + w*37.0)
       + 0.05*sin(dot(p, vec2(0.7, 0.4)) + w*53.0) + 0.14*sin(max(abs(p.x), abs(p.y))*0.35 + w*40.0);
}
float chao(vec2 p){
  vec2 g = p;
  for (int i = 0; i < 3; i++) {
    g.x = p.x - (30.0*smoothstep(-200.0,-110.0,g.y) - 30.0*smoothstep(60.0,150.0,g.y));
    g.y = p.y - (24.0*smoothstep(-90.0,-10.0,g.x) - 36.0*smoothstep(180.0,280.0,g.x));
  }
  float borda = smoothstep(0.0, 110.0, 426.0 - max(abs(g.x), abs(g.y)));
  float h = (2.4 + 1.2*sin(g.x/31.0 + 0.5)*sin(g.y/37.0 + 1.3) + 0.7*sin((g.x + 0.6*g.y)/29.0)
             + 0.5*sin((g.y - 0.5*g.x)/23.0 + 2.0))*borda;
  vec2 a = g - vec2(-330.0, 270.0), b = g - vec2(330.0, 270.0);
  float ta = max(1.0 - dot(a,a)/7744.0, 0.0), tb = max(1.0 - dot(b,b)/7744.0, 0.0);
  return h + 12.0*(ta*ta + tb*tb);
}
varying vec4 vP; varying vec4 vN; varying vec4 vC; varying vec2 vT;
varying vec4 frag_color; varying vec2 tex_coord0;   // exigidas pelo shader padrão do Kivy ao ligar
void main(){
  frag_color = vec4(1.0); tex_coord0 = vec2(0.0);
  vec3 l = vPos, n = vNor;
  float mat = vInfo.x, anim = vInfo.z;
  // color.a = modo*10 + valor: 0 andar, 1 nadar, 2 pular, 3 mirar, 4 soco, 5 boiar
  float modo = floor((color.a + 5.0)/10.0);
  if (modo == 1.0 && mat > 8.5 && mat < 9.5) { gl_Position = vec4(2.0, 2.0, 2.0, 1.0); return; }
  if (anim > 0.5) {                       // braços e pernas
    float a = color.a - modo*10.0;
    bool perna = anim < 2.5;
    float sinal = (anim < 1.5 || anim > 3.5) ? 1.0 : -1.0;
    float ang = a*sinal, joelho = perna ? max(a*sinal, 0.0)*1.3 : 0.0;
    if (modo == 1.0) {
      if (perna) { ang = 0.35*sin(a*2.0)*sinal; joelho = 0.25 + 0.2*sin(a*2.0)*sinal; }
      else ang = a + (anim > 3.5 ? 3.14159 : 0.0);
    } else if (modo == 2.0) {
      if (perna) { ang = mix(-0.6, sinal*0.9, a); joelho = mix(1.3, anim < 1.5 ? 0.5 : 1.4, a); }
      else ang = mix(-2.4, sinal*1.2, a);
    } else if (modo == 3.0) { if (!perna) ang = anim > 3.5 ? -1.5708 : -1.25; }
    else if (modo == 4.0) { if (anim > 3.5) ang = -1.5708; }
    else if (modo == 5.0) {
      if (perna) { ang = -0.35 + 0.4*a*sinal; joelho = 0.8 - 0.4*a*sinal; }
      else ang = -1.2 + 0.35*a*sinal;
    }
    if (perna && vPos.y < 0.501) {        // dobra o joelho
      float c = cos(joelho), s = sin(joelho), y = l.y - 0.5;
      l = vec3(l.x, 0.5 + y*c - l.z*s, y*s + l.z*c);
      n = vec3(n.x, n.y*c - n.z*s, n.y*s + n.z*c);
    }
    float piv = perna ? 0.92 : 1.45;
    float c = cos(ang), s = sin(ang), y = l.y - piv;
    l = vec3(l.x, piv + y*c - l.z*s, y*s + l.z*c);
    n = vec3(n.x, n.y*c - n.z*s, n.y*s + n.z*c);
  }
  vec3 cor = vCor.x < -0.5 ? color.rgb : vCor;
  if (mat > 13.5 && mat < 15.5) {         // fumaça e fogo sobem
    float v = fract(tempo*0.9 + vCor.x);
    l = vPos*(1.0+v*2.6) + vec3((vCor.y-0.5)*(0.6+v*1.6), v*3.2, (vCor.x-0.5)*0.9);
    cor = mat > 14.5 ? mix(vec3(1.0,0.8,0.15), vec3(0.85,0.12,0.0), v) : vec3(0.06 + v*0.22);
    if (mat > 14.5) l.y *= 0.45;
  }
  if (mat > 5.5 && mat < 6.5) {           // partículas animadas na GPU
    float v = fract(tempo*1.4 + vCor.x);
    l = vPos*(0.5+v*2.5) + vec3((vCor.y-0.5)*2.4, 0.15+v*1.3, -2.3-v*5.0);
    if (color.a < 0.5) l.y = -80.0;
    cor = vec3(0.55,0.5,0.42);
  }
  vD = vec4(vPos, 0.0);
  if (color.a > 99.5 && (mat < 5.5 || (mat > 7.5 && mat < 8.5))) {       // lataria amassada
    vD.w = floor(color.a - 100.0 + 0.5);
    vec4 z = zonas(vPos, vD.w);
    float r = fract(sin(dot(floor(vPos*5.0 + 0.5), vec3(12.9, 78.2, 37.7)))*437.5);
    l.z -= z.x*(0.22 + 0.3*r) - z.y*(0.22 + 0.3*r);
    l.x += z.z*(0.12 + 0.22*r) - z.w*(0.12 + 0.22*r);
    l.y -= (z.x + z.y)*0.14*r + (z.z + z.w)*0.07*(r - 0.5);
    n = normalize(n + vec3(r - 0.5, fract(r*7.0) - 0.5, fract(r*13.0) - 0.5)*dot(z, vec4(1.0)));
  }
  vec3 P = (modelview_mat*vec4(l, 1.0)).xyz;
  vec3 N = (modelview_mat*vec4(n, 0.0)).xyz;
  if (mat > 15.5 && mat < 16.5) {         // chuva: caixa de gotas em volta da câmera
    vec3 sem = vCor;
    if (fract(sem.x*7.13 + sem.z*3.71) > vs_chuva) { gl_Position = vec4(2.0, 2.0, 2.0, 1.0); return; }
    float y = cam.y - 6.0 + mod(sem.y*16.0 - tempo*20.0 - cam.y, 16.0) + vPos.y*0.75;
    P = vec3(cam.x + mod(sem.x*36.0 - cam.x, 36.0) - 18.0, y, cam.z + mod(sem.z*36.0 - cam.z, 36.0) - 18.0);
    if (length(P.xz - cam.xz) < 4.0) { gl_Position = vec4(2.0, 2.0, 2.0, 1.0); return; }   // perto vira um risco enorme
    P.x += vPos.y*0.09;                   // inclinação do vento
    P += vec3(rot.x, 0.0, -rot.y)*vPos.x*0.014;
  }
  if (mat > 17.5 && mat < 18.5) {         // respingo: color.a = idade de 0 a 1
    float v = color.a, ang = vCor.x*6.2832, raio = (0.3 + vCor.y*1.4)*v;
    P = (modelview_mat*vec4(cos(ang)*raio, (1.0 + vCor.z*1.6)*v*(1.0 - v)*3.0 + 0.05, sin(ang)*raio, 1.0)).xyz;
    P += (vec3(rot.x, 0.0, -rot.y)*vPos.x*(0.03 + 0.07*vCor.z*vCor.z) + vec3(0.0, vPos.y*(0.07 + 0.13*vCor.z*vCor.z), 0.0))*(1.0 - v);
  }
  if (mat > 18.5 && vUV.y < -0.5) {       // a parte da ressaca que fica no mar acompanha as ondas
    float beira = clamp((vUV.y + 2.0)*0.5, 0.0, 1.0);
    P.y = mix(mar(P.xz, tempo*0.0628318) - 0.56, 0.06, beira);
  }
  if (mat > 10.5 && mat < 11.5 && P.y < 0.0) {   // ondas do mar
    float onda = mar(P.xz, tempo*0.0628318);
    P.y += onda;
    cor = mix(cor*vec3(0.75,0.9,1.0), cor*vec3(1.0,1.3,1.2), smoothstep(-0.3,0.2,onda));
    cor = mix(cor, vec3(0.9,0.97,1.0), smoothstep(0.22,0.42,onda));
  }
  vT = vUV; vC = vec4(cor, vInfo.y);
  float T = chao(P.xz);
  vA = P.y - T;
  if (vs_modo > 0.5) {                    // passada do mapa de sombras (vista do sol)
    vec2 g = P.xz + vs_sombra.zw*P.y;
    vP = vec4(P, 0.0); vN = vec4(N, mat);
    gl_Position = vec4((g - vs_sombra.xy)/115.0, 0.99 - P.y/40.0, 1.0);
    return;
  }
  vec3 q = vec3(P.x, espelho > 0.0 ? P.y : 2.0*T - P.y, P.z) - cam;
  float x = q.x*rot.x - q.z*rot.y, z = q.x*rot.y + q.z*rot.x;
  float yv = q.y*incl.x - z*incl.y, zv = q.y*incl.y + z*incl.x;
  vP = vec4(P, zv); vN = vec4(N, mat);
  gl_Position = vec4(x*1.5/asp, yv*1.5 + zv*0.22, zv*1.0025 - 1.0, zv);
}
'''

FS = '''
#ifdef GL_ES
#ifdef GL_FRAGMENT_PRECISION_HIGH
precision highp float;
#else
precision mediump float;
#endif
#endif
varying vec4 vP; varying vec4 vN; varying vec4 vC; varying vec2 vT;
uniform sampler2D atlas; uniform sampler2D atlasN; uniform sampler2D atlasB;
uniform sampler2D sombraTex; uniform sampler2D reflexoTex;
uniform vec3 olho; uniform vec2 res; uniform vec4 fs_sombra; uniform vec3 solDir;
uniform float fs_corte; uniform float fs_modo;
uniform sampler2D atlasL;
uniform vec3 solCor; uniform vec3 nevCor; uniform vec3 ambCima; uniform vec3 ambBaixo;
uniform float qual;
uniform vec4 casaLuz;          // casa em que você está: centro (x, altura do forro, z) e ligado
varying float vA;
uniform float noite; uniform float chuva; uniform float fs_tempo; uniform vec4 farol; uniform float farolOn;
float ruido(vec2 p){ return fract(sin(dot(floor(p), vec2(12.9898,78.233)))*437.5853); }
float suave(vec2 p){ vec2 f = fract(p); f = f*f*(3.0-2.0*f);
  return mix(mix(ruido(p), ruido(p+vec2(1.0,0.0)), f.x), mix(ruido(p+vec2(0.0,1.0)), ruido(p+vec2(1.0,1.0)), f.x), f.y); }
vec3 ceu(vec3 r){ return mix(nevCor*1.3, ambCima*1.5, clamp(r.y*2.0,0.0,1.0)); }
float tapa(vec2 g, float y){
  vec4 t = texture2D(sombraTex, g);
  return step((t.r*255.0 + t.g)*0.25, y + 0.55);
}
float redonda(vec2 g, float y, float raio){    // filtro circular: arredonda os cantos e tira o serrilhado
  vec2 p = g*1024.0 - 0.5, b = floor(p), f = p - b;
  float soma = 0.0, peso = 0.0;
  int ini = raio > 2.5 ? -2 : -1;
  for (int i = 0; i < 6; i++) {
    for (int j = 0; j < 6; j++) {
      vec2 k = vec2(float(i + ini), float(j + ini));
      vec2 d = (k - f)/raio;
      float w = max(1.0 - dot(d, d), 0.0);
      if (w > 0.0) { w *= w; soma += w*tapa((b + k + 0.5)/1024.0, y); peso += w; }
    }
  }
  return smoothstep(0.2, 0.8, soma/peso);
}
float caustica(vec2 p){                        // rede de luz; ciclo de 100 s sem salto
  float t = fs_tempo*0.0628318;
  p += 0.7*sin(p.yx*1.3 + t*vec2(11.0, 13.0));
  p += 0.45*sin(p.yx*2.1 - t*vec2(17.0, 7.0));
  float a = abs(sin(p.x*1.6 + t*9.0) + sin(p.y*1.6 - t*8.0))*0.5;
  float b = abs(sin((p.x+p.y)*1.1 + t*6.0) + sin((p.x-p.y)*1.2 - t*5.0))*0.5;
  return pow(1.0 - min(min(a, b), 1.0), 5.0);
}
float mar(vec2 p, float w){
  return 0.20*sin(dot(p, vec2(0.21, 0.13)) + w*25.0) + 0.12*sin(dot(p, vec2(-0.17, 0.36)) + w*37.0)
       + 0.05*sin(dot(p, vec2(0.7, 0.4)) + w*53.0) + 0.14*sin(max(abs(p.x), abs(p.y))*0.35 + w*40.0);
}
varying vec4 vD;
vec4 zonas(vec3 l, float c){          // força em frente, trás, esquerda, direita
  vec4 n = vec4(mod(c, 4.0), mod(floor(c/4.0), 4.0), mod(floor(c/16.0), 4.0), mod(floor(c/64.0), 4.0))/3.0;
  float alto = smoothstep(0.72, 0.92, l.y);
  return n*vec4(smoothstep(1.3, 2.2, l.z), smoothstep(1.3, 2.2, -l.z),
                smoothstep(0.6, 0.95, -l.x)*alto, smoothstep(0.6, 0.95, l.x)*alto);
}
uniform vec4 onda0; uniform vec4 onda1; uniform vec4 onda2; uniform vec4 onda3;
vec3 anel(vec2 p, vec4 o){                     // xy: direção da inclinação, z: crista
  vec2 d = p - o.xy;
  float r = length(d) + 0.001, idade = mod(fs_tempo - o.z, 100.0);
  if (o.w <= 0.0 || idade > 1.5) return vec3(0.0);
  float f = r - idade*3.0;
  float a = sin(f*7.0)*exp(-abs(f)*1.8)*(1.0 - idade/1.5)*o.w;
  return vec3(d/r*a, a);
}
vec3 aneis(vec2 p){ return anel(p, onda0) + anel(p, onda1) + anel(p, onda2) + anel(p, onda3); }
vec3 onda(vec2 p){                             // normal da superfície
  float t = fs_tempo*0.0628318;
  vec2 g = vec2(0.8, 0.3)*cos(dot(p, vec2(0.8, 0.3))*1.2 + t*19.0)
         + vec2(-0.4, 0.9)*cos(dot(p, vec2(-0.4, 0.9))*1.9 + t*27.0)
         + vec2(0.6, -0.7)*cos(dot(p, vec2(0.6, -0.7))*3.3 + t*41.0)*0.6;
  g += chuva*1.6*vec2(sin(p.x*9.0 + t*90.0)*sin(p.y*7.0), sin(p.y*8.0 - t*80.0)*sin(p.x*6.0));
  float w = fs_tempo*0.0628318;
  vec2 G = vec2(0.21, 0.13)*0.20*cos(dot(p, vec2(0.21, 0.13)) + w*25.0)
         + vec2(-0.17, 0.36)*0.12*cos(dot(p, vec2(-0.17, 0.36)) + w*37.0)
         + vec2(0.7, 0.4)*0.05*cos(dot(p, vec2(0.7, 0.4)) + w*53.0);
  G += (abs(p.x) > abs(p.y) ? vec2(sign(p.x), 0.0) : vec2(0.0, sign(p.y)))*0.049*cos(max(abs(p.x), abs(p.y))*0.35 + w*40.0);
  vec2 inc = g*0.075 + G*1.8 + aneis(p).xy*0.5;
  return normalize(vec3(-inc.x, 1.0, -inc.y));
}
void main(){
  vec3 P = vP.xyz; float D = vP.w;
  float M = floor(vN.w + 0.5), t = floor(vC.a + 0.5);
  if (fs_corte > 0.5 && vA < 0.2) discard;
  vec2 org = vec2(mod(t, 4.0), floor((t + 0.5)/4.0))*0.25;
  vec2 f = fract(vT);
  vec2 a_uv = org + clamp(f, 0.004, 0.996)*0.25;
  vec4 tex = texture2D(atlas, a_uv);
  if (M == 19.0) {                                            // onda que entra na praia
    if (fs_modo > 0.5) discard;
    float s = vT.x, d = vT.y;
    // 14 ondas a cada 100 s (uma a cada 7 s); cada trecho da praia chega num momento um pouco diferente
    float p = fract(fs_tempo*0.14 + 0.07*sin(s*0.045) + 0.035*sin(s*0.13));
    float sobe = p < 0.38 ? sin(p/0.38*1.5708) : 0.5 + 0.5*cos((p - 0.38)/0.62*3.14159);
    float alcance = 9.8 + 1.1*sin(s*0.021) + 0.6*sin(s*0.087);
    float borda = 0.35*sin(s*0.8 + p*6.28318) + 0.18*sin(s*2.1);         // contorno irregular
    float frente = -1.8 + (alcance + 1.8)*sobe + borda*sobe;
    float fundo = frente - d;                                            // > 0: tem água aqui
    float luz = 1.0 - 0.65*noite;
    vec3 c; float a;
    if (fundo > 0.0) {
      c = mix(vec3(0.24, 0.50, 0.50), vec3(0.04, 0.22, 0.29), smoothstep(0.0, 6.0, fundo));
      a = clamp(0.45 + fundo*0.11, 0.45, 0.9);
      float bolha = suave(vec2(s, d - frente)*2.3);
      float espuma = (1.0 - smoothstep(0.15, 1.3, fundo))*(0.65 + 0.35*bolha);
      espuma = max(espuma, smoothstep(0.62, 0.85, suave(vec2(s*0.8, (d - frente)*1.7)))*0.5*(1.0 - smoothstep(1.0, 4.0, fundo)));
      c = mix(c, vec3(0.93, 0.97, 1.0), espuma);
      a = max(a, espuma*0.95);
    } else if (d < 0.0) {                                                // o mar recuou: fundo de areia molhada
      c = vec3(0.34, 0.26, 0.16); a = 1.0;
    } else {                                                             // areia molhada que vai secando
      float seca = p < 0.38 ? 0.3 : 1.0 - 0.7*(p - 0.38)/0.62;
      c = vec3(0.16, 0.10, 0.05);
      a = 0.6*seca*(1.0 - smoothstep(alcance - 0.8, alcance, d));
    }
    c = mix(c*luz, nevCor*0.72, 1.0 - exp(-D*0.0038));
    gl_FragColor = vec4(c, a);
    return;
  }
  if (M == 16.0) {                                            // gota de chuva
    if (fs_modo > 0.5) discard;
    gl_FragColor = vec4(mix(vec3(0.82, 0.88, 0.98), vec3(0.45, 0.55, 0.75), noite), 0.42*clamp(1.0 - D/34.0, 0.0, 1.0));
    return;
  }
  if (M == 17.0 || M == 18.0) {                               // rastro de pneu e respingo
    if (fs_modo > 0.5) discard;
    if (M == 17.0) gl_FragColor = vec4(mix(vec3(0.015, 0.015, 0.018), vec3(0.16, 0.09, 0.04), vC.g), vC.r*(1.0 - smoothstep(30.0, 90.0, D)));
    else {                                                    // gota redonda com brilho
      float r = length(vT*2.0 - 1.0);
      if (r > 1.0) discard;
      vec3 gota = mix(vec3(0.72, 0.88, 1.0), vec3(0.3, 0.4, 0.55), noite);
      gota += vec3(0.4)*max(0.0, 1.0 - length(vT*2.0 - vec2(0.65, 1.35))*2.0)*(1.0 - noite);
      gl_FragColor = vec4(gota, 0.85*(1.0 - 0.6*r*r));
    }
    return;
  }
  if (M == 5.0 && tex.a < 0.5) discard;                       // mapa alfa das folhas
  if (fs_modo > 0.5) {                                        // grava a altura no mapa de sombras
    float h = clamp(P.y*4.0, 0.0, 255.0);
    gl_FragColor = vec4(floor(h)/255.0, fract(h), 0.0, 1.0);
    return;
  }
  if (M == 9.0) { gl_FragColor = vec4(0.0, 0.0, 0.0, 0.75*clamp(1.0-length(vT*2.0-1.0), 0.0, 1.0)); return; }
  if (M == 10.0) { gl_FragColor = vec4(vC.rgb*1.2, 0.3*clamp(1.0 - vA/12.0, 0.0, 1.0)); return; }
  if (M == 6.0 && ruido(gl_FragCoord.xy*0.5) < 0.6) discard;
  if (M > 13.5) {
    if (ruido(gl_FragCoord.xy*0.5 + fs_tempo*9.0) < 0.45) discard;
    gl_FragColor = vec4(M > 14.5 ? vC.rgb*1.4 : vC.rgb*(1.0 - 0.6*noite), 1.0); return;
  }
  if (M == 12.0) {                                            // letreiros com texto
    float letra = texture2D(atlasL, vec2(vT.x, (t + clamp(vT.y, 0.03, 0.97))/16.0)).a;
    vec3 pl = mix(vC.rgb, vec3(1.0, 0.97, 0.9), letra)*(0.55 + 0.35*noite + 0.25*letra);
    gl_FragColor = vec4(mix(pl, nevCor*0.72, 1.0 - exp(-D*0.0038)), 1.0); return;
  }
  if (qual > 1.5) {                                           // baixo e fudido
    vec4 s = texture2D(atlasB, org + clamp(f, 0.035, 0.965)*0.25);
    vec3 b = M == 7.0 ? mix(vC.rgb, tex.rgb, tex.a) : s.rgb*vC.rgb;
    if (qual > 2.5) { gl_FragColor = vec4(b*(0.8 + 0.2*abs(normalize(vN.xyz).y)), 1.0); return; }
    vec3 c = b*(0.55 + 0.5*max(dot(normalize(vN.xyz), solDir), 0.0))*(1.0 - 0.55*noite);
    if (M == 4.0 || M == 13.0) c = vC.rgb;
    if (M == 11.0) c += vec3(0.25, 0.4, 0.4)*caustica(P.xz*0.8)*(1.0 - 0.7*noite)*(1.0 - smoothstep(20.0, 70.0, D));
    gl_FragColor = vec4(mix(c, nevCor*0.72, 1.0 - exp(-D*0.0038)), 1.0); return;
  }
  float longe = smoothstep(26.0, 95.0, D);
  vec3 rgb = tex.rgb;
  if (longe > 0.0) rgb = mix(rgb, texture2D(atlasB, org + clamp(f, 0.035, 0.965)*0.25).rgb, longe);
  vec3 base = M == 7.0 ? mix(vC.rgb, tex.rgb, tex.a) : rgb*vC.rgb;
  vec3 n = normalize(vN.xyz), emis = vec3(0.0);
  float rug = 0.85, metal = 0.0, poca = 0.0;
  if (qual < 0.5 && (M < 1.5 || M == 3.0) && longe < 1.0) {                 // mapa de normais
    vec3 T = vec3(1.0,0.0,0.0), Bt = vec3(0.0,0.0,1.0);
    if (abs(n.y) < 0.5) { T = normalize(vec3(n.z, 0.0, -n.x)); Bt = vec3(0.0,1.0,0.0); }
    vec2 mn = texture2D(atlasN, a_uv).xy*2.0 - 1.0;
    n = normalize(n + (T*mn.x + Bt*mn.y)*(1.0-longe)*0.8);
  }
  if (M == 1.0) {
    rug = 0.6;
    rug = mix(rug, 0.08, poca);
  }
  else if (M == 2.0) { rug = 0.3; metal = 0.45; }
  else if (M == 3.0 && tex.a < 0.5 && abs(n.y) < 0.6) {       // vidro das janelas
    float sorte = ruido(floor(vT) + floor(vC.rg*91.0) + vec2(t*7.0, 0.0));
    base = mix(vec3(0.07,0.11,0.18), tex.rgb*0.45, 0.5); rug = 0.08; metal = 0.65;
    if (sorte > (t == 8.0 ? 0.35 : 0.8 - 0.3*noite)) { emis = vec3(1.0,0.72,0.36)*(0.55+0.45*tex.b)*(0.25+0.85*noite); metal = 0.1; }
  }
  else if (M == 4.0) emis = vC.rgb*(0.8 + 1.0*noite);
  else if (M == 13.0) emis = vC.rgb*(0.3 + 2.2*step(0.5, fract(fs_tempo*2.5 + (vC.r > vC.b ? 0.0 : 0.5))));
  else if (M == 8.0) { rug = 0.14; metal = 0.75; }
  else if (M == 11.0) { rug = 0.06; metal = 0.3; poca = 0.75; }
  if (vD.w > 0.5 && (M == 2.0 || M == 8.0)) {                 // riscos e cicatrizes
    vec4 z = zonas(vD.xyz, vD.w);
    float f = clamp(z.x + z.y + z.z + z.w, 0.0, 1.0);
    vec2 q = vec2(vD.x + vD.z, vD.y);
    float torto = suave(q*5.0)*1.6;
    float a1 = step(0.86, fract(q.y*11.0 + q.x*2.3 + torto))*step(0.45, suave(q*2.6));
    float a2 = step(0.9, fract(q.y*7.0 - q.x*4.1 - torto))*step(0.55, suave(q*3.1 + 9.0));
    float risco = max(a1, a2)*smoothstep(0.05, 0.3, f);
    base = mix(base*(1.0 - 0.45*f*suave(q*4.0 + 3.0)), vec3(0.62, 0.63, 0.66), risco*0.9);
    metal = mix(metal, 0.7, risco); rug = mix(rug, 0.55, f);
  }
  if (M == 1.0) {    // poças: só no asfalto
    float mancha = sin(P.x*0.23 + 1.7*sin(P.z*0.11))*sin(P.z*0.19 + 1.3*sin(P.x*0.13));
    poca = smoothstep(0.76, 0.88, mancha);
    n = normalize(mix(n, vec3(0.0,1.0,0.0), poca));
    rug = mix(rug, 0.08, poca);
    base *= 1.0 - 0.15*poca;
    float w = fs_tempo*0.0628318;                              // água da poça se mexendo
    vec3 an = aneis(P.xz);
    float molhada = max(poca, 0.55*chuva);
    vec2 mexe = vec2(sin(P.x*4.0 + P.z*1.7 + w*30.0), sin(P.z*3.5 - P.x*2.1 + w*23.0))*0.05 + an.xy*0.7;
    n = normalize(n + vec3(mexe.x, 0.0, mexe.y)*molhada);
    base = mix(base, vec3(0.12, 0.2, 0.28), 0.18*poca) + vec3(0.3, 0.38, 0.45)*max(an.z, 0.0)*molhada*(1.0 - 0.6*noite);
    if (chuva > 0.01) poca = max(poca, 0.55*chuva);
  }
  if (chuva > 0.01 && M < 3.5) {                              // tudo molhado
    rug = mix(rug, rug*0.45, chuva);
    if (M == 1.0) poca = max(poca, 0.55*chuva);
    if (M == 0.0) base *= 1.0 - 0.25*chuva;
  }
  vec3 L = solDir, V = normalize(olho - P), H = normalize(L+V);
  float nl = max(dot(n,L),0.0), nv = max(dot(n,V),0.05), nh = max(dot(n,H),0.0);
  float luz = 1.0;
  vec2 g = (P.xz + fs_sombra.zw*P.y - fs_sombra.xy)/230.0 + 0.5;
  if (g.x > 0.004 && g.x < 0.996 && g.y > 0.004 && g.y < 0.996)    // mapa de sombras arredondado
    luz = redonda(g, P.y, qual > 0.5 ? 2.0 : 3.0);       // ALTO usa um raio maior
  // PBR: distribuição GGX, geometria de Smith e Fresnel de Schlick
  float a = rug*rug, d = nh*nh*(a*a-1.0)+1.0, Dg = a*a/(3.14159*d*d);
  float k = (rug+1.0)*(rug+1.0)/8.0;
  float G = (nl/(nl*(1.0-k)+k)) * (nv/(nv*(1.0-k)+k));
  vec3 F0 = mix(vec3(0.04), base, metal);
  vec3 F = F0 + (1.0-F0)*pow(1.0-max(dot(H,V),0.0), 5.0);
  vec3 sol = solCor;
  vec3 cor = (base*(1.0-metal)*(1.0-F) + min(Dg*F*G/(4.0*nl*nv + 0.05)*3.14159, vec3(2.0)))*sol*nl*luz;
  // luz baseada em imagem (céu calculado)
  vec3 r = reflect(-V, n);
  cor += base*mix(ambBaixo, ambCima, n.y*0.5+0.5);
  vec3 amb = mix(ceu(r), vec3(0.4,0.45,0.55), rug);
  vec3 Fa = F0 + (max(vec3(1.0-rug), F0)-F0)*pow(1.0-nv, 5.0);
  cor += amb*Fa*(1.0-rug*0.7);
  if (M == 2.0) {                                             // verniz: segunda camada lisa
    float fv = 0.04+0.96*pow(1.0-nv,5.0);
    cor = cor*(1.0-fv) + ceu(r)*fv + sol*pow(nh, 220.0)*luz;
  }
  if (noite > 0.01 && vA < 8.0) {                            // luz dos postes no chão e nas paredes
    vec2 gp = P.xz;
    for (int i = 0; i < 2; i++) {
      gp.x = P.x - (30.0*smoothstep(-200.0,-110.0,gp.y) - 30.0*smoothstep(60.0,150.0,gp.y));
      gp.y = P.z - (24.0*smoothstep(-90.0,-10.0,gp.x) - 36.0*smoothstep(180.0,280.0,gp.x));
    }
    vec2 q = mod(gp, 60.0) - 6.0;
    float l1 = length(vec2(min(abs(q.x-12.0), abs(q.x-36.0)), min(abs(q.y+0.15), abs(q.y-48.15))));
    float l2 = length(vec2(min(abs(q.x+0.15), abs(q.x-48.15)), min(abs(q.y-12.0), abs(q.y-36.0))));
    float dl = min(l1, l2);
    cor += base*vec3(1.0,0.7,0.36)*(2.4*noite*exp(-dl*dl/40.0)*(1.0 - smoothstep(3.0, 8.0, vA)));
  }
  if (farolOn > 0.5 && vA < 3.0) {                           // faróis do seu veículo
    vec2 v = P.xz - farol.xy;
    float fr = dot(v, farol.zw), lado = abs(v.x*farol.w - v.y*farol.z);
    if (fr > 1.5 && fr < 32.0)
      cor += base*vec3(1.0,0.94,0.78)*(2.6*noite*(1.0 - fr/32.0)*clamp(1.0 - lado/(1.2 + fr*0.22), 0.0, 1.0));
  }
  if (casaLuz.w > 0.5) {                                     // lâmpada da sala
    vec3 da = casaLuz.xyz - P;
    if (abs(da.x) < 5.6 && abs(da.z) < 5.6 && da.y > -0.6)
      cor += base*vec3(1.0, 0.82, 0.58)*(0.35 + 0.9*max(dot(n, normalize(da)), 0.0))/(1.0 + dot(da, da)*0.035);
  }
  cor += emis;
  if (M != 11.0) cor += ambCima*pow(1.0 - nv, 3.0)*(1.0 - max(n.y, 0.0))*0.35;   // luz de contorno
  if (M == 11.0) {                                            // água: refração + cáusticas
    vec3 no = onda(P.xz);
    vec3 rr = refract(-V, no, 0.75);
    float caminho = 1.7/max(-rr.y, 0.25);                     // distância até o fundo
    vec2 q = P.xz + rr.xz*caminho;                            // ponto do fundo visto
    float perto = 1.0 - smoothstep(25.0, 80.0, D);
    vec3 areia = mix(vec3(0.62, 0.53, 0.34), vec3(0.3, 0.33, 0.22), suave(q*0.45));
    areia = mix(areia, vec3(0.16, 0.2, 0.17), smoothstep(0.62, 0.8, suave(q*1.3))*perto);
    areia += vec3(0.9, 1.0, 0.8)*caustica(q*1.1)*0.75*perto*(1.0 - chuva);
    areia *= sol*0.3*(0.45 + 0.55*luz) + ambCima*0.5;
    vec3 fundo = vec3(0.02, 0.2, 0.27)*(sol*0.25 + ambCima);
    vec3 dentro = mix(areia, fundo, 1.0 - exp(-caminho*0.23));
    dentro = mix(dentro, vec3(0.03, 0.4, 0.43)*(sol*0.3 + ambCima), 0.35*(1.0 - exp(-caminho*0.5)));   // azul-turquesa
    float fres = 0.02 + 0.98*pow(1.0 - max(dot(no, V), 0.0), 5.0);
    cor = mix(dentro, ceu(reflect(-V, no)), fres);
    cor += sol*pow(max(dot(no, H), 0.0), 180.0)*luz*0.8;      // brilho do sol
    float faisca = step(0.97, ruido(floor(P.xz*7.0) + floor(fs_tempo*6.0)*17.0));
    cor += sol*faisca*pow(max(dot(no, H), 0.0), 24.0)*luz*perto*1.6;   // cintilação
    if (P.y < 0.0) {                                          // espuma nas cristas
      float w = fs_tempo*0.0628318;
      float h = mar(P.xz, w);
      float espuma = smoothstep(0.14, 0.36, h)*smoothstep(0.45, 0.8, suave(P.xz*1.6 + vec2(sin(w*9.0), cos(w*7.0))*3.0));
      espuma = max(espuma, max(aneis(P.xz).z, 0.0)*0.8);
      cor = mix(cor, sol*0.22 + ambCima*0.7, espuma*0.75);
    }
    n = no;
  }
  float nev = 1.0 - exp(-max(D, 0.0)*(0.0038 + 0.004*chuva));
  cor = mix(cor, nevCor + solCor*0.14*pow(max(dot(-V,L),0.0),6.0), nev);
  cor *= 0.72;
  if (qual < 1.5 && (M == 1.0 || M == 11.0 || poca > 0.01)) {                 // reflexo planar
    vec2 uv = gl_FragCoord.xy/res + n.xz*(qual < 0.5 ? 0.03 : 0.0);
    cor = mix(cor*(1.0-0.3*poca), texture2D(reflexoTex, uv).rgb, (M == 11.0 ? 0.06 + 0.6*pow(1.0-nv, 3.0) : M == 0.0 ? 0.42*poca : 0.04 + 0.42*poca)*(1.0-nev));
  }
  gl_FragColor = vec4(cor, 1.0);
}
'''

POS = '''
#ifdef GL_ES
#ifdef GL_FRAGMENT_PRECISION_HIGH
precision highp float;
#else
precision mediump float;
#endif
#endif
varying vec2 tex_coord0; uniform sampler2D texture0;
uniform vec2 incl;
uniform vec2 solPos; uniform float solForca;
uniform vec2 giro; uniform float prop; uniform float relogio; uniform vec3 solCeu;
uniform float qual;
uniform float noite; uniform float chuva; uniform float dourado; uniform vec3 horizonte;
float h(vec2 p){ return fract(sin(dot(p, vec2(12.9898,78.233)))*437.5853); }
float vn(vec2 p){ vec2 i = floor(p), f = fract(p); f = f*f*(3.0-2.0*f);
  return mix(mix(h(i), h(i+vec2(1.0,0.0)), f.x), mix(h(i+vec2(0.0,1.0)), h(i+vec2(1.0,1.0)), f.x), f.y); }
void main(){
  vec2 uv = tex_coord0;
  vec3 c = vec3(0.0), brilho = vec3(0.0);
  if (qual > 1.5) {
    vec4 o = texture2D(texture0, uv);
    vec3 fundo = qual > 2.5 ? vec3(0.45, 0.65, 0.9) : horizonte*(1.0 - 0.7*noite);
    gl_FragColor = vec4(mix(fundo, o.rgb, o.a), 1.0); return;
  }
  c = texture2D(texture0, uv).rgb;
  if (qual < 0.5) for (int i = 0; i < 8; i++) {                                                  // brilho HDR
    float a = float(i)*0.785;
    brilho += max(texture2D(texture0, uv + vec2(cos(a), sin(a))*0.007).rgb - 0.86, 0.0);
  }
  float ar = 1.0 - texture2D(texture0, uv).a;
  if (ar > 0.01) {                                                               // céu com nuvens e sol
    vec3 d = vec3((uv.x*2.0-1.0)*prop/1.5, (uv.y*2.0-1.22)/1.5, 1.0);
    d.yz = vec2(d.y*incl.x + d.z*incl.y, d.z*incl.x - d.y*incl.y);
    vec3 w = normalize(vec3(d.x*giro.x + d.z*giro.y, d.y, -d.x*giro.y + d.z*giro.x));
    vec3 alto = mix(mix(vec3(0.13,0.3,0.66), vec3(0.012,0.018,0.05), noite), horizonte*0.8, chuva);
    vec3 s = mix(horizonte*0.85, alto, clamp(w.y*2.4, 0.0, 1.0));
    vec2 p = w.xz/(max(w.y, 0.0)+0.16)*1.7 + vec2(relogio*0.012, 0.0);
    float nu = vn(p)*0.55 + vn(p*2.3)*0.3 + vn(p*5.1)*0.15;
    vec3 nuvem = mix(mix(vec3(0.95,0.9,0.86), vec3(1.0,0.66,0.45), dourado), vec3(0.07,0.08,0.13), noite);
    nuvem = mix(nuvem, horizonte*0.6, chuva);
    s += step(0.9975, h(floor(w.xz/(w.y+0.3)*190.0)))*noite*(1.0-chuva)*smoothstep(0.05, 0.25, w.y)*0.8;
    s = mix(s, nuvem, smoothstep(0.5 - 0.3*chuva, 0.78, nu)*smoothstep(0.02, 0.16, w.y));
    float sd = max(dot(w, solCeu), 0.0);
    vec3 astro = mix(vec3(1.0,0.66,0.32), vec3(0.6,0.7,0.95), noite);
    s += astro*(pow(sd, 700.0)*2.5 + pow(sd, 9.0)*0.3*(1.0 - 0.85*noite))*(1.0 - chuva);
    c = mix(c, s, ar);
  }
  float perto = max(0.0, 1.0 - length((uv - solPos)*vec2(1.8, 1.0)));
  float raios = 0.0;
  float forca = perto*solForca*(1.0-noite)*(1.0-chuva);
  if (forca > 0.001 && qual < 0.5) for (int i = 0; i < 12; i++) {                              // luz volumétrica
    vec2 p = mix(uv, solPos, float(i)/12.0);
    raios += (1.0 - texture2D(texture0, p).a)*(1.0 - float(i)/12.0);
  }
  c += vec3(1.0,0.75,0.4)*raios*0.034*forca;
  c = (c + brilho*0.12)*0.96;
  c = clamp((c*(2.51*c+0.03))/(c*(2.43*c+0.59)+0.14), 0.0, 1.0);                 // curva de filme
  c = mix(vec3(dot(c, vec3(0.3,0.59,0.11))), c, 1.12);
  c *= 1.0 - 0.3*dot(uv-0.5, uv-0.5);
  gl_FragColor = vec4(c, 1.0);
}
'''


# ---------------------------------------------------------------- entidades
class Ente:
    """Uma instância na cena: posição, giro e cor próprios, modelo compartilhado."""

    arfa = False      # veículos apontam para cima ou para baixo na ladeira
    estrago = 0       # código de amassados (só veículos)
    tomba, alt = False, 1.45      # capotado: levanta o modelo para não afundar

    def __init__(self, camada, modelos, cor=(1, 1, 1)):
        self.camada = camada
        self.g = InstructionGroup()
        self.visivel = False
        self.cor = cor
        self.montar(modelos)

    def montar(self, modelos):
        self.g.clear()
        self.t = Translate(0, 0, 0)
        self.r = Rotate(angle=0, axis=(0, 1, 0))
        self.p = Rotate(angle=0, axis=(1, 0, 0))
        self.i = Rotate(angle=0, axis=(0, 0, 1))
        self.e = Scale(1, 1, 1)
        self.c = Color(self.cor[0], self.cor[1], self.cor[2], 0)
        for x in (PushMatrix(), self.t, self.r, self.p, self.i, self.e, self.c):
            self.g.add(x)
        for modelo in modelos:
            for mesh in modelo.meshes():
                self.g.add(mesh)
        self.g.add(PopMatrix())

    def por(self, x, y, z, yaw, inclina=0.0, balanco=0.0):
        if self.tomba:
            y += abs(math.sin(inclina)) + max(0.0, -self.alt * math.cos(inclina))
        self.t.xyz = (x, y + chao_mundo(x, z), z)
        if self.arfa:
            dx, dz = math.sin(yaw) * 2, math.cos(yaw) * 2
            self.p.angle = -math.degrees(math.atan2(chao_mundo(x + dx, z + dz) - chao_mundo(x - dx, z - dz), 4))
        self.r.angle = math.degrees(yaw)
        self.i.angle = math.degrees(inclina)
        self.c.a = self.estrago or balanco

    def mostrar(self, sim):
        if sim != self.visivel:
            self.visivel = sim
            if sim:
                self.camada.add(self.g)
            else:
                self.camada.remove(self.g)


def bezier(p0, p1, p2, t):
    u = 1 - t
    return (u * u * p0[0] + 2 * u * t * p1[0] + t * t * p2[0], u * u * p0[1] + 2 * u * t * p1[1] + t * t * p2[1],
            u * (p1[0] - p0[0]) + t * (p2[0] - p1[0]), u * (p1[1] - p0[1]) + t * (p2[1] - p1[1]))


class Veiculo:
    def __init__(self, jogo, tipo, cor, x=0.0, z=0.0, yaw=0.0):
        self.tipo, self.moto = tipo, tipo == 'moto'
        self.x, self.z, self.yaw, self.v, self.lat, self.inclina = x, z, yaw, 0.0, 0.0, 0.0
        self.moto = tipo in ('moto', 'bike')
        self.y, self.hp, self.fogo, self.morto, self.temp, self.livre = 0.0, 100.0, 0.0, 0.0, False, False
        self.cor, self.casa = cor, None
        self.turbo, self.blindado, self.hidraulica, self.suspeito = False, False, False, False
        self.nitro, self.boost, self.vy = 0, 0.0, 0.0
        self.rolo, self.vrolo, self.beira, self.emp, self.pode_virar = 0.0, 0.0, 0.0, (0.0, 0.0), 0.0
        self.solo = None            # (x, z, altura do chão, subida) do último quadro
        self.modo, self.parado_ha, self.fantasma = 'parado', 0.0, 0.0
        self.preso, self.re, self.travado = 0.0, 0.0, 0.0   # encostado em outro, de ré, parado
        self.espera = False                                 # esperando o cruzamento esvaziar
        self.distraido, self.pressa = 0.0, 0.0              # até quando olha o celular / foge da buzina
        self.roupa = random.choice(CAMISAS)
        self.ente = Ente(jogo.camada, [jogo.modelos[tipo]], cor)
        self.piloto = None
        if self.moto or tipo == 'barco':
            self.piloto = Ente(jogo.camada, [jogo.piloto_ia], self.roupa)

    # ---- trânsito: anda pela faixa da direita e faz curvas nos cruzamentos
    def rota(self, a, b, d, frac=0.0):
        self.modo = 'ia'
        self.rolo = self.vrolo = self.inclina = self.y = 0.0
        self.no, self.d = (a + d[0], b + d[1]), d
        self.trecho_reto(a, b)
        self.s = self.comp * frac
        self.vel_alvo = random.uniform(8, 14) if not self.moto else random.uniform(10, 17)
        self.v = self.vel_alvo

    @staticmethod
    def lado(d):
        return (d[1] * 2.9, -d[0] * 2.9)

    def trecho_reto(self, a, b):
        d, r = self.d, self.lado(self.d)
        p0 = (a * B + d[0] * 8 + r[0], b * B + d[1] * 8 + r[1])
        p2 = (self.no[0] * B - d[0] * 8 + r[0], self.no[1] * B - d[1] * 8 + r[1])
        self.pts = (p0, ((p0[0] + p2[0]) / 2, (p0[1] + p2[1]) / 2), p2)
        self.comp, self.s, self.curva = B - 16, 0.0, False

    def proximo(self, escolha=None):
        if self.curva:
            a, b = self.no
            self.no = (a + self.d[0], b + self.d[1])
            self.trecho_reto(a, b)
            return
        a, b = self.no
        d = self.d
        opcoes = [o for o in (d, d, (d[1], -d[0]), (-d[1], d[0])) if tem_rua(a, b, *o)]
        novo = escolha or (random.choice(opcoes) if opcoes else (-d[0], -d[1]))
        r, r2 = self.lado(d), self.lado(novo)
        cx, cz = a * B, b * B
        p0 = (cx - d[0] * 8 + r[0], cz - d[1] * 8 + r[1])
        p2 = (cx + novo[0] * 8 + r2[0], cz + novo[1] * 8 + r2[1])
        if novo == d:
            p1 = (cx + r[0], cz + r[1])
        elif novo == (-d[0], -d[1]):
            p1 = (cx + d[0] * 7, cz + d[1] * 7)
        else:
            p1 = (cx + r[0] + r2[0], cz + r[1] + r2[1])
        self.d = novo
        self.pts = (p0, p1, p2)
        self.comp = (math.dist(p0, p1) + math.dist(p1, p2) + math.dist(p0, p2)) / 2
        self.s, self.curva = 0.0, True

    def na_rota(self):
        x, z, tx, tz = bezier(*self.pts, min(1.0, self.s / self.comp))
        m = math.hypot(tx, tz) or 1
        return x, z, tx / m, tz / m


class Pedestre:
    LADO = B - 2 * (RUA + 1.75)

    def __init__(self, jogo):
        self.ente = Ente(jogo.camada, [random.choice(jogo.modelos['gente'])], random.choice(CAMISAS))
        largo, alto = random.uniform(.9, 1.18), random.uniform(.92, 1.08)
        self.ente.e.xyz = (largo, alto, largo)
        self.i = self.j = 0
        self.s, self.dir, self.vel, self.fase = 0.0, 1, 1.4, 0.0
        self.estado, self.ate = 'normal', 0.0
        self.x = self.z = 0.0

    def nascer(self, i, j):
        self.i, self.j = i, j
        self.s = random.uniform(0, 4 * self.LADO)
        self.dir = random.choice([-1, 1])
        self.vel = random.uniform(1.0, 2.0)
        self.estado = 'normal'

    def ponto(self):
        L = self.LADO
        lado, t = divmod(self.s % (4 * L), L)
        x0, z0 = self.i * B + RUA + 1.75, self.j * B + RUA + 1.75
        x, z, dx, dz = ((x0 + t, z0, 1, 0), (x0 + L, z0 + t, 0, 1),
                        (x0 + L - t, z0 + L, -1, 0), (x0, z0 + L - t, 0, -1))[int(lado) % 4]
        return x, z, dx * self.dir, dz * self.dir


# ---------------------------------------------------------------- letreiros
LETREIROS = ['HOSPITAL', 'DELEGACIA', 'ARMAS', 'ROUPAS', 'LANCHES', 'SUA CASA', 'OFICINA', 'PIZZARIA', 'POSTO', 'ACADEMIA', 'BARBEARIA', 'BOMBEIROS',
             'AEROPORTO']


def gerar_letreiros():
    """Textura 512x512 com uma linha de 32 px para cada nome."""
    dados = bytearray(512 * 512 * 4)
    for linha, nome in enumerate(LETREIROS):
        rotulo = CoreLabel(text=nome, font_size=27, bold=True)
        rotulo.refresh()
        tex = rotulo.texture
        tex.bind()
        larg, alt = tex.size
        pixels = tex.pixels
        x0, usar = max(0, (512 - larg) // 2), min(larg, 512)
        for y in range(min(alt, 32)):
            destino = ((linha * 32 + min(alt, 32) - 1 - y) * 512 + x0) * 4
            dados[destino:destino + usar * 4] = pixels[y * larg * 4:(y * larg + usar) * 4]
    return criar_textura(512, bytes(dados))


def letreiro(m, nome, x, y, z, larg, alt, cor, frente=-1):
    a = larg / 2
    x0, x1 = (x - a, x + a) if frente < 0 else (x + a, x - a)
    m.face([(x0, y, z), (x1, y, z), (x1, y + alt, z), (x0, y + alt, z)], [(0, 0), (1, 0), (1, 1), (0, 1)], cor,
           LETREIRO, LETREIROS.index(nome), fora=(0, 0, frente))


# ---------------------------------------------------------------- sons (criados pelo próprio jogo)
TAXA = 22050


def salvar_wav(caminho, amostras):
    with wave.open(caminho, 'wb') as f:
        f.setnchannels(1)
        f.setsampwidth(2)
        f.setframerate(TAXA)
        f.writeframes(array('h', (int(max(-1.0, min(1.0, a)) * 32000) for a in amostras)).tobytes())


def abafar(s, hz):
    """Filtro passa-baixa: tira o chiado acima de hz."""
    k, y, saida = 1.0 - math.exp(-math.tau * hz / TAXA), 0.0, []
    for a in s:
        y += (a - y) * k
        saida.append(y)
    return saida


def volume_pico(s, pico=.9):
    m = max(map(abs, s)) or 1.0
    return [a * pico / m for a in s]


def emendar(s, seg=.15):
    """Mistura o fim no começo, para a repetição não dar estalo."""
    k = int(TAXA * seg)
    corpo, sobra = s[:-k], s[-k:]
    for i in range(k):
        p = i / k
        corpo[i] = corpo[i] * math.sqrt(p) + sobra[i] * math.sqrt(1 - p)
    return corpo


def somar(destino, som, inicio, vol=1.0):
    """Coloca um som dentro de outro; o que passar do fim volta ao começo (música em repetição)."""
    total = len(destino)
    for i, a in enumerate(som):
        destino[(inicio + i) % total] += a * vol


def amostras(seg, f):
    return [f(i / TAXA) for i in range(int(TAXA * seg))]


def ruido_de(semente, seg):
    r = random.Random(semente).random
    return [r() * 2 - 1 for _ in range(int(TAXA * seg))]


def tiro():
    n = ruido_de(1, .5)
    estalo, cauda = abafar(n, 5000), abafar(n, 900)
    s = []
    for i, (a, b) in enumerate(zip(estalo, cauda)):
        t = i / TAXA
        grave = math.sin(math.tau * (55 * t + 2.2 * (1 - math.exp(-t * 35))))
        s.append(math.tanh(2.5 * (a * math.exp(-t / .018) + grave * .8 * math.exp(-t / .06) + b * .9 * math.exp(-t / .11))))
    return volume_pico(s)


def soco():
    tapa = abafar(ruido_de(2, .2), 1800)
    return volume_pico([math.sin(math.tau * (110 * t + 1.8 * (1 - math.exp(-t * 40)))) * math.exp(-t / .05)
                        + tapa[i] * 1.2 * math.exp(-t / .016)
                        for i, t in enumerate(k / TAXA for k in range(len(tapa)))])


def explosao():
    n = ruido_de(3, 2.2)
    medio, fundo = abafar(n, 1400), abafar(abafar(n, 160), 160)
    r = random.Random(4).random
    s = []
    for i, (a, b) in enumerate(zip(medio, fundo)):
        t = i / TAXA
        estalos = a * 2 if r() < .004 else 0.0
        s.append(math.tanh(2.0 * (a * math.exp(-t / .12) + b * 7 * math.exp(-t / .6)
                                  + .5 * math.sin(math.tau * 38 * t) * math.exp(-t / .4) + estalos * math.exp(-t / .7))))
    return volume_pico(s)


def sino(f, seg):
    return amostras(seg, lambda t: min(1.0, t * 300) * sum(
        v * math.sin(math.tau * f * h * t) * math.exp(-t * q) for h, v, q in ((1, 1, 9), (2.01, .35, 14), (3.0, .15, 22))))


def moeda():
    s = [0.0] * int(TAXA * .55)
    somar(s, sino(988, .45), 0)
    somar(s, sino(1319, .45), int(TAXA * .09))
    return volume_pico(s, .6)


def sirene():
    """Sobe e desce suave: 2 voltas em 4 s."""
    s, fase = [], 0.0
    for i in range(TAXA * 4):
        t = i / TAXA
        fase += math.tau * (960 - 320 * math.cos(math.pi * t)) / TAXA
        s.append(math.sin(fase) + .28 * math.sin(3 * fase) + .1 * math.sin(5 * fase))
    return volume_pico(s, .5)


def chuva():
    n = ruido_de(5, 3.2)
    grosso = abafar(n, 3500)
    s = [(a - b) * .8 for a, b in zip(grosso, abafar(grosso, 400))]
    r = random.Random(6)
    for _ in range(260):                                   # pingos soltos
        f, ini = r.uniform(900, 2600), r.randrange(len(s))
        somar(s, amostras(.02, lambda t: math.sin(math.tau * f * t) * math.exp(-t * 260)), ini, r.uniform(.05, .3))
    return volume_pico(emendar(s), .45)


def buzina():
    def onda(t):
        v = sum(math.sin(math.tau * f * h * t) / h for f in (392, 494) for h in range(1, 7))
        return v * min(1.0, t / .02, (.5 - t) / .06)
    return volume_pico(amostras(.5, onda), .7)


def radar():
    return amostras(.3, lambda t: .45 * math.sin(math.tau * 1500 * t) * max(0.0, min(1.0, (t % .15) / .008, (.09 - t % .15) / .008)))


def tocar_nota(midi, seg, timbre, ataque, queda):
    f = 440 * 2 ** ((midi - 69) / 12)
    solta = seg - .03
    return amostras(seg, lambda t: min(1.0, t / ataque) * math.exp(-t * queda) * min(1.0, max(0.0, (seg - t) / (seg - solta)))
                    * sum(v * math.sin(math.tau * f * h * t) for h, v in timbre))


def musica(semente, bpm, acordes):
    """8 compassos: bateria, baixo, acordes e uma melodia que segue os acordes."""
    r = random.Random(semente)
    tempo = int(TAXA * 60 / bpm)
    s = [0.0] * (tempo * 4 * len(acordes) * 2)
    bumbo = amostras(.22, lambda t: math.sin(math.tau * (48 * t + 2.4 * (1 - math.exp(-t * 30)))) * math.exp(-t * 16))
    chiado = ruido_de(semente + 1, .2)
    caixa = [(a - b) * math.exp(-i / TAXA * 22) + .4 * math.sin(math.tau * 190 * i / TAXA) * math.exp(-i / TAXA * 30)
             for i, (a, b) in enumerate(zip(chiado, abafar(chiado, 1200)))]
    prato = [(a - b) * math.exp(-i / TAXA * 70) for i, (a, b) in enumerate(zip(chiado[:1500], abafar(chiado[:1500], 6000)))]
    meio = tempo // 2
    frase = [r.choice((0, 1, 2, 1, None)) for _ in range(8)]          # o desenho da melodia se repete
    guardadas = {}

    def nota(midi, seg, qual):
        chave = (midi, seg, qual)
        if chave not in guardadas:
            timbre, ataque, queda = {'baixo': (((1, 1), (2, .35), (3, .1)), .008, 3.0),
                                     'base': (((1, 1), (2, .25)), .05, 1.2),
                                     'voz': (((1, 1), (2, .3), (3, .18)), .012, 4.0)}[qual]
            guardadas[chave] = tocar_nota(midi, seg, timbre, ataque, queda)
        return guardadas[chave]

    seg_t = tempo / TAXA
    for compasso in range(len(acordes) * 2):
        acorde = acordes[compasso % len(acordes)]
        ini = compasso * tempo * 4
        for b in range(4):
            somar(s, bumbo if b % 2 == 0 else caixa, ini + b * tempo, .55 if b % 2 == 0 else .28)
            somar(s, prato, ini + b * tempo, .09)
            somar(s, prato, ini + b * tempo + meio, .14)
        for b, grau in ((0, 0), (1.5, 0), (2, 2), (3, 0)):
            somar(s, nota(acorde[grau] - 12, seg_t * .9, 'baixo'), ini + int(b * tempo), .3)
        for midi in acorde:
            somar(s, nota(midi, seg_t * 3.9, 'base'), ini, .055)
        for k, passo in enumerate(frase):
            if passo is None or (compasso % 4 == 3 and k > 5):
                continue
            midi = acorde[passo] + 12
            somar(s, nota(midi, seg_t * .48, 'voz'), ini + k * meio, .16)
            somar(s, nota(midi, seg_t * .48, 'voz'), ini + k * meio + meio + meio // 2, .05)    # eco
    return volume_pico([math.tanh(1.3 * a) for a in s], .8)


def suavizar(s, borda=60):
    """Entrada e saída rápidas, para os sons curtos não estalarem."""
    for i in range(min(borda, len(s) // 2)):
        s[i] *= i / borda
        s[-1 - i] *= i / borda
    return s


def receitas():
    return {
        'tiro': tiro, 'soco': soco, 'explosao': explosao, 'moeda': moeda,
        # os contínuos duram vários segundos: cada recomeço pode dar uma falhinha, então recomeçam pouco
        'sirene': lambda: sirene() * 2,
        'chuva': lambda: chuva() * 3,
        'buzina': buzina, 'radar': radar,
        # acordes em notas MIDI (60 = dó)
        'radio1': lambda: musica(11, 108, ((57, 60, 64), (53, 57, 60), (60, 64, 67), (55, 59, 62))),
        'radio2': lambda: musica(5, 86, ((62, 65, 69), (55, 59, 65), (60, 64, 71), (57, 61, 67))),
        'radio3': lambda: musica(23, 126, ((64, 67, 71), (60, 64, 67), (62, 66, 69), (59, 62, 66))),
    }


class Sons:
    REPETE = ('sirene', 'motor', 'rua', 'chuva', 'radio1', 'radio2', 'radio3')

    def __init__(self, pasta):
        self.s = {}
        self.vol_motor = self.vol_rua = 0.0
        try:
            pasta = os.path.join(pasta, 'v4')       # pasta nova: não reaproveita os sons antigos
            meus = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sons')
            os.makedirs(pasta, exist_ok=True)
            for nome, criar in list(receitas().items()) + [('motor', None), ('rua', None)]:
                # um arquivo seu em sons/ (ex.: sons/buzina.ogg) vale mais que o som criado
                meu = [os.path.join(meus, nome + e) for e in ('.ogg', '.wav', '.mp3')]
                caminho = next((c for c in meu if os.path.exists(c)), None)
                if not caminho and nome == 'motor':          # a sua gravação, guardada no fim do arquivo
                    caminho = os.path.join(pasta, 'motor_gravado.ogg')
                    with open(caminho, 'wb') as f:
                        f.write(base64.b64decode(MOTOR_GRAVADO))
                if not caminho and nome == 'rua':            # pneu e vento do carro andando
                    caminho = os.path.join(pasta, 'rua.ogg')
                    with open(caminho, 'wb') as f:
                        f.write(base64.b64decode(SOM_RUA))
                if not caminho:
                    caminho = os.path.join(pasta, nome + '.wav')
                    if not os.path.exists(caminho):
                        dados = criar()
                        salvar_wav(caminho, dados if nome in self.REPETE else suavizar(dados))
                som = SoundLoader.load(caminho)
                if som:
                    som.loop = nome in self.REPETE
                    self.s[nome] = som
        except Exception as erro:            # sem som o jogo continua funcionando
            print('som desligado:', erro)

    def tocar(self, nome, volume=1.0):
        som = self.s.get(nome)
        if som:
            som.stop()
            som.volume = volume
            som.play()

    def manter(self, nome, ligado, volume=1.0):
        som = self.s.get(nome)
        if not som:
            return
        if ligado:
            if abs(som.volume - volume) > .004 or som.state != 'play':      # mexer à toa no volume estala
                som.volume = volume
            if som.state != 'play':
                som.play()
        elif som.state == 'play':
            som.stop()
            som.state = 'stop'       # o player do Android não marca sozinho que parou

    def motor(self, ligado, vel=0.0):
        # principal: o carro rodando (cresce com a velocidade); o ronco fica fraco no fundo
        alvo = .12 if ligado else 0.0                               # volume do ronco (0 a 1)
        rua = .8 * min(1.0, abs(vel) / 18) if ligado else 0.0       # volume do carro andando
        self.vol_motor += max(-.02, min(.02, alvo - self.vol_motor))
        self.vol_rua += max(-.04, min(.04, rua - self.vol_rua))
        self.manter('motor', self.vol_motor > .001, self.vol_motor)
        self.manter('rua', self.vol_rua > .001, self.vol_rua)

    def calar(self):
        self.vol_motor = self.vol_rua = 0.0
        for nome in self.REPETE:
            self.manter(nome, False)


# ---------------------------------------------------------------- modelos novos
def fazer_bicicleta():
    m = Malha()
    preto, ferro = (.03, .03, .03), (.05, .55, .75)
    m.disco_sombra(.8, 2.0)
    for z in (-.55, .58):
        m.cil(-.03, .34, z, .34, .06, preto, eixo='x', lados=16)
        m.cil(-.035, .34, z, .27, .07, (.7, .72, .75), REFLEXIVO, eixo='x', lados=12)
    m.caixa(0, .52, -.05, .06, .06, .9, ferro, PINTURA)
    m.caixa(0, .34, -.25, .05, .5, .06, ferro, PINTURA)
    m.caixa(0, .34, .42, .05, .72, .06, ferro, PINTURA)
    m.caixa(0, .84, -.3, .14, .06, .32, preto)
    m.caixa(0, 1.06, .42, .5, .04, .04, preto)
    return m


def fazer_heli():
    m = Malha()
    azul, vidro, preto = (.06, .2, .55), (.06, .12, .2), (.04, .04, .05)
    m.disco_sombra(3.4, 6.0, .03)
    m.esf(0, 1.5, .2, 1.15, 1.05, 2.0, azul, PINTURA, nu=14, nv=8)
    m.esf(0, 1.68, 1.15, .98, .8, 1.14, vidro, REFLEXIVO, nu=12, nv=6, lon=(-1.5, 1.5), lat=(-.45, 1.1))
    m.caixa(0, 1.55, -3.0, .34, .36, 3.0, azul, PINTURA)
    m.caixa(0, 1.6, -4.4, .1, 1.25, .55, (.9, .9, .9), PINTURA)
    m.cil(.12, 2.0, -4.45, .55, .05, preto, eixo='x', lados=10)
    m.cil(0, 2.45, 0, .16, .45, preto, lados=8)
    for x in (-.95, .95):
        m.caixa(x, .06, .1, .12, .1, 3.2, preto)
        for z in (-.8, 1.0):
            m.caixa(x * .9, .12, z, .09, .55, .09, preto)
    return m


def fazer_helice():
    m = Malha()
    for lx, lz in ((8.4, .28), (.28, 8.4)):
        m.caixa(0, 2.9, 0, lx, .05, lz, (.08, .08, .09))
    m.cil(0, 2.86, 0, .28, .18, (.6, .62, .66), REFLEXIVO, lados=8)
    return m


def fazer_barco():
    m = Malha()
    branco, vermelho, madeira = (.92, .92, .9), (.8, .08, .05), (.55, .34, .18)
    contorno = [(-1.25, -2.6), (1.25, -2.6), (1.3, .6), (0, 3.0), (-1.3, .6)]
    for k, (ax, az) in enumerate(contorno):
        bx, bz = contorno[(k + 1) % len(contorno)]
        meio = ((ax + bx) / 2, 0, (az + bz) / 2)
        m.face([(ax * .7, -.15, az * .9), (bx * .7, -.15, bz * .9), (bx, .65, bz), (ax, .65, az)],
               [(.5, .5)] * 4, vermelho, PINTURA, fora=meio)
        m.face([(ax, .65, az), (bx, .65, bz), (bx, .85, bz), (ax, .85, az)], [(.5, .5)] * 4, branco, PINTURA,
               fora=meio)
    m.face([(x, .62, z) for x, z in contorno], [(.5 + x * .2, .5 + z * .15) for x, z in contorno], madeira,
           tile=MADEIRA, fora=(0, 1, 0))
    m.caixa(0, .62, .7, 1.7, .5, .1, (.06, .12, .2), REFLEXIVO)
    m.caixa(0, .2, -2.8, .5, .9, .4, (.08, .08, .08))
    return m


def fazer_fumaca(material, quantos=22):
    rnd = random.Random(material)
    m = Malha()
    for _ in range(quantos):
        m.caixa(0, 0, 0, .17, .17, .17, (rnd.random(), rnd.random(), 0), material)
    return m


def fazer_unidade(cor, mat=LUZ):
    """Barra de 1 m que começa na origem: esticada vira o traço do tiro."""
    m = Malha()
    m.caixa(0, -.02, .5, .04, .04, 1.0, cor, mat)
    return m


def fazer_bola():
    m = Malha()
    m.esf(0, 0, 0, 1, 1, 1, (1.0, .55, .08), LUZ, nu=10, nv=7)
    return m


def fazer_marca():
    m = Malha()
    m.cil(0, 0, 0, 1.0, 2.6, DA_INSTANCIA, FEIXE, lados=18, tampa=False)
    return m


def fazer_chuva(quantas=900):
    """Uma única malha; a queda é toda calculada na placa."""
    rnd = random.Random(7)
    v, ind = [], []
    for k in range(quantas):
        sem = (rnd.random(), rnd.random(), rnd.random())
        for x, y in ((-1, 0), (1, 0), (1, 1), (-1, 1)):
            v += (x, y, 0, 0, 1, 0, 0, 0, sem[0], sem[1], sem[2], CHUVA_M, BRANCO, 0)
        b = k * 4
        ind += (b, b + 1, b + 2, b, b + 2, b + 3)
    return Mesh(vertices=v, indices=ind, fmt=FMT, mode='triangles')


def fazer_ressaca():
    """Faixa em volta do mapa (de 2 m dentro do mar até 12 m na areia). O shader desenha nela a onda
    subindo e descendo. Devolve uma malha por lado; textura = (posição na praia, distância da beira)."""
    fora = LIM + RUA
    linhas = (-2.0, -1.0, 0.0, 1.5, 3.0, 4.5, 6.0, 8.0, 10.0, 11.9)
    colunas = 213                                            # uma a cada ~4 m
    largura = colunas + 1
    malhas = []
    for lado in range(4):
        v, ind = [], []
        for d in linhas:
            for k in range(largura):
                s = (k / colunas * 2 - 1) * (fora - d)       # os cantos se encontram na diagonal
                gx, gz = ((-fora + d, s), (fora - d, s), (s, -fora + d), (s, fora - d))[lado]
                X, Z = mundo(gx, gz)
                v += (X, terreno(gx, gz) + .06, Z, 0, 1, 0, s, d, 0, 0, 0, RESSACA_M, BRANCO, 0)
        for r in range(len(linhas) - 1):
            for k in range(colunas):
                a = r * largura + k
                ind += (a, a + 1, a + largura + 1, a, a + largura + 1, a + largura)
        malhas.append(Mesh(vertices=v, indices=ind, fmt=FMT, mode='triangles'))
    return malhas


def onda_mar(x, z, t):
    """Mesma conta do shader: altura da onda, para nadador e barco acompanharem."""
    w = (t % 100) * .0628318
    return (.2 * math.sin(x * .21 + z * .13 + w * 25) + .12 * math.sin(-x * .17 + z * .36 + w * 37)
            + .05 * math.sin(x * .7 + z * .4 + w * 53) + .14 * math.sin(max(abs(x), abs(z)) * .35 + w * 40))

def em_poca(x, z):
    return math.sin(x * .23 + 1.7 * math.sin(z * .11)) * math.sin(z * .19 + 1.3 * math.sin(x * .13)) > .8


def fazer_respingo(gotas=110):
    rnd = random.Random(11)
    m = Malha()
    for k in range(gotas):
        sem = (rnd.random(), rnd.random(), rnd.random())
        for x, y in ((-1, 0), (1, 0), (1, 1), (-1, 1)):
            m.v += (x, y, 0, 0, 1, 0, x * .5 + .5, y, sem[0], sem[1], sem[2], RESPINGO_M, BRANCO, 0)
        m.i += (k * 4, k * 4 + 1, k * 4 + 2, k * 4, k * 4 + 2, k * 4 + 3)
    return m


class Rastros:
    """Marcas de pneu em blocos: só o bloco atual é reenviado à placa."""
    BLOCOS, QUADS = 10, 48

    def __init__(self, camada):
        ind = []
        for k in range(self.QUADS):
            ind += (k * 4, k * 4 + 1, k * 4 + 2, k * 4, k * 4 + 2, k * 4 + 3)
        self.dados, self.malhas = [], []
        for _ in range(self.BLOCOS):
            self.dados.append([0.0] * (self.QUADS * 56))
            self.malhas.append(Mesh(vertices=self.dados[-1], indices=ind, fmt=FMT, mode='triangles'))
            camada.add(self.malhas[-1])
        self.n, self.sujos = 0, set()

    def marcar(self, a, b, larg, forca, terra=0.0):
        bloco, k = divmod(self.n % (self.BLOCOS * self.QUADS), self.QUADS)
        d = self.dados[bloco]
        if k == 0:
            d[:] = [0.0] * len(d)
        dx, dz = b[0] - a[0], b[2] - a[2]
        c = math.hypot(dx, dz) or 1
        lx, lz = -dz / c * larg, dx / c * larg
        v = []
        for x, y, z in ((a[0] - lx, a[1], a[2] - lz), (a[0] + lx, a[1], a[2] + lz),
                        (b[0] + lx, b[1], b[2] + lz), (b[0] - lx, b[1], b[2] - lz)):
            v += (x, y, z, 0, 1, 0, 0, 0, forca, terra, 0, RASTRO_M, BRANCO, 0)
        d[k * 56:(k + 1) * 56] = v
        self.sujos.add(bloco)
        self.n += 1

    def enviar(self):
        for b in self.sujos:
            self.malhas[b].vertices = self.dados[b]
        self.sujos.clear()


ROUPAS = [('Clássica', (.08, .08, .09), (.05, .1, .28), 'bone'), ('Social', (.85, .85, .88), (.06, .06, .08), 'curto'),
          ('Esportiva', (.85, .08, .06), (.1, .1, .12), 'careca'), ('Verão', (.95, .65, .05), (.4, .34, .22), 'bone'),
          ('Noite', (.35, .05, .45), (.03, .03, .03), 'curto')]
ARMAS = {'soco': ('SOCO', .45, 1.9, 0), 'pistola': ('PISTOLA', .38, 40.0, 34), 'smg': ('METRAL.', .11, 34.0, 18),
         'escopeta': ('ESCOPETA', .9, 17.0, 60), 'fuzil': ('FUZIL', .16, 55.0, 30),
         'foguete': ('FOGUETE', 1.5, 45.0, 0), 'granada': ('GRANADA', 1.0, 22.0, 0)}
LOJAS = {                      # tipo: (quadra x, z dentro da quadra, só de veículo)
    'armas': (30, 67.8, False), 'roupas': (-90, 7.8, False), 'lanches': (90, -52.2, False),
    'hospital': (90, 7.8, False), 'delegacia': (-90, -52.2, False), 'casa': (-30, 67.8, False),
    'oficina': (-30, 3.0, True), 'pizzaria': (30, -7.8, False),
    'academia': (150, -52.2, False), 'barbeiro': (-150, 7.8, False)}
COR_LOJA = {'armas': (.2, .9, .3), 'roupas': (.9, .3, .9), 'lanches': (1, .55, .1), 'pizzaria': (1, .55, .1),
            'hospital': (1, .15, .15), 'delegacia': (.2, .4, 1), 'casa': (.2, 1, .9), 'oficina': (1, .5, 0),
            'academia': (.9, .9, 1), 'barbeiro': (.1, .8, .9)}
TITULO_LOJA = {'armas': 'LOJA DE ARMAS', 'roupas': 'LOJA DE ROUPAS', 'lanches': 'LANCHONETE',
               'pizzaria': 'PIZZARIA', 'hospital': 'HOSPITAL', 'delegacia': 'DELEGACIA', 'casa': 'SUA CASA',
               'oficina': 'OFICINA', 'academia': 'ACADEMIA', 'barbeiro': 'BARBEARIA'}


def em_agua(gx, gz):
    return max(abs(gx), abs(gz)) > LIM + RUA + .5


FUNDO_NADO = -1.95          # pés nesta altura = água nos ombros


def fundo_mar(gx, gz):
    """O chão do mar desce aos poucos a partir da beirada."""
    d = max(abs(gx), abs(gz)) - (LIM + RUA + .5)
    return -min(3.2, d * .1) if d > 0 else 0.0


def nado(gx, gz):
    return fundo_mar(gx, gz) <= FUNDO_NADO


def eh_carro(v):
    return v is not None and v.tipo not in ('moto', 'bike', 'heli', 'barco', 'aviao')


# (meio comprimento, meia largura) de cada veículo, para a colisão
MEDIDAS = {'moto': (1.05, .4), 'bike': (.95, .35), 'caminhao': (3.3, 1.15), 'ambulancia': (2.75, 1.1),
           'bombeiro': (3.75, 1.1), 'barco': (2.6, 1.1), 'aviao': (3.5, 1.3)}


def medidas(v):
    return MEDIDAS.get(v.tipo, (2.3, 1.02))


def separacao(v, o):
    """Quanto v precisa andar (dx, dz) para sair de dentro de o; None se não se tocam.
    Cada veículo é uma cápsula: uma linha no comprimento, engrossada pela largura."""
    (a1, r1), (a2, r2) = medidas(v), medidas(o)
    minimo = r1 + r2
    if math.hypot(v.x - o.x, v.z - o.z) > a1 + a2:
        return None

    def linha(c, a, r):
        dx, dz = math.sin(c.yaw) * (a - r), math.cos(c.yaw) * (a - r)
        return (c.x - dx, c.z - dz), (c.x + dx, c.z + dz)

    def perto(p, q0, q1):                 # ponto do segmento q0-q1 mais perto de p
        ux, uz = q1[0] - q0[0], q1[1] - q0[1]
        t = max(0.0, min(1.0, ((p[0] - q0[0]) * ux + (p[1] - q0[1]) * uz) / (ux * ux + uz * uz or 1)))
        return q0[0] + ux * t, q0[1] + uz * t

    def lado(p, q, c):
        return (q[0] - p[0]) * (c[1] - p[1]) - (q[1] - p[1]) * (c[0] - p[0])

    p0, p1 = linha(v, a1, r1)
    q0, q1 = linha(o, a2, r2)
    if lado(p0, p1, q0) * lado(p0, p1, q1) < 0 and lado(q0, q1, p0) * lado(q0, q1, p1) < 0:   # linhas cruzadas
        dx, dz, d, falta = v.x - o.x, v.z - o.z, math.hypot(v.x - o.x, v.z - o.z), minimo
    else:
        pares = [(p, perto(p, q0, q1)) for p in (p0, p1)] + [(perto(q, p0, p1), q) for q in (q0, q1)]
        a, b = min(pares, key=lambda par: math.dist(*par))
        dx, dz, d = a[0] - b[0], a[1] - b[1], math.dist(a, b)
        if d >= minimo:
            return None
        falta = minimo - d
    if d < 1e-6:
        dx, dz, d = math.cos(o.yaw), -math.sin(o.yaw), 1.0
    return dx / d * falta, dz / d * falta


LIMITE_RADAR = 70          # km/h
# (cruzamento a, b, direção): o radar fica no meio desse quarteirão
RADARES = ((1, 0, (1, 0)), (-2, 0, (1, 0)), (0, 1, (0, 1)), (-3, -1, (0, 1)), (2, 2, (1, 0)), (3, -2, (0, 1)))


class Policial:
    def __init__(self, jogo, x, z):
        self.x, self.z, self.hp, self.fase, self.espera, self.caido = x, z, 60, 0.0, 1.5, 0.0
        self.ente = Ente(jogo.camada, [jogo.modelos['policial']])


class Extras:
    """Clima, som, lojas, combate, polícia, danos e jogo salvo."""

    def iniciar_extras(self):
        self.vida, self.colete, self.folego, self.cansado = 100.0, 0.0, 100.0, False
        self.dinheiro = 300
        self.arma, self.recarga, self.mira_ate = 'soco', 0.0, 0.0
        self.mirando, self.no_ar, self.vel_pe, self.reforco = False, False, 0.0, 0.0
        self.municao = {k: 0 for k in ARMAS if k != 'soco'}
        self.procurado, self.sem_ver, self.crime_ate, self.preso_em, self.ferido_ate = 0, 0.0, 0.0, 0.0, 0.0
        self.policiais, self.painel, self.radio, self.roupa = [], None, 0, 0
        self.hora, self.chuva, self.quer_chuva, self.muda_tempo = 9.0, 0.0, 0.0, 150.0
        self.t_clima = 0.0
        self.roupa_modelos = {}
        self.modelos['policial'] = boneco(PELES[0], (.03, .05, .14), (.02, .03, .1), 'bone', 2, camisa=(.05, .1, .3))
        # efeitos
        self.tracos = [[Ente(self.camada, [fazer_unidade((1, .85, .4))]), 0.0] for _ in range(6)]
        self.explosoes = [[Ente(self.camada, [fazer_bola()]), 0.0] for _ in range(3)]
        fumaca, fogo = fazer_fumaca(FUMACA), fazer_fumaca(FOGO)
        self.fumacas = [(Ente(self.camada, [fumaca]), Ente(self.camada, [fogo])) for _ in range(4)]
        # lojas
        marca = fazer_marca()
        self.lojas = []
        for tipo, (gx, gz, veic) in LOJAS.items():
            pos = mundo(gx, gz)
            ente = Ente(self.camada_feixe, [marca], COR_LOJA[tipo])
            self.lojas.append((tipo, pos, veic, ente))
        # veículos especiais, cada um com o seu lugar
        self.helice = Ente(self.camada, [fazer_helice()])
        self.especiais = []
        for tipo, cor, gx, gz in (('heli', (.06, .2, .55), -20, 80), ('bike', (.05, .55, .75), -42, 78),
                                  ('barco', (.8, .08, .05), 24, -(LIM + RUA + 5))):
            v = self.parar(tipo, cor, gx, gz, 1, 0)
            v.casa = (v.x, v.z, v.yaw)
            self.especiais.append(v)
        self.meu_carro.casa = (self.meu_carro.x, self.meu_carro.z, self.meu_carro.yaw)
        app = App.get_running_app()
        self.pasta = app.user_data_dir if app else '.'
        self.sons = Sons(os.path.join(self.pasta, 'sons'))
        self.carregar()

    # ------------------------------------------------------------ jogo salvo
    def salvar(self):
        dados = dict(dinheiro=self.dinheiro, missao=self.n_missao, municao=self.municao, roupa=self.roupa,
                     hora=self.hora, colete=self.colete, mais=self.dados_conteudo())
        try:
            with open(os.path.join(self.pasta, 'cidade_save.json'), 'w') as f:
                json.dump(dados, f)
        except OSError:
            self.avisar('Não consegui salvar', 2)

    def carregar(self):
        try:
            with open(os.path.join(self.pasta, 'cidade_save.json')) as f:
                d = json.load(f)
            self.dinheiro, self.n_missao = int(d['dinheiro']), int(d['missao'])
            self.municao = {k: int(d['municao'].get(k, 0)) for k in self.municao}
            self.hora, self.colete = float(d['hora']), float(d['colete'])
            self.carregar_conteudo(d.get('mais', {}))
            self.vestir(int(d['roupa']) % len(ROUPAS))
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            pass

    # ------------------------------------------------------------ clima
    def passo_clima(self, dt):
        antes = self.hora
        self.hora = (self.hora + dt / 30) % 24           # um dia dura 12 minutos
        if self.hora < antes:
            self.novo_dia()
        self.muda_tempo -= dt
        if self.muda_tempo <= 0:
            self.quer_chuva = 1.0 if random.random() < .25 else 0.0
            self.muda_tempo = random.uniform(70, 110) if self.quer_chuva else random.uniform(150, 300)
        self.chuva += max(-dt / 8, min(dt / 8, self.quer_chuva - self.chuva))
        self.t_clima -= dt
        if self.t_clima > 0:
            return
        self.t_clima = .2
        h = self.hora
        noite = 1.0 if h < 5 or h >= 19.3 else (6.5 - h) / 1.5 if h < 6.5 else (h - 17.8) / 1.5 if h > 17.8 else 0.0
        noite = max(0.0, min(1.0, noite))
        dourado = max(0.0, 1 - min(abs(h - 6.8), abs(h - 17.4)) / 1.6)
        if 5.6 < h < 18.6:
            a = (h - 6) / 12 * math.pi
            L = (-math.cos(a) * .8, max(.36, math.sin(a) * .85), -.35)
        else:
            L = (.5, .75, -.35)
        m = math.sqrt(sum(c * c for c in L))
        self.sol = tuple(c / m for c in L)

        def mistura(a, b, t):
            return [float(x + (y - x) * t) for x, y in zip(a, b)]

        sol = mistura(mistura((2.75, 2.2, 1.65), (3.0, 1.65, .75), dourado), (.34, .45, .78), noite)
        sol = [c * (1 - .65 * self.chuva) for c in sol]
        nev = mistura(mistura((.68, .68, .72), (.82, .55, .4), dourado), (.055, .065, .11), noite)
        nev = mistura(nev, [c * (1 - .8 * noite) for c in (.4, .42, .46)], self.chuva)
        cima = mistura((.42, .53, .78), (.1, .13, .24), noite)
        baixo = mistura((.3, .26, .23), (.075, .075, .095), noite)
        for rc in (self.rc, self.rc2):
            rc['solDir'] = list(self.sol)
            rc['solCor'], rc['nevCor'], rc['ambCima'], rc['ambBaixo'] = sol, nev, cima, baixo
            rc['noite'], rc['chuva'] = float(noite), float(self.chuva)
        self.rc['vs_chuva'] = float(self.chuva)
        if (self.chuva > .01) != self.chovendo:        # sem chuva, não desenha nada
            self.chovendo = not self.chovendo
            if self.chovendo:
                self.camada_chuva.add(self.malha_chuva)
            else:
                self.camada_chuva.clear()
        self.noite = noite
        p = self.pos_fx
        p['solCeu'] = list(self.sol)
        p['noite'], p['chuva'] = float(noite), float(self.chuva)
        p['horizonte'] = nev
        p['dourado'] = float(dourado * (1 - self.chuva))

    def passo_sons(self):
        v = self.veiculo
        motor = v is not None and v.tipo != 'bike'
        self.sons.motor(motor, v.v if motor else 0.0)
        perto = min((math.hypot(c.x - self.px, c.z - self.pz) for c in self.veiculos if c.modo == 'policia'),
                    default=999)
        self.sons.manter('sirene', perto < 90, max(.08, .6 - perto / 150))
        self.sons.manter('chuva', self.chuva > .3, self.chuva * .5)
        for k in (1, 2, 3):
            self.sons.manter('radio%d' % k, motor and self.radio == k, .45)

    # ------------------------------------------------------------ menus e lojas
    def abrir_menu(self, titulo, opcoes):
        self.fechar_menu()
        w, h = Window.size
        opcoes = opcoes + [('FECHAR', None)]
        colunas = 2 if len(opcoes) > 5 else 1
        linhas = math.ceil(len(opcoes) / colunas)
        caixa = BoxLayout(orientation='vertical', spacing=h * .008, padding=h * .02,
                          size=(w * (.56 if colunas == 1 else .78), min(h * .96, h * .105 * (linhas + 1))))
        caixa.pos = ((w - caixa.width) / 2, (h - caixa.height) / 2)
        with caixa.canvas.before:
            Color(0, 0, 0, .86)
            Rectangle(pos=caixa.pos, size=caixa.size)
        caixa.add_widget(Label(text='%s   (R$ %d)' % (titulo, self.dinheiro), bold=True, font_size=h * .045,
                               size_hint_y=None, height=h * .08))
        grade_botoes = GridLayout(cols=colunas, spacing=h * .008)
        for texto, fn in opcoes:
            botao = Button(text=texto, font_size=h * .034)
            botao.bind(on_release=lambda _, fn=fn: self.escolher(fn))
            grade_botoes.add_widget(botao)
        caixa.add_widget(grade_botoes)
        self.botoes_menu = list(grade_botoes.children)[::-1]
        self.painel = caixa
        self.toques.clear()
        self.add_widget(caixa)

    def fechar_menu(self):
        if self.painel:
            self.remove_widget(self.painel)
            self.painel = None

    def escolher(self, fn):
        self.fechar_menu()
        if fn:
            fn()

    def pagar(self, preco, fazer, aviso):
        if self.dinheiro < preco:
            self.avisar('Dinheiro insuficiente. Faça missões!', 2)
            return
        self.dinheiro -= preco
        fazer()
        self.sons.tocar('moeda')
        self.avisar(aviso, 2)
        self.salvar()

    def vestir(self, k):
        self.roupa = k
        self.montar_eu(None)

    def modelo_eu(self, arma):
        chave = (self.roupa, arma, self.cabelo, self.tom, self.visual_mp())
        if chave not in self.roupa_modelos and chave[4]:
            self.roupa_modelos[chave] = modelo_visual(chave[4], arma)
        if chave not in self.roupa_modelos:
            _, camisa, calca, _ = ROUPAS[self.roupa]
            estilo, cabelo = CABELOS[self.cabelo][1], TONS[self.tom][1]
            self.roupa_modelos[chave] = boneco(PELES[0], calca, cabelo, estilo, 2, camisa=camisa,
                                               sapato=(.8, .8, .8), mira=arma)
        return self.roupa_modelos[chave]

    def montar_eu(self, arma):
        chave = (self.roupa, arma, self.cabelo, self.tom, self.visual_mp())
        if getattr(self, 'pose', ()) == chave:
            return
        self.pose = chave
        visivel = self.eu.visivel
        self.eu.mostrar(False)
        self.eu.montar([self.modelo_eu(arma)])
        self.eu.mostrar(visivel)

    def loja_perto(self):
        v = self.veiculo
        for tipo, pos, veic, _ in self.lojas:
            if math.dist(pos, (self.px, self.pz)) < (4.5 if veic else 3.0):
                if (veic and v is not None and v.tipo != 'heli') or (not veic and v is None):
                    return tipo
        return None

    def usar_loja(self):
        tipo = self.loja_perto()
        if not tipo:
            return
        if self.procurado and tipo not in ('delegacia', 'oficina'):
            self.avisar('Fechado: a polícia está atrás de você!', 2)
            return

        def item(texto, preco, fazer, aviso):
            return ('%s - R$ %d' % (texto, preco), lambda: self.pagar(preco, fazer, aviso))

        def arma(nome, balas):
            def fazer():
                self.municao[nome] += balas
                self.arma = nome
            return fazer

        def cura(q):
            return lambda: setattr(self, 'vida', min(100.0, self.vida + q))

        if tipo == 'armas':
            op = [item('Pistola + 36 balas', 200, arma('pistola', 36), 'Pistola comprada'),
                  item('Metralhadora + 90 balas', 500, arma('smg', 90), 'Metralhadora comprada'),
                  item('Colete', 150, lambda: setattr(self, 'colete', 100.0), 'Colete vestido')]
        elif tipo in ('lanches', 'pizzaria'):
            def comer(vida, gordura):
                def fazer():
                    cura(vida)()
                    self.mudar_estat(gordura=gordura)
                return fazer

            op = [item('Lanche (+35 de vida)', 20, comer(35, 4), 'Que delícia'),
                  item('Refeição completa', 45, comer(100, 9), 'Barriga cheia')]
        elif tipo == 'roupas':
            op = [item(r[0], 80, lambda k=k: self.vestir(k), 'Visual novo') for k, r in enumerate(ROUPAS)]
        elif tipo == 'hospital':
            op = [item('Tratamento completo', 50, cura(100), 'Você está novo em folha')]
        elif tipo == 'delegacia':
            op = [item('Pagar para limpar a ficha', 200 * max(1, self.procurado),
                       lambda: self.limpar_ficha(), 'Ficha limpa')] if self.procurado else []
        elif tipo == 'oficina':
            v = self.veiculo

            def consertar():
                v.hp, v.fogo = 100.0, 0.0

            def pintar():
                consertar()
                v.cor = v.ente.cor = random.choice(TINTAS)
                v.ente.c.rgb = v.cor
                self.limpar_ficha()

            op = [item('Consertar', 100, consertar, 'Veículo novo de novo'),
                  item('Repintar (despista a polícia)', 250, pintar, 'Cor nova, ficha limpa')]
            self.menu_oficina(v, op)
        elif tipo in ('academia', 'barbeiro'):
            op = []
        else:
            def dormir():
                if self.hora >= 7:
                    self.novo_dia()
                self.hora, self.vida, self.t_clima = 7.0, 100.0, 0.0
                self.salvar()
                self.avisar('Bom dia! Jogo salvo.', 2.5)

            def guardar():
                self.salvar()
                self.avisar('Jogo salvo', 2)

            op = [('Salvar o jogo', guardar), ('Dormir até de manhã', dormir)]
        self.menu_loja_extra(tipo, op)
        self.abrir_menu(TITULO_LOJA[tipo], op)

    def limpar_ficha(self):
        self.procurado, self.preso_em, self.sem_ver = 0, 0.0, 0.0
        for p in self.policiais:
            p.ente.mostrar(False)
        self.policiais = []
        for v in self.veiculos:
            if v.modo == 'policia':
                self.para_transito(v)

    # ------------------------------------------------------------ vida
    def ferir(self, dano):
        if self.lento > 0:
            dano *= .4
        if self.colete > 0:
            usado = min(self.colete, dano * .8)
            self.colete -= usado
            dano -= usado
        self.vida -= dano
        if self.vida <= 0:
            self.voltar_em('hospital', 'VOCÊ DESMAIOU\nAcordou no hospital (- R$ 100)', 100)

    def voltar_em(self, loja, texto, custo):
        v = self.veiculo
        if v:
            v.v, v.y = 0.0, max(0.0, v.y) if v.tipo == 'barco' else 0.0
            self.descer(forcado=True)
        self.limpar_ficha()
        self.fechar_menu()
        self.salto, self.servico = None, None
        self.limpar_bandidos()
        pos = [p for t, p, _, _ in self.lojas if t == loja][0]
        self.px, self.pz = pos
        self.py, self.vy, self.vida, self.folego = .14, 0.0, 100.0, 100.0
        self.dinheiro = max(0, self.dinheiro - custo)
        self.sombra_em = None
        if self.etapas:
            self.fim_missao(6)
        self.avisar(texto, 4)

    # ------------------------------------------------------------ crimes e polícia
    def crime(self, minimo, soma=0):
        novo = max(minimo, self.procurado + (soma if self.tempo > self.crime_ate else 0))
        if soma:
            self.crime_ate = self.tempo + 2.5
        novo = min(5, novo)
        if novo > self.procurado:
            self.avisar('PROCURADO!', 1.2)
            self.procurado = novo
        self.sem_ver = 0.0

    def para_transito(self, v):
        gx, gz = grade(v.x, v.z)
        self.pegar_rua(v, gx, gz, gx + math.sin(v.yaw) * 30, gz + math.cos(v.yaw) * 30)
        v.modo, v.temp = 'ia', True

    def pegar_rua(self, v, gx, gz, alvo_x, alvo_z):
        """Coloca o veículo na rua mais próxima, andando na direção do alvo."""
        dist_h, dist_v = abs(gz - round(gz / B) * B), abs(gx - round(gx / B) * B)
        horizontal = dist_h <= dist_v
        if horizontal:
            d = (1, 0) if alvo_x >= gx else (-1, 0)
            linha = max(-N, min(N, round(gz / B)))
            k = gx / B
        else:
            d = (0, 1) if alvo_z >= gz else (0, -1)
            linha = max(-N, min(N, round(gx / B)))
            k = gz / B
        a0 = math.floor(k) if sum(d) > 0 else math.ceil(k)
        a0 = max(-N, min(N, a0))
        frac = max(0.0, min(.95, abs(k - a0)))
        a, b = (a0, linha) if horizontal else (linha, a0)
        if not tem_rua(a, b, *d):
            d = (-d[0], -d[1])
            if not tem_rua(a, b, *d):
                d = next(o for o in ((1, 0), (-1, 0), (0, 1), (0, -1)) if tem_rua(a, b, *o))
            frac = 0.0
        vel = v.v
        v.rota(a, b, d, min(.95, max(0.0, (frac * B - 8) / (B - 16))))
        v.v = vel

    def ve(self, x0, z0, x1, z1):
        """Há linha de visão (sem prédio no meio)?"""
        n = max(2, int(math.hypot(x1 - x0, z1 - z0) / 3))
        for k in range(1, n):
            gx, gz = grade(x0 + (x1 - x0) * k / n, z0 + (z1 - z0) * k / n)
            if self.cidade.altura_em(gx, gz) > 2:
                return False
        return True

    def criar_viatura(self):
        v = Veiculo(self, 'policia', (.9, .9, .93))
        v.ente.cor = (1, 1, 1)
        self.veiculos.append(v)
        self.renascer(v, 60, 130)
        v.modo, v.temp, v.livre = 'policia', True, False
        v.v = 8.0

    def remover_veiculo(self, v):
        v.ente.mostrar(False)
        if v.piloto:
            v.piloto.mostrar(False)
        self.veiculos.remove(v)

    def passo_policia(self, dt):
        viaturas = [v for v in self.veiculos if v.modo == 'policia']
        estrelas = max(0, min(5, int(self.procurado)))
        max_carros = (0, 1, 1, 2, 2, 3)[estrelas]
        max_pe = (0, 1, 2, 2, 3, 4)[estrelas]
        self.reforco -= dt
        if len(viaturas) < max_carros and self.reforco <= 0:
            self.criar_viatura()
            self.reforco = 8.0              # reforço demora: não nasce um atrás do outro
        jog = self.veiculo
        gx, gz = grade(self.px, self.pz)
        alguem_ve = False
        for v in viaturas:
            d = math.hypot(v.x - self.px, v.z - self.pz)
            alguem_ve = alguem_ve or d < 55
            if d > 220:
                self.remover_veiculo(v)
                continue
            vmax = 12 + self.procurado * 2.2
            direto = d < 30 and self.ve(v.x, v.z, self.px, self.pz)
            if direto:
                alvo_yaw = math.atan2(self.px - v.x, self.pz - v.z)
                v.yaw += max(-2.4 * dt, min(2.4 * dt, dif_ang(alvo_yaw, v.yaw)))
                alvo = vmax if jog and d > 2.8 else max(0.0, min(vmax, (d - 7) * 1.5))
                v.v += max(-30 * dt, min(9 * dt, alvo - v.v))
                nx, nz = v.x + math.sin(v.yaw) * v.v * dt, v.z + math.cos(v.yaw) * v.v * dt
                cx, cz = grade(nx + math.sin(v.yaw) * 1.6, nz + math.cos(v.yaw) * 1.6)
                if self.cidade.bate(cx, cz, .9) or em_agua(cx, cz):
                    v.v, v.yaw = -3.0, v.yaw + 1.2 * dt
                    nx, nz = v.x - math.sin(v.yaw) * 3 * dt, v.z - math.cos(v.yaw) * 3 * dt
                v.x, v.z, v.livre = nx, nz, True
                v.s = 0.0
            else:
                vx, vz = grade(v.x, v.z)
                if v.livre:
                    self.pegar_rua(v, vx, vz, gx, gz)
                    v.modo, v.livre = 'policia', False
                v.v += max(-30 * dt, min(8 * dt, vmax * (.65 if v.curva else 1.0) - v.v))
                self.andar_na_rota(v, dt, lambda: v.proximo() if v.curva else self.curva_para(v, gx, gz))
            if direto:                      # a viatura também não atravessa os outros carros
                for o in self.veiculos:
                    if o is v or o is jog or o.tipo == 'heli' or abs(o.y - v.y) > 3:
                        continue
                    fora = separacao(v, o)
                    if fora:
                        v.x, v.z, v.v = v.x + fora[0], v.z + fora[1], v.v * .8
            # batida e policiais a pé
            empurra = separacao(v, jog) if jog and jog.tipo != 'heli' else None
            if empurra and direto:
                v.x, v.z = v.x + empurra[0], v.z + empurra[1]
            if jog and jog.tipo != 'heli' and (empurra or d < 3.0) and v.v > 3:
                self.amassar(jog, v.x, v.z, v.v)
                self.amassar(v, jog.x, jog.z, v.v)
                self.dano_veiculo(jog, v.v * .5)
                jog.v *= .8
                v.v = -2.0
            if (d < 14 and abs(v.v) < 3 and (not jog or abs(jog.v) < 2) and len(self.policiais) < max_pe
                    and not (jog and jog.tipo == 'heli')):
                self.policiais.append(Policial(self, v.x + math.cos(v.yaw) * 2, v.z - math.sin(v.yaw) * 2))
        self.passo_policiais(dt)
        if self.procurado:
            alguem_ve = alguem_ve or any(math.hypot(p.x - self.px, p.z - self.pz) < 45 and not p.caido
                                         for p in self.policiais)
            self.sem_ver = 0.0 if alguem_ve else self.sem_ver + dt
            if self.sem_ver > 14:
                self.procurado -= 1
                self.sem_ver = 0.0
                if not self.procurado:
                    self.limpar_ficha()
                    self.avisar('Você despistou a polícia', 2.5)

    def curva_para(self, v, gx, gz):
        """No cruzamento, a viatura escolhe a rua que leva mais perto do alvo."""
        a, b = v.no
        d = v.d
        opcoes = [o for o in (d, (d[1], -d[0]), (-d[1], d[0])) if tem_rua(a, b, *o)]
        if opcoes:
            escolha = min(opcoes, key=lambda o: math.hypot((a + o[0]) * B - gx, (b + o[1]) * B - gz))
            v.proximo(escolha)
        else:
            v.proximo()

    def passo_policiais(self, dt):
        jog = self.veiculo
        prendendo = False
        for p in list(self.policiais):
            dx, dz = self.px - p.x, self.pz - p.z
            d = math.hypot(dx, dz)
            if d > 70 or not self.procurado or (p.caido and self.tempo > p.caido):
                p.ente.mostrar(False)
                self.policiais.remove(p)
                continue
            yaw = math.atan2(dx, dz)
            p.ente.mostrar(True)
            if p.caido:
                p.ente.por(p.x, .3, p.z, yaw, 1.5)
                continue
            anda = 0.0
            if d > 1.1:
                anda = 4.4 if d > 7 else 2.2
                for mx, mz in ((dx, dz), (dx, 0), (0, dz)):
                    m = math.hypot(mx, mz) or 1
                    nx, nz = p.x + mx / m * anda * dt, p.z + mz / m * anda * dt
                    if not self.cidade.bate(*grade(nx, nz), .35):
                        p.x, p.z = nx, nz
                        break
            p.fase += anda * dt * 2.2
            p.ente.por(p.x, .14, p.z, yaw, 0, math.sin(p.fase) * .7)
            p.espera -= dt
            if self.procurado >= 2 and p.espera <= 0 and d < 24 and self.ve(p.x, p.z, self.px, self.pz):
                p.espera = random.uniform(1.0, 2.0)
                self.traco((p.x, 1.35, p.z), (self.px, 1.2, self.pz))
                self.sons.tocar('tiro', max(.15, 1 - d / 30))
                if random.random() < .4:
                    if jog:
                        self.dano_veiculo(jog, 4)
                        self.ferir(2)
                    else:
                        self.ferir(7)
                    if not self.procurado:          # você caiu: acabou a perseguição
                        return
            if d < (3.2 if jog else 1.5) and (not jog or abs(jog.v) < 1.5) and not self.salto:
                prendendo = True
        self.preso_em = self.preso_em + dt if prendendo else max(0.0, self.preso_em - dt)
        if self.preso_em > 1.6:
            multa = 100 * self.procurado
            self.municao = dict.fromkeys(self.municao, 0)
            self.arma = 'soco'
            self.voltar_em('delegacia', 'VOCÊ FOI PRESO\nMulta de R$ %d e armas apreendidas' % multa, multa)

    # ------------------------------------------------------------ combate
    def trocar_arma(self):
        ordem = ['soco'] + [a for a in self.municao if self.municao[a] > 0]
        self.arma = ordem[(ordem.index(self.arma) + 1) % len(ordem)] if self.arma in ordem else 'soco'
        if len(ordem) == 1:
            self.avisar('Compre armas na loja (ponto verde no mapa)', 2)

    def traco(self, a, b):
        t = min(self.tracos, key=lambda t: t[1])
        dx, dy, dz = b[0] - a[0], b[1] - a[1], b[2] - a[2]
        comp = math.sqrt(dx * dx + dy * dy + dz * dz)
        t[0].mostrar(True)
        t[0].por(a[0], a[1], a[2], math.atan2(dx, dz))
        t[0].e.xyz = (1, 1, comp)
        t[1] = self.tempo + .06

    def atacar(self):
        if self.veiculo:
            self.atirar_veiculo()
            return
        if self.salto or self.recarga > self.tempo or em_agua(*grade(self.px, self.pz)):
            return
        nome, intervalo, alcance, dano = ARMAS[self.arma]
        if self.arma != 'soco' and self.municao[self.arma] <= 0:
            self.arma = 'soco'
            self.avisar('Sem munição', 1.5)
            return
        self.recarga = self.tempo + intervalo
        self.mira_ate = self.tempo + .45
        soco = self.arma == 'soco'
        base = self.pyaw if soco else self.cam_yaw
        abertura = 1.3 if soco else .16 if self.mirando else .42
        melhor, nota, no_leque = None, 1e9, []
        alvos = [('pessoa', p, p.x, p.z) for p in self.pedestres if p.estado != 'caido']
        alvos += [('policial', p, p.x, p.z) for p in self.policiais if not p.caido]
        alvos += [('veiculo', v, v.x, v.z) for v in self.veiculos if not v.morto]
        alvos += [('bandido', b, b.x, b.z) for b in self.bandidos if not b.caido]
        for tipo, obj, x, z in alvos:
            d = math.hypot(x - self.px, z - self.pz)
            if d > alcance + (1.2 if tipo == 'veiculo' else 0) or d < .1:
                continue
            ang = abs(dif_ang(math.atan2(x - self.px, z - self.pz), base))
            if ang > abertura:
                continue
            n = d * (.3 + ang) * (2.0 if tipo == 'veiculo' else .6 if tipo in ('policial', 'bandido') else 1.0)
            if not self.ve(self.px, self.pz, x, z):
                continue
            no_leque.append((n, tipo, obj))
            if n < nota:
                melhor, nota = (tipo, obj, x, z), n
        if melhor:
            _, obj, x, z = melhor
            self.pyaw = math.atan2(x - self.px, z - self.pz)
        else:
            self.pyaw = base
            x, z = self.px + math.sin(base) * alcance, self.pz + math.cos(base) * alcance
        if soco:
            self.sons.tocar('soco', 1.0 if melhor else .4)
        else:
            self.municao[self.arma] -= 1
            self.sons.tocar('tiro')
            for p in self.pedestres:
                if p.estado != 'caido' and math.hypot(p.x - self.px, p.z - self.pz) < 30:
                    self.assustar(p)
            if self.arma in ('foguete', 'granada'):
                if not melhor:
                    x = self.px + math.sin(base) * 16
                    z = self.pz + math.cos(base) * 16
                self.disparar(self.arma, x, z)
                return
            fx, fz = math.sin(self.pyaw), math.cos(self.pyaw)
            boca = (self.px + fx * .75 + fz * .27, 1.42 + self.py - .14, self.pz + fz * .75 - fx * .27)
            self.traco(boca, (x, 1.1, z))
        if not melhor:
            return
        atingidos = [(melhor[0], melhor[1])]
        if self.arma == 'escopeta':
            atingidos = [(t, o) for _, t, o in sorted(no_leque, key=lambda c: c[0])[:3]]
        if soco:
            dano = 25 + int(self.estat['musculo'] * .35)
        for tipo, obj in atingidos:
            self.acertar(tipo, obj, dano, soco)

    def atirar_veiculo(self):
        v = self.veiculo
        arma = next((a for a in ('smg', 'pistola') if self.municao[a] > 0), None)
        if not arma or v.tipo in ('heli', 'aviao') or self.recarga > self.tempo:
            if not arma:
                self.avisar('Compre pistola ou metralhadora', 1.5)
            return
        self.recarga = self.tempo + ARMAS[arma][1]
        self.municao[arma] -= 1
        self.sons.tocar('tiro')
        alvos = [('bandido', b) for b in self.bandidos if not b.caido]
        alvos += [('policial', p) for p in self.policiais if not p.caido]
        alvos += [('veiculo', o) for o in self.veiculos if o is not v and not o.morto]
        perto = [(math.hypot(o.x - v.x, o.z - v.z), t, o) for t, o in alvos]
        perto = [c for c in perto if c[0] < 30 and self.ve(v.x, v.z, c[2].x, c[2].z)]
        if perto:
            _, tipo, o = min(perto, key=lambda c: c[0])
            self.traco((v.x, v.y + 1.3, v.z), (o.x, 1.1, o.z))
            self.acertar(tipo, o, ARMAS[arma][3], False)

    def passo_extras_rua(self, dt):
        v = self.veiculo
        for k, (tipo, (x, z), ente) in enumerate(self.premios):
            d = math.hypot(x - self.px, z - self.pz)
            livre = self.tempo >= self.volta[k]
            ente.mostrar(livre and d < 90)
            if not livre or d >= 90:
                continue
            ente.por(x, .1, z, self.tempo * 3)
            if d < (2.8 if v else 1.4) and (not v or v.y < 2) and not self.salto:
                self.volta[k] = self.tempo + 90
                if tipo == 'vida':
                    self.vida = 100.0
                elif tipo == 'colete':
                    self.colete = 100.0
                elif self.procurado:
                    self.procurado -= 1
                    if not self.procurado:
                        self.limpar_ficha()
                self.sons.tocar('moeda')
                self.avisar({'vida': 'Vida cheia', 'colete': 'Colete', 'suborno': 'Suborno: -1 estrela'}[tipo], 1.5)
        if v and v.tipo not in ('heli', 'aviao', 'barco') and v.y < .1 and abs(v.v) > 14:
            gx, gz = grade(v.x, v.z)
            q = (int(gx // B), int(gz // B))
            if q in RAMPAS and math.hypot(gx % B - B / 2, gz % B - B / 2) < 4:
                v.vy = abs(v.v) * .4
                if q not in self.saltos:
                    self.saltos.add(q)
                    self.dinheiro += 500
                    self.avisar('SALTO ÚNICO %d de %d\n+ R$ 500' % (len(self.saltos), len(RAMPAS)), 3)
        cacando = self.procurado >= 4
        self.heli_pol.mostrar(cacando)
        self.helice_pol.mostrar(cacando)
        if not cacando:
            self.heli_xz = [self.px + 90, self.pz]
            return
        h = self.heli_xz
        ax, az = self.px + math.sin(self.tempo * .5) * 14, self.pz + math.cos(self.tempo * .5) * 14
        h[0] += (ax - h[0]) * min(1, dt)
        h[1] += (az - h[1]) * min(1, dt)
        self.heli_pol.por(h[0], 16, h[1], math.atan2(self.px - h[0], self.pz - h[1]))
        self.helice_pol.por(h[0], 16, h[1], self.tempo * 17)
        if self.tempo > self.heli_tiro:
            self.heli_tiro = self.tempo + 1.6
            self.traco((h[0], 17, h[1]), (self.px, 1.2, self.pz))
            self.sons.tocar('tiro', .5)
            if random.random() < .3:
                if v:
                    self.dano_veiculo(v, 5)
                self.ferir(4)

    def acertar(self, tipo, obj, dano, soco):
        if tipo == 'pessoa':
            self.derrubar(obj)
            self.crime(1, 1)
        elif tipo == 'bandido':
            self.ferir_bandido(obj, dano)
        elif tipo == 'policial':
            obj.hp -= dano
            self.crime(2 if soco else 3)
            if obj.hp <= 0:
                obj.caido = self.tempo + 8
                self.crime(3, 1)
        else:
            self.dano_veiculo(obj, 3 if soco else dano * .45)

    def derrubar(self, p):
        p.estado, p.ate = 'caido', self.tempo + 7

    def assustar(self, p):
        x, z, tx, tz = p.ponto()
        X, Z = mundo(x, z)
        if (X - self.px) * tx + (Z - self.pz) * tz < 0:   # corre para longe
            p.dir = -p.dir
        p.estado, p.ate = 'fugindo', self.tempo + 8

    # ------------------------------------------------------------ danos nos veículos
    def dano_veiculo(self, v, dano):
        if v.morto or dano <= 0:
            return
        if v.suspeito:
            dano *= 3
        v.hp -= dano * (.45 if v.blindado else 1)
        if v.hp <= 0 and not v.fogo:
            v.fogo = 3.5
            if v is not self.veiculo and v.modo != 'jogador':
                v.v = 0.0
            if v is self.veiculo:
                self.avisar('FOGO! Saia do veículo!', 2.5)

    def explodir(self, v):
        v.morto, v.fogo, v.v = self.tempo + 25, 0.0, 0.0
        dentro = v is self.veiculo
        x, y, z = v.x, v.y + 1.0, v.z
        v.modo = 'jogador' if dentro else 'parado'
        v.ente.c.rgb = (.05, .045, .04)
        if dentro:
            self.descer(forcado=True)
            v.modo = 'parado' if v.tipo not in ('heli', 'aviao') or v.y <= 4 else v.modo
            self.ferir(65)
        self.estouro(x, y, z, 7.0, ignorar=v, poupar_jogador=dentro)
        if math.hypot(x - self.px, z - self.pz) < 30:
            self.crime(1)

    def passo_efeitos(self, dt):
        for v in list(self.veiculos):
            if v.fogo > 0:
                v.fogo -= dt
                if v.fogo <= 0:
                    self.explodir(v)
        ruins = sorted((v for v in self.veiculos if (v.hp < 40 or v.morto) and
                        math.hypot(v.x - self.px, v.z - self.pz) < 90),
                       key=lambda v: math.hypot(v.x - self.px, v.z - self.pz))
        for k, (fumaca, fogo) in enumerate(self.fumacas):
            v = ruins[k] if k < len(ruins) else None
            fumaca.mostrar(v is not None)
            fogo.mostrar(v is not None and v.fogo > 0)
            if v:
                x, z = v.x + math.sin(v.yaw) * 1.5, v.z + math.cos(v.yaw) * 1.5
                fumaca.por(x, v.y + 1.0, z, v.yaw)
                fogo.por(x, v.y + .8, z, v.yaw)
        for e in self.explosoes:
            if e[0].visivel:
                resta = e[1] - self.tempo
                e[0].mostrar(resta > 0)
                if resta > 0:
                    r = .8 + (1 - resta / .55) * 4.5
                    e[0].e.xyz = (r, r, r)
        for t in self.tracos:
            if t[0].visivel and self.tempo > t[1]:
                t[0].mostrar(False)
        heli = self.especiais[0]
        d = math.hypot(heli.x - self.px, heli.z - self.pz)
        self.helice.mostrar(d < 190)
        if d < 190:
            self.helice.por(heli.x, heli.y, heli.z, self.tempo * 17 if heli is self.veiculo else .7)


# ---------------------------------------------------------------- modelos: avião, emergência, itens
def fazer_aviao():
    m = Malha()
    branco, faixa, preto = (.9, .9, .88), (.85, .25, .03), (.03, .03, .035)
    m.disco_sombra(8.0, 5.5, .03)
    m.esf(0, 1.3, .2, .62, .66, 2.7, branco, PINTURA, nu=12, nv=8)
    m.esf(0, 1.72, .7, .45, .42, .85, (.05, .1, .18), REFLEXIVO, nu=10, nv=5)
    m.caixa(0, 1.18, .45, 8.4, .12, 1.25, faixa, PINTURA)
    m.caixa(0, 1.3, -2.25, 2.9, .08, .7, faixa, PINTURA)
    m.caixa(0, 1.4, -2.3, .1, 1.2, .65, faixa, PINTURA)
    for x in (-.8, .8):
        m.caixa(x, .3, .8, .08, .9, .1, preto)
        m.cil(x - .08, .28, .8, .28, .16, preto, eixo='x', lados=10)
    m.cil(-.07, .2, -2.2, .2, .14, preto, eixo='x', lados=8)
    m.caixa(0, .3, -2.2, .06, .85, .08, preto)
    return m


def fazer_helice_aviao():
    """Centrada na origem, para girar em torno do nariz do avião."""
    m = Malha()
    for lx, ly in ((2.1, .14), (.14, 2.1)):
        m.caixa(0, -ly / 2, 0, lx, ly, .05, (.06, .06, .07))
    m.esf(0, 0, .03, .16, .16, .22, (.6, .62, .66), REFLEXIVO, nu=8, nv=4)
    return m


def fazer_emergencia(tipo):
    m = Malha()
    preto, vidro = (.02, .02, .022), (.05, .08, .13)
    fogo = tipo == 'bombeiro'
    cor = (.82, .03, .02) if fogo else (.92, .92, .9)
    comp = 7.4 if fogo else 5.4
    a = comp / 2
    m.disco_sombra(3.0, comp + .6)
    m.caixa(0, .5, 0, 2.15, .45, comp, cor, PINTURA)
    m.caixa(0, .95, a - 1.05, 2.15, 1.25, 1.9, cor, PINTURA)                  # cabine
    m.caixa(0, 1.45, a - .08, 1.9, .6, .06, vidro, REFLEXIVO)
    for x in (-1.09, 1.09):
        m.caixa(x, 1.45, a - .9, .04, .6, 1.2, vidro, REFLEXIVO)
    m.caixa(0, .95, -1.0, 2.2, 1.05 if fogo else 1.5, comp - 2.1, cor, PINTURA)
    for x in (-1.0, 1.0):
        for z in (-a + 1.0, a - 1.1) + ((-a + 2.3,) if fogo else ()):
            m.cil(x - .17, .46, z, .46, .34, preto, eixo='x', lados=12)
            m.cil(x - .19, .46, z, .2, .38, (.6, .62, .66), REFLEXIVO, eixo='x', lados=8)
    if fogo:
        for x in (-.45, .45):
            m.caixa(x, 2.15, -1.0, .1, .1, comp - 2.4, (.7, .72, .75), REFLEXIVO)
        for k in range(9):
            m.caixa(0, 2.17, -3.0 + k * .5, .9, .05, .07, (.7, .72, .75), REFLEXIVO)
    else:
        for x in (-1.12, 1.12):
            m.caixa(x, 1.45, -1.0, .03, .7, .22, (.9, .02, .02), LUZ)
            m.caixa(x, 1.69, -1.0, .03, .22, .7, (.9, .02, .02), LUZ)
    m.caixa(-.4, 2.2, a - 1.0, .6, .18, .3, (1, .03, .03), SIRENE)
    m.caixa(.4, 2.2, a - 1.0, .6, .18, .3, (1, .03, .03) if fogo else (.05, .2, 1), SIRENE)
    for x in (-.75, .75):
        m.caixa(x, .62, a + .02, .36, .18, .06, (1, .94, .72), LUZ)
        m.caixa(x, .62, -a - .02, .36, .18, .06, (.9, .02, .02), LUZ)
    return m


def fazer_premio(cor):
    m = Malha()
    m.caixa(0, .7, 0, .55, .55, .55, cor, LUZ)
    return m


def fazer_item():
    m = Malha()
    for k in range(3):
        m.cil(0, .75 + k * .16, 0, .34 - k * .08, .16, (1.0, .72, .05), LUZ, lados=5, r2=.26 - k * .08)
    m.cil(0, .53, 0, .02, .22, (1.0, .72, .05), LUZ, lados=5, r2=.34)
    return m


def fazer_paraquedas():
    m = Malha()
    for k in range(8):
        a0, a1 = -1.2 + k * .3, -.9 + k * .3
        cor = (.9, .3, .02) if k % 2 else (.92, .92, .9)
        p0, p1 = (math.sin(a0) * 2.6, 2.2 + math.cos(a0) * 1.5), (math.sin(a1) * 2.6, 2.2 + math.cos(a1) * 1.5)
        m.face([(p0[0], p0[1], -.9), (p1[0], p1[1], -.9), (p1[0], p1[1], .9), (p0[0], p0[1], .9)],
               [(.5, .5)] * 4, cor, fora=(0, 1, 0))
    for x in (-2.3, 2.3):
        for z in (-.8, .8):
            m.face([(x, 2.75, z), (x + .03, 2.75, z), (.02, 1.45, 0), (0, 1.45, 0)], [(.5, .5)] * 4,
                   (.1, .1, .1), fora=(0, 0, 1))
    return m


# ---------------------------------------------------------------- gangues, negócios e listas
GANGUES = {'corvos': ('CORVOS', (.3, .05, .45), 2, 'careca'), 'mare': ('MARÉ BRAVA', (.05, .45, .45), 1, 'curto'),
           'trovao': ('TROVÃO', (.9, .65, .02), 4, 'longo')}
MINHA_COR = (.1, .75, .2)
TERRITORIOS = [('Vila Norte', 'corvos', -2, 2), ('Morro Leste', 'mare', 3, 0), ('Beira-Mar', 'trovao', -6, -2),
               ('Fábricas', 'corvos', 3, -6), ('Jardim Sul', 'mare', -2, -5), ('Alto Oeste', 'trovao', -7, 3)]
NEGOCIOS = {'lanches': 1500, 'pizzaria': 2000, 'armas': 4000, 'roupas': 2500, 'academia': 3000, 'barbeiro': 1200}
CABELOS = [('Curto', 'curto'), ('Comprido', 'longo'), ('Raspado', 'careca'), ('Boné', 'bone')]
TONS = [('castanho', (.07, .03, .015)), ('preto', (.015, .012, .012)), ('loiro', (.8, .6, .2)),
        ('ruivo', (.5, .12, .02)), ('azul', (.03, .25, .8))]
SERVICOS = {'taxi': 'TÁXI', 'ambulancia': 'PARAMÉDICO', 'bombeiro': 'BOMBEIRO', 'policia': 'VIGILANTE'}
TOTAL_ITENS = 30
AUTOMATICAS = ('smg', 'fuzil')


def itens_escondidos():
    """30 relíquias douradas, sempre nos mesmos lugares, nas calçadas."""
    rnd, lista = random.Random(77), []
    while len(lista) < TOTAL_ITENS:
        i, j = rnd.randrange(-N, N), rnd.randrange(-N, N)
        if tipo_quadra(i, j) == 'aeroporto':
            continue
        t = rnd.choice([18.0, 30.0, 42.0])
        lista.append(mundo(*rnd.choice([(i * B + t, j * B + 7.8), (i * B + 7.8, j * B + t)])))
    return lista


def territorio_em(gx, gz):
    for k, (_, _, i, j) in enumerate(TERRITORIOS):
        if i * B <= gx < (i + 2) * B and j * B <= gz < (j + 2) * B:
            return k
    return None


class Bandido:
    def __init__(self, jogo, gangue, x, z, hostil):
        self.gangue, self.x, self.z, self.hostil = gangue, x, z, hostil
        self.hp, self.fase, self.caido, self.espera = 50, 0.0, 0.0, random.uniform(1.0, 2.5)
        self.yaw, self.sem_ver = random.uniform(-math.pi, math.pi), 0.0
        self.ente = Ente(jogo.camada, [jogo.modelos['gang_' + gangue]])


class Conteudo:
    """Gangues, atributos, avião e paraquedas, serviços, tunagem, negócios, itens e menu."""

    def iniciar_conteudo(self):
        self.capitulo, self.parte, self.em_historia, self.falas_vistas = 0, 0, False, set()
        self.estat = dict(respeito=0.0, musculo=0.0, gordura=0.0, resistencia=0.0)
        self.cabelo, self.tom = 3, 0                        # boné castanho
        self.donos = [g for _, g, _, _ in TERRITORIOS]      # None = território seu
        self.negocios, self.coletados = [], set()
        self.bandidos, self.guerra, self.abatidos, self.abates_area = [], None, 0, 0
        self.area_atual = None
        self.servico, self.nivel_servico, self.salto = None, 1, None
        self.suspeito, self.incendio, self.apagando = None, None, 0.0
        for chave, (_, cor, pele, cabelo) in GANGUES.items():
            self.modelos['gang_' + chave] = boneco(PELES[pele], (.08, .08, .1), (.03, .02, .02), cabelo, 2,
                                                   camisa=cor)
        self.helice_aviao = Ente(self.camada, [fazer_helice_aviao()])
        self.paraquedas = Ente(self.camada, [fazer_paraquedas()])
        rnd = random.Random(9)
        self.premios, modelo = [], {t: fazer_premio(c) for t, c in
                                    (('vida', (1, .1, .1)), ('colete', (.2, .4, 1)), ('suborno', (.2, 1, .3)))}
        while len(self.premios) < 24:
            a, b, t = rnd.randrange(-N, N), rnd.randrange(-N, N), ('vida', 'colete', 'suborno')[len(self.premios) % 3]
            if tem_rua(a, b, 1, 0):
                self.premios.append((t, mundo(a * B + 30, b * B + 5), Ente(self.camada, [modelo[t]])))
        self.volta, self.saltos = [0.0] * len(self.premios), set()
        self.heli_pol = Ente(self.camada, [self.modelos['heli']])
        self.helice_pol = Ente(self.camada, [fazer_helice()])
        self.heli_xz, self.heli_tiro = [0.0, 0.0], 0.0
        item = fazer_item()
        self.itens = [(pos, Ente(self.camada, [item])) for pos in itens_escondidos()]
        foguete, bola = fazer_unidade((1, .55, .1)), fazer_bola()
        self.municoes_voando = []
        self.pool_tiro = {'foguete': [Ente(self.camada, [foguete]) for _ in range(4)],
                          'granada': [Ente(self.camada, [bola]) for _ in range(4)]}
        self.jato = Ente(self.camada, [fazer_unidade((.35, .65, 1.0))])
        for tipo, cor, gx, gz, d in (('aviao', (.9, .9, .88), 150, 20, (0, 1)), ('ambulancia', (.9, .9, .9), 102, 3.6, (1, 0)),
                                     ('policia', (.9, .9, .93), -100, -56.4, (1, 0)),
                                     ('bombeiro', (.82, .03, .02), 42, 123.6, (1, 0)),
                                     ('taxi', (.95, .68, .02), -46, 63.6, (1, 0))):
            v = self.parar(tipo, cor, gx, gz, *d)
            v.casa = (v.x, v.z, v.yaw)

    # ------------------------------------------------------------ jogo salvo
    def dados_conteudo(self):
        c = self.meu_carro
        return dict(capitulo=self.capitulo, parte=self.parte, estat=self.estat, cabelo=self.cabelo, tom=self.tom, donos=self.donos, negocios=self.negocios,
                    coletados=sorted(self.coletados),
                    carro=dict(turbo=c.turbo, blindado=c.blindado, hidraulica=c.hidraulica, nitro=c.nitro,
                               cor=list(c.cor)))

    def carregar_conteudo(self, d):
        self.capitulo = max(0, min(len(HISTORIA), int(d.get('capitulo', 0))))
        self.parte = max(0, int(d.get('parte', 0)))
        for k in self.estat:
            self.estat[k] = float(d.get('estat', {}).get(k, 0))
        self.cabelo = int(d.get('cabelo', 3)) % len(CABELOS)
        self.tom = int(d.get('tom', 0)) % len(TONS)
        donos = d.get('donos', [])
        if len(donos) == len(TERRITORIOS):
            self.donos = [g if g in GANGUES else None for g in donos]
        self.negocios = [n for n in d.get('negocios', []) if n in NEGOCIOS]
        self.coletados = {int(k) for k in d.get('coletados', []) if 0 <= int(k) < TOTAL_ITENS}
        carro, c = d.get('carro', {}), self.meu_carro
        c.turbo, c.blindado = bool(carro.get('turbo')), bool(carro.get('blindado'))
        c.hidraulica, c.nitro = bool(carro.get('hidraulica')), int(carro.get('nitro', 0))
        if 'cor' in carro:
            c.cor = c.ente.cor = tuple(float(x) for x in carro['cor'])
            c.ente.c.rgb = c.cor

    # ------------------------------------------------------------ atributos e renda
    def mudar_estat(self, **mud):
        for k, v in mud.items():
            self.estat[k] = max(0.0, min(100.0, self.estat[k] + v))

    def novo_dia(self):
        renda = sum(NEGOCIOS[n] * 8 // 100 for n in self.negocios) + 200 * self.donos.count(None)
        if renda:
            self.dinheiro += renda
            self.avisar('Renda do dia: R$ %d' % renda, 3)
            self.salvar()

    def corpo(self):
        """Largura do personagem conforme músculo e gordura."""
        larg = 1 + self.estat['musculo'] * .0022 + self.estat['gordura'] * .0032
        self.eu.e.xyz = (larg, 1, 1 + self.estat['gordura'] * .004)

    # ------------------------------------------------------------ lojas novas
    def menu_loja_extra(self, tipo, op):
        def item(texto, preco, fazer, aviso):
            op.append(('%s - R$ %d' % (texto, preco), lambda: self.pagar(preco, fazer, aviso)))

        def arma(nome, balas):
            def fazer():
                self.municao[nome] += balas
                self.arma = nome
            return fazer

        if tipo == 'armas':
            item('Escopeta + 24', 350, arma('escopeta', 24), 'Escopeta comprada')
            item('Fuzil + 90', 900, arma('fuzil', 90), 'Fuzil comprado')
            item('Lança-foguetes + 5', 1500, arma('foguete', 5), 'Cuidado com isso')
            item('6 granadas', 400, arma('granada', 6), 'Granadas compradas')
        elif tipo == 'academia':
            item('Puxar ferro', 20, lambda: self.mudar_estat(musculo=8, gordura=-4), 'Mais músculo')
            item('Esteira', 20, lambda: self.mudar_estat(resistencia=8, gordura=-7), 'Mais fôlego')
        elif tipo == 'barbeiro':
            def cortar(c):
                self.cabelo = c
                self.montar_eu(None)

            def pintar():
                self.tom = (self.tom + 1) % len(TONS)
                self.montar_eu(None)

            for c, (nome, _) in enumerate(CABELOS):
                item(nome, 30, lambda c=c: cortar(c), 'Corte novo')
            item('Pintar de ' + TONS[(self.tom + 1) % len(TONS)][0], 40, pintar, 'Cor nova')
        if tipo in NEGOCIOS:
            preco = NEGOCIOS[tipo]
            if tipo in self.negocios:
                op.append(('Negócio seu: R$ %d por dia' % (preco * 8 // 100), None))
            else:
                item('Comprar este negócio', preco, lambda: self.negocios.append(tipo), 'O negócio é seu')

    def menu_oficina(self, v, op):
        def item(texto, preco, fazer, aviso):
            op.append(('%s - R$ %d' % (texto, preco), lambda: self.pagar(preco, fazer, aviso)))

        def liga(nome):
            return lambda: setattr(v, nome, True)

        item('Nitro (3 cargas)', 300, lambda: setattr(v, 'nitro', 3), 'Nitro instalado')
        if not v.turbo:
            item('Motor turbo', 600, liga('turbo'), 'Motor turbinado')
        if not v.blindado:
            item('Blindagem', 500, liga('blindado'), 'Blindado')
        if not v.hidraulica and eh_carro(v):
            item('Suspensão hidráulica', 250, liga('hidraulica'), 'Agora o carro pula')

    def usar_nitro(self):
        v = self.veiculo
        if v and v.nitro > 0 and v.boost <= 0:
            v.nitro -= 1
            v.boost = 2.5

    def pular_carro(self):
        v = self.veiculo
        if v and v.hidraulica and v.y <= .01:
            v.vy = 4.2

    # ------------------------------------------------------------ menu principal
    lento, recarga, cao, aves = 0.0, 0.0, None, None

    def especial(self):
        if self.tempo < self.recarga:
            self.avisar('Habilidade recarregando', 2)
            return
        self.lento, self.recarga = 8.0, self.tempo + 40
        self.avisar('Câmera lenta e resistência!', 2)

    def chamar_cao(self):
        if self.cao:
            self.cao.mostrar(False)
            self.cao = None
        else:
            self.cao = Ente(self.camada, [fazer_cachorro()])
            self.caox, self.caoz = self.px + 1.5, self.pz

    def passo_bichos(self, dt):
        if self.aves is None:
            modelo = fazer_passaro()
            self.aves = [Ente(self.camada, [modelo]) for _ in range(6)]
            for a in self.aves:
                a.mostrar(True)
        for k, a in enumerate(self.aves):
            q, r = self.tempo * .35 + k * 1.05, 14 + k * 3
            a.por(self.px + math.cos(q) * r, 12 + k + math.sin(q * 3), self.pz + math.sin(q) * r, -q)
        if self.cao:
            self.cao.mostrar(not self.veiculo)
            dx, dz = self.px - self.caox, self.pz - self.caoz
            d = math.hypot(dx, dz)
            if d > 30:
                self.caox, self.caoz = self.px + 1.5, self.pz
            elif d > 2:
                anda = min(d - 2, 8 * dt)
                self.caox, self.caoz = self.caox + dx / d * anda, self.caoz + dz / d * anda
            self.cao.por(self.caox, .14, self.caoz, math.atan2(dx, dz))

    def chamar_veiculo(self, tipo):
        gx, gz = grade(self.px, self.pz)
        extras = [o for o in self.veiculos if o.temp and o.modo == 'parado']
        if len(extras) >= MAX_CHAMADOS:
            self.remover_veiculo(extras[0])
        v = self.parar(tipo, random.choice(TINTAS), gx, round(gz / B) * B + 2.9, 1, 0)
        v.temp = True

    def curar(self):
        self.vida, self.colete = max(self.vida, 100), max(self.colete, 100)

    def menu_celular(self):
        def item(nome, preco, fazer):
            return ('%s (R$ %d)' % (nome, preco), lambda: self.pagar(preco, fazer, nome + ': feito'))
        self.abrir_menu('CELULAR', [item('Mecânico: moto', 150, lambda: self.chamar_veiculo('moto')),
                                    item('Mecânico: carro', 300, lambda: self.chamar_veiculo('sedan')),
                                    item('Socorro: vida e colete', 400, self.curar),
                                    ('Cachorro: chamar / dispensar', self.chamar_cao),
                                    item('Suborno: sumir a polícia', 1500, self.limpar_ficha)])

    def menu_principal(self):
        if self.painel:
            self.fechar_menu()
            return
        self.abrir_menu('MENU', [('Estatísticas', self.menu_estat), ('Configurações', self.menu_config),
                                 ('Menu inicial', self.menu_inicial), ('Truques', self.menu_truques),
                                 ('Salvar o jogo', self.salvar_avisando), ('Atividades', self.menu_atividades),
                                 ('Habilidade especial', self.especial),
                                 ('Celular', self.menu_celular),
                                 ('Jogar com amigos', self.menu_amigos)])

    def salvar_avisando(self):
        self.salvar()
        self.avisar('Jogo salvo', 2)

    def menu_estat(self):
        e = self.estat
        linhas = ['Respeito %d%%' % e['respeito'], 'Músculo %d%%' % e['musculo'], 'Gordura %d%%' % e['gordura'],
                  'Resistência %d%%' % e['resistencia'], 'Missões %d' % self.n_missao,
                  'Relíquias %d de %d' % (len(self.coletados), TOTAL_ITENS),
                  'Territórios %d de %d' % (self.donos.count(None), len(TERRITORIOS)),
                  'Negócios %d de %d' % (len(self.negocios), len(NEGOCIOS))]
        self.abrir_menu('ESTATÍSTICAS', [(t, None) for t in linhas])

    def menu_truques(self):
        def vida():
            self.vida = self.colete = self.folego = 100.0

        def armas():
            for k in self.municao:
                self.municao[k] = 30 if k in ('foguete', 'granada') else 300

        def dinheiro():
            self.dinheiro += 5000

        def sem_policia():
            self.limpar_ficha()

        def chuva():
            self.quer_chuva = 0.0 if self.quer_chuva else 1.0
            self.muda_tempo = 200.0

        def hora():
            self.hora, self.t_clima = (self.hora + 6) % 24, 0.0

        def chamar(tipo):
            def fazer():
                if self.veiculo or self.salto:
                    self.avisar('Fique a pé para chamar um veículo', 2)
                    return
                gx, gz = grade(self.px, self.pz)
                if abs(gx - round(gx / B) * B) < abs(gz - round(gz / B) * B):
                    pos, d = (round(gx / B) * B + 2.9, gz), (0, 1)
                else:
                    pos, d = (gx, round(gz / B) * B + 2.9), (1, 0)
                if tipo in ('heli', 'aviao'):
                    v = next(v for v in self.veiculos if v.tipo == tipo)
                    v.x, v.z = mundo(*pos)
                    v.yaw, v.y, v.v = rumo(pos[0], pos[1], *d), 0.0, 0.0
                    v.hp, v.fogo, v.morto, v.modo = 100.0, 0.0, 0.0, 'parado'
                    v.ente.c.rgb = v.cor
                else:
                    extras = [o for o in self.veiculos if o.temp and o.modo == 'parado' and o is not self.incendio]
                    if len(extras) >= MAX_CHAMADOS:          # o mais antigo sai para dar lugar
                        self.remover_veiculo(extras[0])
                    self.parar(tipo, random.choice(TINTAS), pos[0], pos[1], *d).temp = True
            return fazer

        self.abrir_menu('TRUQUES', [('Vida e colete cheios', vida), ('Munição para tudo', armas),
                                    ('R$ 5000', dinheiro), ('Sumir com a polícia', sem_policia),
                                    ('Chuva sim/não', chuva), ('Avançar 6 horas', hora),
                                    ('Chamar moto', chamar('moto')), ('Chamar carro', chamar('sedan')),
                                    ('Chamar avião', chamar('aviao')), ('Chamar helicóptero', chamar('heli'))])

    # ------------------------------------------------------------ avião, salto
    def lugar_livre(self, x, z):
        """Ponto mais próximo que não fica dentro de prédio nem na água."""
        for r in range(0, 60, 3):
            for k in range(8 if r else 1):
                nx, nz = x + math.sin(k * math.pi / 4) * r, z + math.cos(k * math.pi / 4) * r
                gx, gz = grade(nx, nz)
                if abs(gx) < LIM + RUA and abs(gz) < LIM + RUA and not self.cidade.bate(gx, gz, .4):
                    return nx, nz
        return mundo(14, 7.8)

    def voar_aviao(self, v, dt, acel, freio, giro_in):
        sobe = self.apertado('subir', ord('r')) - self.apertado('descer', ord('c'))
        no_ar = v.y > .3
        forca = 13 if v.turbo or v.boost > 0 else 10
        v.v += ((forca if acel else 0) - (14 if freio else 0)) * dt
        v.v = max(0.0, min(34.0, v.v - v.v * (.06 if no_ar else .12) * dt))
        if no_ar:
            if v.v < 13:
                v.y -= (13 - v.v) * 1.2 * dt            # sem velocidade, perde altura
            else:
                v.y += sobe * 10 * dt
        elif v.v > 15 and sobe > 0:
            v.y = .4
        v.y = max(0.0, min(80.0, v.y - (8 * dt if v.fogo > 0 else 0)))
        v.yaw += giro_in * (1.0 if no_ar else 1.3 * min(1.0, v.v / 6)) * dt
        v.inclina += (-giro_in * .45 * no_ar - v.inclina) * min(1, 4 * dt)
        nx, nz = v.x + math.sin(v.yaw) * v.v * dt, v.z + math.cos(v.yaw) * v.v * dt
        gx, gz = grade(nx, nz)
        if max(abs(gx), abs(gz)) > LIM + 85:            # fim do mapa: faz a volta
            v.yaw += math.pi
            return
        bateu = self.cidade.bate(gx, gz, 1.2) if v.y < 2 else False
        if bateu or self.cidade.altura_em(gx, gz) > v.y + .4:
            self.dano_veiculo(v, max(0.0, v.v - 5) * 6)
            v.v *= .2
        else:
            v.x, v.z = nx, nz
        if v.y <= .3 and em_agua(*grade(v.x, v.z)):
            self.dano_veiculo(v, 200)                   # caiu no mar
        self.px, self.pz = v.x, v.z

    def saltar(self, v):
        v.modo = 'caindo'
        self.salto = dict(aberto=False, vy=0.0)
        self.px, self.py, self.pz, self.pyaw = v.x, max(3.0, v.y), v.z, v.yaw
        self.veiculo = None
        self.cam_yaw, self.cam_extra = self.cam_yaw + self.cam_extra, 0.0
        self.eu.mostrar(True)
        self.avisar('SALTOU! Toque em PARAQUEDAS', 2.5)

    def abrir_paraquedas(self):
        if self.salto:
            self.salto['aberto'] = True

    def passo_salto(self, dt, jx, jy):
        s = self.salto
        if s['aberto']:
            s['vy'] += (-4.5 - s['vy']) * min(1, 3 * dt)
            self.pyaw += jx * 1.6 * dt
            vel = 9.0 + 4 * jy
        else:
            s['vy'] = max(-32.0, s['vy'] - 14 * dt)
            self.pyaw += jx * 1.2 * dt
            vel = 6.0
        self.cam_yaw += dif_ang(self.pyaw, self.cam_yaw) * min(1, 4 * dt)
        nx, nz = self.px + math.sin(self.pyaw) * vel * dt, self.pz + math.cos(self.pyaw) * vel * dt
        gx, gz = grade(nx, nz)
        if max(abs(gx), abs(gz)) < LIM + 85:
            self.px, self.pz = nx, nz
        gx, gz = grade(self.px, self.pz)
        self.cidade.bate(gx, gz, .1)
        solo = -1.7 if em_agua(gx, gz) else self.cidade.altura_em(gx, gz)
        self.py += s['vy'] * dt
        self.balanco = .5
        if self.py <= max(solo, .14 if solo >= 0 else solo):
            impacto, self.salto = -s['vy'], None
            if not em_agua(gx, gz):
                self.px, self.pz = self.lugar_livre(self.px, self.pz)
                self.py = .14
                if impacto > 12:
                    self.ferir((impacto - 12) * 6)
            else:
                self.py = solo

    # ------------------------------------------------------------ armas pesadas
    def disparar(self, arma, x, z):
        """Foguete voa reto; granada faz um arco."""
        livres = [e for e in self.pool_tiro[arma] if all(m['ente'] is not e for m in self.municoes_voando)]
        if not livres:
            return
        fx, fz = math.sin(self.pyaw), math.cos(self.pyaw)
        d = max(3.0, min(22.0, math.hypot(x - self.px, z - self.pz)))
        if arma == 'foguete':
            vel, vy, tempo = 34.0, 0.0, 2.2
        else:
            tempo = 1.3
            vel, vy = d / tempo, 6.5
        self.municoes_voando.append(dict(tipo=arma, ente=livres[0], x=self.px + fx * .8, y=max(1.2, self.py + 1.3),
                                         z=self.pz + fz * .8, vx=fx * vel, vy=vy, vz=fz * vel, t=tempo,
                                         yaw=self.pyaw))

    def passo_municoes(self, dt):
        for m in list(self.municoes_voando):
            granada = m['tipo'] == 'granada'
            if granada:
                m['vy'] -= 10 * dt
            m['x'] += m['vx'] * dt
            m['y'] = max(.15, m['y'] + m['vy'] * dt)
            m['z'] += m['vz'] * dt
            m['t'] -= dt
            if granada and m['y'] <= .15:
                m['vx'] *= .9
                m['vz'] *= .9
                m['vy'] = 0.0
            bateu = self.cidade.altura_em(*grade(m['x'], m['z'])) > m['y']
            if not granada and not bateu:
                alvos = self.veiculos + self.policiais + self.bandidos + self.pedestres
                bateu = any(math.hypot(o.x - m['x'], o.z - m['z']) < 1.5 and abs(getattr(o, 'y', 0.0) + 1 - m['y']) < 2
                            for o in alvos)
            if m['t'] <= 0 or bateu:
                self.municoes_voando.remove(m)
                m['ente'].mostrar(False)
                self.estouro(m['x'], m['y'], m['z'], 7.0)
                if not self.guerra:
                    self.crime(2)
                continue
            m['ente'].mostrar(True)
            m['ente'].por(m['x'], m['y'], m['z'], m['yaw'])
            m['ente'].e.xyz = (.18, .18, .18) if granada else (3, 3, .9)

    def estouro(self, x, y, z, raio, ignorar=None, poupar_jogador=False):
        e = min(self.explosoes, key=lambda e: e[1])
        e[0].mostrar(True)
        e[0].por(x, y, z, 0)
        e[1] = self.tempo + .55
        self.sons.tocar('explosao')
        v = self.veiculo
        altura = v.y if v else self.py
        if not poupar_jogador and math.hypot(x - self.px, z - self.pz) < raio and abs(altura - y) < raio:
            if v:
                self.dano_veiculo(v, 40)
            self.ferir(35)
        for p in self.pedestres:
            if math.hypot(p.x - x, p.z - z) < raio and y < 5:
                self.derrubar(p)
        for p in self.policiais:
            if not p.caido and math.hypot(p.x - x, p.z - z) < raio and y < 5:
                p.hp, p.caido = 0, self.tempo + 8
        for b in self.bandidos:
            if not b.caido and math.hypot(b.x - x, b.z - z) < raio and y < 5:
                self.ferir_bandido(b, 100)
        for o in self.veiculos:
            if o is not ignorar and o is not self.veiculo and math.hypot(o.x - x, o.z - z) < raio \
                    and abs(o.y - y) < raio:
                self.dano_veiculo(o, 75)

    # ------------------------------------------------------------ gangues
    def novo_bandido(self, gangue, hostil, dmin=14, dmax=30):
        for _ in range(12):
            a, d = random.uniform(0, math.tau), random.uniform(dmin, dmax)
            x, z = self.px + math.sin(a) * d, self.pz + math.cos(a) * d
            gx, gz = grade(x, z)
            if abs(gx) < LIM and abs(gz) < LIM and not self.cidade.bate(gx, gz, .5):
                self.bandidos.append(Bandido(self, gangue, x, z, hostil))
                return

    def ferir_bandido(self, b, dano):
        for o in self.bandidos:                       # o bando todo reage
            o.hostil = True
        b.hp -= dano
        if b.hp <= 0 and not b.caido:
            b.caido = self.tempo + 8
            self.abatidos += 1
            self.abates_area += 1
            self.mudar_estat(respeito=1)
            self.dinheiro += 30

    def limpar_bandidos(self):
        for b in self.bandidos:
            b.ente.mostrar(False)
        self.bandidos, self.guerra, self.abates_area = [], None, 0

    def passo_gangues(self, dt):
        v = self.veiculo
        gx, gz = grade(self.px, self.pz)
        area = territorio_em(gx, gz)
        if area != self.area_atual and not self.guerra:
            self.area_atual, self.abates_area = area, 0
            if area is not None:
                nome, dono = TERRITORIOS[area][0], self.donos[area]
                self.avisar('%s\n%s' % (nome, 'território seu' if dono is None else 'área dos ' + GANGUES[dono][0]), 2.5)
        no_alto = self.salto or (v and v.y > 3)
        vivos = [b for b in self.bandidos if not b.caido]
        if self.guerra:
            _, _, i, j = TERRITORIOS[self.guerra['area']]
            fora = max(i * B - gx, gx - (i + 2) * B, j * B - gz, gz - (j + 2) * B)
            if fora > 30:
                self.avisar('Você abandonou a guerra', 3)
                self.limpar_bandidos()
                return
            if not vivos:
                self.guerra['onda'] += 1
                if self.guerra['onda'] > 3:
                    k = self.guerra['area']
                    self.donos[k], self.guerra, self.abates_area = None, None, 0
                    self.dinheiro += 1000
                    self.mudar_estat(respeito=15)
                    self.avisar('TERRITÓRIO CONQUISTADO!\n%s  + R$ 1000' % TERRITORIOS[k][0], 4)
                    self.sons.tocar('moeda')
                    self.salvar()
                else:
                    for _ in range(2 + self.guerra['onda']):
                        self.novo_bandido(self.guerra['gangue'], True, 16, 32)
                    self.avisar('Onda %d de 3' % self.guerra['onda'], 2)
        elif area is not None and self.donos[area] is not None and not no_alto:
            dono = self.donos[area]
            if self.abates_area >= 3 and not self.em_historia:
                self.guerra = dict(area=area, gangue=dono, onda=1)
                self.avisar('GUERRA DE TERRITÓRIO!\nAguente 3 ondas', 3)
                for _ in range(3):
                    self.novo_bandido(dono, True, 16, 32)
            elif len(vivos) < 3 and random.random() < dt:
                self.novo_bandido(dono, False)
        for b in list(self.bandidos):
            dx, dz = self.px - b.x, self.pz - b.z
            d = math.hypot(dx, dz)
            if d > 80 or (b.caido and self.tempo > b.caido):
                b.ente.mostrar(False)
                if b in self.bandidos:
                    self.bandidos.remove(b)
                continue
            b.ente.mostrar(True)
            if b.caido:
                b.ente.por(b.x, .3, b.z, b.yaw, 1.5)
                continue
            anda = 0.0
            if b.hostil:
                b.yaw = math.atan2(dx, dz)
                visto = self.ve(b.x, b.z, self.px, self.pz)
                b.sem_ver = 0.0 if visto and d < 30 else b.sem_ver + dt
                if b.sem_ver > 7 and not no_alto:        # preso atrás de um prédio: dá a volta
                    antes = len(self.bandidos)
                    self.novo_bandido(b.gangue, True, 14, 24)
                    if len(self.bandidos) > antes:
                        b.ente.mostrar(False)
                        self.bandidos.remove(b)
                        continue
                anda = 3.6 if d > 9 or not visto else 0.0
                for mx, mz in ((dx, dz), (dx, 0), (0, dz)) if anda else ():
                    m = math.hypot(mx, mz) or 1
                    nx, nz = b.x + mx / m * anda * dt, b.z + mz / m * anda * dt
                    if not self.cidade.bate(*grade(nx, nz), .35):
                        b.x, b.z = nx, nz
                        break
            else:
                anda = .8
                if random.random() < dt * .4:
                    b.yaw += random.uniform(-2, 2)
                nx, nz = b.x + math.sin(b.yaw) * anda * dt, b.z + math.cos(b.yaw) * anda * dt
                if self.cidade.bate(*grade(nx, nz), .35):
                    b.yaw += 1.6
                else:
                    b.x, b.z = nx, nz
            b.fase += anda * dt * 2.4
            b.ente.por(b.x, .14, b.z, b.yaw, 0, math.sin(b.fase) * .7)
            if b.hostil:
                b.espera -= dt
                if b.espera <= 0 and d < 24 and not no_alto and self.ve(b.x, b.z, self.px, self.pz):
                    b.espera = random.uniform(1.4, 2.8)
                    self.traco((b.x, 1.35, b.z), (self.px, 1.2, self.pz))
                    self.sons.tocar('tiro', max(.15, 1 - d / 30))
                    if random.random() < .35:
                        if self.veiculo:
                            self.dano_veiculo(self.veiculo, 3)
                            self.ferir(1.5)
                        else:
                            self.ferir(5)
                        if not self.bandidos:         # você caiu: o bando some
                            return

    # ------------------------------------------------------------ serviços (táxi, ambulância...)
    def alternar_servico(self):
        if self.servico:
            self.parar_servico('Serviço encerrado')
            return
        v = self.veiculo
        if not v or v.tipo not in SERVICOS:
            return
        self.fim_missao(1)
        self.servico, self.nivel_servico = v.tipo, 1
        if v.tipo == 'policia':
            self.limpar_ficha()
        self.avisar('SERVIÇO: %s' % SERVICOS[v.tipo], 2)

    def parar_servico(self, texto):
        self.servico = None
        self.fim_missao(5)
        self.avisar(texto, 2)

    def novo_servico(self):
        s, n = self.servico, self.nivel_servico
        self.titulo = '%s  nível %d' % (SERVICOS[s], n)
        self.premio = 80 + 40 * n
        eu = (self.px, self.pz)
        if s == 'taxi':
            de, para = self.ponto_rua(60, 150), self.ponto_rua(150, 330)
            et = [self.etapa('Pare ao lado do passageiro', de, 6, 'veiculo', parar=True, tipo='passageiro'),
                  self.etapa('Leve o passageiro ao destino', para, 7, 'veiculo',
                             int(math.dist(de, para) / 7) + 20, parar=True)]
        elif s == 'ambulancia':
            de = self.ponto_rua(70, 200)
            hosp = mundo(90, 3.0)
            et = [self.etapa('Pare ao lado da pessoa ferida', de, 7, 'veiculo', int(math.dist(eu, de) / 7) + 30,
                             parar=True, tipo='passageiro'),
                  self.etapa('Leve ao HOSPITAL', hosp, 8, 'veiculo', int(math.dist(de, hosp) / 8) + 25, parar=True)]
            et[0]['deitado'] = True
        elif s == 'bombeiro':
            alvo = self.ponto_rua(80, 220)
            et = [self.etapa('Pare perto do carro em chamas e espere a água', alvo, 14, 'veiculo',
                             int(math.dist(eu, alvo) / 7) + 35, tipo='apagar')]
        else:
            et = [self.etapa('Bata no carro suspeito até parar', None, tempo=90, tipo='perseguir')]
        self.etapas, self.relogio_missao = et, None
        self.iniciar_etapa()

    def criar_incendio(self, pos):
        v = Veiculo(self, 'hatch', random.choice(TINTAS), pos[0], pos[1], random.uniform(-3, 3))
        v.hp, v.fogo, v.temp = 30.0, 999.0, True
        self.veiculos.append(v)
        self.incendio, self.apagando = v, 0.0

    def criar_suspeito(self):
        v = Veiculo(self, 'sedan', (.04, .04, .05))
        self.veiculos.append(v)
        for _ in range(12):          # garante que o fugitivo nasce perto, senão a missão falha na hora
            self.renascer(v, 45, 100)
            if math.hypot(v.x - self.px, v.z - self.pz) < 180:
                break
        v.vel_alvo, v.suspeito, v.hp = 13.0, True, 100.0
        self.suspeito = v

    def encerrar_alvos(self):
        """Chamado quando uma missão ou serviço termina."""
        if self.incendio in self.veiculos:
            self.remover_veiculo(self.incendio)
        if self.suspeito:
            self.suspeito.suspeito, self.suspeito.temp = False, True
        self.incendio = self.suspeito = None
        self.jato.mostrar(False)

    def etapa_especial(self, e, dt):
        """Objetivos que não são só chegar num lugar. Devolve True quando cumpridos."""
        v = self.veiculo
        if e['tipo'] == 'derrotar':
            return self.abatidos - e['base'] >= e['quantos']
        if e['tipo'] == 'despistar':
            return self.procurado == 0
        if e['tipo'] == 'voar':
            return bool(v and v.tipo in ('heli', 'aviao'))
        if e['tipo'] == 'apagar':
            f = self.incendio
            perto = f and v and v.tipo == 'bombeiro' and abs(v.v) < 3 and math.hypot(f.x - v.x, f.z - v.z) < e['raio']
            self.jato.mostrar(bool(perto))
            if not perto:
                return False
            dx, dz = f.x - v.x, f.z - v.z
            self.jato.por(v.x, 2.4, v.z, math.atan2(dx, dz), 0)
            self.jato.e.xyz = (7 + math.sin(self.tempo * 30) * 2, 7, math.hypot(dx, dz))
            self.apagando += dt
            return self.apagando > 3.0
        if e['tipo'] == 'perseguir':
            s = self.suspeito
            if not s:
                return False
            if math.hypot(s.x - self.px, s.z - self.pz) > 260:
                self.relogio_missao = 0.0                 # o suspeito fugiu
                return False
            return s.hp <= 0 or s.fogo > 0 or bool(s.morto)
        return False

    # ------------------------------------------------------------ itens escondidos
    def passo_itens(self, dt):
        v = self.veiculo
        alcance = 2.8 if v else 1.6
        for k, (pos, ente) in enumerate(self.itens):
            d = math.hypot(pos[0] - self.px, pos[1] - self.pz)
            ente.mostrar(k not in self.coletados and d < 90)
            if k in self.coletados or d >= 90:
                continue
            ente.por(pos[0], .14 + math.sin(self.tempo * 2 + k) * .12, pos[1], self.tempo * 2)
            altura = v.y if v else self.py
            if d < alcance and altura < 3:
                self.coletados.add(k)
                premio = 10000 if len(self.coletados) == TOTAL_ITENS else 100
                self.dinheiro += premio
                self.sons.tocar('moeda')
                self.avisar('Relíquia %d de %d\n+ R$ %d' % (len(self.coletados), TOTAL_ITENS, premio), 2.5)
                self.salvar()

    def passo_conteudo(self, dt):
        self.passo_gangues(dt)
        self.passo_municoes(dt)
        self.passo_itens(dt)
        self.passo_extras_rua(dt)
        for v in self.veiculos:
            v.boost = max(0.0, v.boost - dt)
            if v.modo == 'caindo':                      # aeronave sem piloto despenca
                v.y -= 14 * dt
                v.x += math.sin(v.yaw) * v.v * dt * .6
                v.z += math.cos(v.yaw) * v.v * dt * .6
                gx, gz = grade(v.x, v.z)
                if v.y <= max(0.0, self.cidade.altura_em(gx, gz)):
                    v.y, v.modo = max(0.0, v.y), 'parado'
                    self.dano_veiculo(v, 500)
        a = next((v for v in self.especiais_voo() if v is self.veiculo), None) or \
            min(self.especiais_voo(), key=lambda v: math.hypot(v.x - self.px, v.z - self.pz), default=None)
        mostrar = a is not None and math.hypot(a.x - self.px, a.z - self.pz) < 190 and not a.morto
        self.helice_aviao.mostrar(mostrar)
        if mostrar:
            giro = self.tempo * 25 if a is self.veiculo else .5
            self.helice_aviao.por(a.x + math.sin(a.yaw) * 2.95, a.y + 1.3, a.z + math.cos(a.yaw) * 2.95, a.yaw, giro)
        self.paraquedas.mostrar(bool(self.salto and self.salto['aberto']))
        if self.salto and self.salto['aberto']:
            self.paraquedas.por(self.px, self.py, self.pz, self.pyaw)

    def especiais_voo(self):
        return [v for v in self.veiculos if v.tipo == 'aviao']


# ---------------------------------------------------------------- história
HISTORIA = [  # título, prêmio, fala de abertura
    ('A VOLTA', 100, 'TIO BIRA: Você voltou! Cinco anos fora... Pega o carro vermelho e vem pra oficina. '
     'Precisamos conversar, e não é pelo telefone.'),
    ('BICO DE PIZZA', 250, 'TIO BIRA: Devo dinheiro ao Dr. Salgado, o dono de meia cidade. Se eu não pagar, '
     'ele toma a oficina. A Dona Nena, da pizzaria, tem um bico pra você.'),
    ('A COBRANÇA', 400, 'DONA NENA: Os Corvos quebraram minha vitrine! Cobram "proteção" em nome do Salgado. '
     'Toma esta pistola. Só assusta quem merece.'),
    ('FUMAÇA', 600, 'VICK, TAXISTA: Botaram fogo num carro pra assustar quem não vende pro Salgado. '
     'O quartel está sem motorista. Pega o caminhão!'),
    ('A TESTEMUNHA', 700, 'VICK: Eu vi quem acendeu o fogo. Me leva até a delegacia, mas vem de carro, '
     'porque estão me vigiando.'),
    ('O CONTADOR', 900, 'DELEGADA RUTE: Sem prova não prendo ninguém. O contador do Salgado está fugindo '
     'num sedã preto com os livros. Pare aquele carro!'),
    ('PELO AR', 1200, 'TIO BIRA: As cópias precisam chegar à TV, e as ruas estão vigiadas. Vá pelo ar: '
     'avião ou helicóptero.'),
    ('ACERTO FINAL', 5000, 'DR. SALGADO: Então é você o sobrinho do mecânico. Venha até a minha casa, '
     'se tiver coragem.'),
]
ATOS = '''A HERDEIRA|VICK: Marina, filha do Salgado, assumiu os negócios. E ela é mais esperta que o pai.|T4 F9 R8
VITRINES|DONA NENA: Meus vizinhos estão sendo ameaçados. Leve comida pra quem não pode sair de casa.|E7 F9 D
LISTA NEGRA|DELEGADA RUTE: Há uma lista de comerciantes marcados. Junte as páginas antes dela.|C2 T4 F8
OS MENSAGEIROS|TIO BIRA: Os carros pretos dela levam os avisos. Pare todos.|P3 E5 F6
NOITE QUENTE|VICK: Três incêndios na mesma noite. Isso é recado.|I3 T4 D
O COFRE|MARINA: Meu pai perdeu por ser previsível. Tente me acompanhar.|R12 C1 F12
TRAIÇÃO|VICK: Alguém contou nosso plano. Tira a gente daqui e acha o dedo-duro.|D P2 T5
A QUEDA DE MARINA|DELEGADA RUTE: Temos o mandado. Abra caminho até ela.|R10 F15 T3
CAIS SILENCIOSO|TIO BIRA: Chegou carga estranha pelo mar. A Maré Brava está no meio.|E6 F10 C1
O CAPITÃO|CAPITÃO DORNELES: Neste porto quem manda sou eu. Vá entregar suas pizzas.|E6 R10 F9
OLHOS NO CÉU|DELEGADA RUTE: Preciso de fotos aéreas das rotas dele.|A8 F9 T3
MARINHEIRO PERDIDO|VICK: Um marinheiro quer falar, mas está escondido e com medo.|T5 D F9
CARGA ESPALHADA|DONA NENA: As caixas caíram pela cidade. Recolha antes deles.|C3 P2
FOGO NO PORÃO|TIO BIRA: Estão queimando as provas, uma por uma.|I3 F12 R8
COMBOIO|DELEGADA RUTE: O comboio sai hoje. Nenhum carro pode escapar.|P4 D F6
MARÉ BAIXA|CAPITÃO DORNELES: Acha que é herói? Venha descobrir.|A6 F18 T3
SANTINHOS|VEREADOR PRADO: Quero ser prefeito. Faça campanha pra mim e ficará rico.|E9 R10
PROMESSAS|VICK: O Prado sorri demais. Vamos ouvir o que o povo diz.|T7 C1
COMPRA DE VOTOS|DONA NENA: Ele está pagando por voto com o dinheiro do Salgado!|C2 P2 F8
DEBATE|DELEGADA RUTE: Proteja as testemunhas até o debate.|T6 F12
APAGÃO|TIO BIRA: Cortaram a luz e atearam fogo. Corre!|I4 E5
GRAVAÇÕES|VICK: As fitas do Prado existem. E ele sabe que sabemos.|P3 D R10
DIA DA URNA|DELEGADA RUTE: Leve eleitores pra votar e afaste os capangas.|T8 F12
A MÁSCARA CAI|VEREADOR PRADO: Se eu cair, levo a cidade junto!|A6 R10 F15
FUGA DA CADEIA|DELEGADA RUTE: Salgado fugiu. Alguém de dentro abriu a porta.|R10 P3 D
ESCONDERIJOS|TIO BIRA: Avise nossos amigos pra se esconderem.|E8 T4
RASTRO|VICK: Ele deixa dinheiro enterrado pela cidade. Siga o rastro.|C3 F9
REFÉNS DO MEDO|DONA NENA: As gangues voltaram às ruas. Tire as pessoas de lá.|T6 F12
CIDADE EM CHAMAS|TIO BIRA: Ele prefere queimar tudo a perder.|I4 F9 D
ASAS NEGRAS|VICK: Ele comprou pilotos. Domine o céu antes deles.|A10 P2
O IRMÃO DA NENA|DONA NENA: Meu irmão trabalhava pro Salgado. Traga ele pra casa.|T4 F15 D
O ULTIMATO|DR. SALGADO: Entregue as provas, ou a oficina vira cinza.|I3 R12 F9
ALIANÇA|DELEGADA RUTE: Até a Marina quer depor contra o pai.|T5 E6 F9
TROVÃO CALADO|TIO BIRA: Acabe com o último braço armado dele.|F18 D P2
OS LIVROS|VICK: O contador escondeu uma cópia de tudo.|C3 R10
CERCO|DELEGADA RUTE: Feche as saídas da cidade.|R14 P4
ÚLTIMA TRANSMISSÃO|VICK: Leve as provas pra TV, por terra e pelo ar.|E5 A10 D
A OFICINA|TIO BIRA: Eles estão vindo. É a nossa casa, e daqui ninguém nos tira.|F21 I2
O VOO DO SALGADO|DR. SALGADO: Adeus, mecânico. Essa cidade não me merece.|A8 P3
BEM-VINDO DE VOLTA|DELEGADA RUTE: Acabou. Só falta levar todo mundo pra festa.|T6 E4 R8'''
for _k, _l in enumerate(ATOS.split('\n')):
    _nome, _fala, _blocos = _l.split('|')
    HISTORIA.append((_nome, 600 + _k * 50, _fala, _blocos))
FIM = ('TIO BIRA: Salgado está preso e a oficina é nossa. A cidade lembra quem não baixou a cabeça. '
       'Bem-vindo de volta, de verdade.\n\nFIM  (a cidade continua livre para explorar)')


class Historia:
    def etapas_codigo(self, codigo):
        """Monta as etapas de um capítulo; cada bloco concluído vira ponto de controle."""
        E, todas = self.etapa, []
        gangue = ('corvos', 'mare', 'trovao')[self.capitulo % 3]
        for bloco in codigo.split()[self.parte:]:
            c, n = bloco[0], int(bloco[1:] or 1)
            et = []
            if c == 'E':
                et = [E('Busque o pacote na PIZZARIA', mundo(30, -2.9), 6)]
                et += [E('Entrega %d de %d' % (k + 1, n), self.ponto_rua(150, 330), 7, 'veiculo', parar=True)
                       for k in range(n)]
            elif c == 'T':
                for k in range(n):
                    et += [E('Pegue o passageiro %d de %d (de carro)' % (k + 1, n), self.ponto_rua(80, 250), 6,
                             'carro', parar=True, tipo='passageiro'),
                           E('Leve ao destino', self.ponto_rua(150, 330), 7, 'carro', parar=True)]
            elif c == 'F':
                onde = self.ponto_rua(150, 330)
                self.municao['smg'] += n * 12
                self.arma = 'smg'
                luta = E('Vença a gangue', onde, tipo='derrotar', mantem=True)
                luta['quantos'], luta['bando'] = n, gangue
                et = [E('Vá até o confronto', onde, 20), luta]
            elif c == 'R':
                et = [E('Percurso: ponto %d de %d' % (k + 1, n), self.ponto_rua(100, 330), 8, 'veiculo')
                      for k in range(n)]
            elif c == 'A':
                et = [E('Pegue o avião ou o helicóptero', mundo(150, 20), tipo='voar')]
                et += [E('Ponto aéreo %d de %d' % (k + 1, n), self.ponto_rua(200, 450), 20, 'ar', mantem=True)
                       for k in range(n)]
            elif c == 'P':
                et = [E('Pare o carro fugitivo %d de %d' % (k + 1, n), None, tempo=150, tipo='perseguir')
                      for k in range(n)]
            elif c == 'I':
                pega = E('Pegue o caminhão dos bombeiros', None, tipo='pegar')
                pega['quer'] = 'bombeiro'
                et = [pega] + [E('Apague o incêndio %d de %d' % (k + 1, n), self.ponto_rua(100, 300), 14,
                                 'veiculo', tipo='apagar') for k in range(n)]
            elif c == 'C':
                for k in range(n):
                    et.append(E('Recolha os 5 pacotes a pé (grupo %d de %d)' % (k + 1, n),
                                [self.ponto_rua(40, 220) for _ in range(5)], 1.8, 'ape', tipo='coletar'))
            else:
                et = [E('Despiste a polícia', mundo(-30, 3.0), tipo='despistar')]
            et[-1]['fim_bloco'] = True
            todas += et
        return todas

    def falar(self, titulo, texto):
        self.fechar_menu()
        w, h = Window.size
        caixa = BoxLayout(orientation='vertical', padding=h * .025, spacing=h * .01,
                          size=(w * .82, h * .62), pos=(w * .09, h * .05))
        with caixa.canvas.before:
            Color(0, 0, 0, .9)
            Rectangle(pos=caixa.pos, size=caixa.size)
        caixa.add_widget(Label(text=titulo, bold=True, color=(1, .85, .2, 1), font_size=h * .048,
                               size_hint_y=None, height=h * .07))
        caixa.add_widget(Label(text=texto, font_size=h * .04, halign='center', valign='middle',
                               text_size=(w * .76, None)))
        botao = Button(text='CONTINUAR', font_size=h * .038, size_hint_y=None, height=h * .1)
        botao.bind(on_release=lambda _: self.fechar_menu())
        caixa.add_widget(botao)
        self.painel = caixa
        self.toques.clear()
        self.add_widget(caixa)

    def missao_historia(self):
        n = self.capitulo
        nome, premio, fala = HISTORIA[n][:3]
        E = self.etapa
        oficina, delegacia = mundo(-30, 3.0), mundo(-90, -57.0)

        def briga(texto, onde, gangue, quantos):
            e = E(texto, onde, tipo='derrotar', mantem=True)
            e['quantos'], e['bando'] = quantos, gangue
            return e

        def pegar(texto, tipo):
            e = E(texto, None, tipo='pegar')
            e['quer'] = tipo
            return e

        if n == 0:
            et = [E('Entre no carro vermelho', self.meu_carro, tipo='entrar'),
                  E('Vá até a OFICINA do Tio Bira', oficina, 7, 'veiculo')]
        elif n == 1:
            pizza, casa = mundo(30, -2.9), self.ponto_rua(130, 260)
            et = [E('Busque a pizza na PIZZARIA', pizza, 6),
                  E('Entregue antes que esfrie', casa, 7, 'veiculo', 75, parar=True)]
        elif n == 2:
            self.municao['pistola'] += 36
            self.arma = 'pistola'
            pizza = mundo(30, -7.8)
            et = [E('Volte à PIZZARIA', pizza, 8), briga('Enfrente os Corvos', pizza, 'corvos', 3)]
        elif n == 3:
            et = [pegar('Pegue o caminhão dos bombeiros', 'bombeiro'),
                  E('Apague o carro em chamas', self.ponto_rua(100, 220), 14, 'veiculo', 90, tipo='apagar')]
        elif n == 4:
            et = [E('Pare ao lado da Vick (de carro)', self.ponto_rua(80, 170), 6, 'carro', parar=True,
                    tipo='passageiro'),
                  E('Leve a Vick à DELEGACIA', delegacia, 8, 'carro', parar=True)]
        elif n == 5:
            et = [E('Bata no sedã preto até ele parar', None, tempo=120, tipo='perseguir')]
        elif n == 6:
            et = [E('Pegue o avião ou o helicóptero', mundo(150, 20), tipo='voar')]
            for k, (x, z) in enumerate(((150, 210), (-150, 150), (-270, -90))):
                et.append(E('Passe voando pelo ponto %d de 3' % (k + 1), mundo(x, z), 20, 'ar', mantem=True))
        elif n == 7:
            casa = mundo(270, -267)
            self.municao['smg'] += 150
            self.arma = 'smg'
            et = [E('Vá até a casa do Salgado', casa, 20), briga('Vença os capangas', casa, 'trovao', 6),
                  E('Despiste a polícia comprada', oficina, tipo='despistar'),
                  E('Entregue Salgado na DELEGACIA', delegacia, 8)]
        else:
            et = self.etapas_codigo(HISTORIA[n][3])
        self.titulo = 'CAP. %d/%d  %s' % (n + 1, len(HISTORIA), nome)
        self.premio, self.etapas, self.relogio_missao = premio, et, None
        self.em_historia = True
        self.iniciar_etapa()
        if n not in self.falas_vistas:
            self.falas_vistas.add(n)
            self.falar(self.titulo, fala)


# ---------------------------------------------------------------- jogo
class Novidades:
    t_ar = t_drift = assalto_livre = 0.0
    destruicao = None               # [hora do fim, objetos derrubados]

    t_buzina, radares_ent, passadas_perto = 0.0, None, None

    def buzinar(self):
        v = self.veiculo
        if not v or v.tipo in ('heli', 'aviao') or self.tempo < self.t_buzina:
            return
        self.t_buzina = self.tempo + .6
        self.sons.tocar('buzina', .8)
        fx, fz = math.sin(v.yaw), math.cos(v.yaw)

        def na_frente(x, z, alcance, largura):
            dx, dz = x - v.x, z - v.z
            return 0 < dx * fx + dz * fz < alcance and abs(dx * fz - dz * fx) < largura

        for o in self.veiculos:       # quem vai na frente acorda e acelera
            if o is not v and o.modo == 'ia' and math.cos(o.yaw - v.yaw) > .7 and na_frente(o.x, o.z, 30, 5):
                o.pressa, o.distraido = self.tempo + 3, 0.0
        for pe in self.pedestres:
            if pe.estado == 'normal' and na_frente(pe.x, pe.z, 20, 8):
                pe.estado, pe.ate = 'fugindo', self.tempo + 2.5

    def passo_radar(self):
        if self.radares_ent is None:
            m = Malha()
            m.cil(0, 0, 0, .12, 3.2, (.55, .57, .6), lados=8)
            m.caixa(0, 3.4, 0, .7, .5, .45, (.95, .75, .05), PINTURA)
            m.caixa(0, 3.4, .24, .3, .3, .04, (.03, .03, .04), REFLEXIVO)
            m.caixa(0, 3.75, 0, .2, .2, .2, (1, .1, .05), LUZ)
            self.radares_ent = []
            for a, b, d in RADARES:
                if not tem_rua(a, b, *d):
                    continue
                gx, gz = a * B + d[0] * B / 2, b * B + d[1] * B / 2            # meio do quarteirão
                poste = mundo(gx + d[1] * 7.2, gz + d[0] * 7.2)                 # na calçada
                self.radares_ent.append(dict(centro=mundo(gx, gz), poste=poste, volta=0.0,
                                             yaw=rumo(gx, gz, d[0], d[1]), ente=Ente(self.camada, [m])))
        v = self.veiculo
        for r in self.radares_ent:
            X, Z = r['poste']
            perto = math.hypot(X - self.px, Z - self.pz) < 150
            r['ente'].mostrar(perto)
            if not perto:
                continue
            r['ente'].por(X, .14, Z, r['yaw'])
            if (not v or v.tipo in ('heli', 'aviao', 'barco', 'bike') or self.tempo < r['volta']
                    or v.y > 1 or math.dist((v.x, v.z), r['centro']) > 7):
                continue
            kmh = int(abs(v.v) * 3.6)
            if kmh <= LIMITE_RADAR or (self.servico and v.tipo in ('ambulancia', 'bombeiro', 'policia')):
                continue
            r['volta'] = self.tempo + 6
            self.sons.tocar('radar', .7)
            multa = min(self.dinheiro, 60)
            self.dinheiro -= multa
            self.avisar('RADAR! %d km/h (limite %d)\nMulta: R$ %d' % (kmh, LIMITE_RADAR, multa), 2.5)

    def passo_tirou_tinta(self):
        """Passar raspando por outro veículo em alta velocidade dá um prêmio."""
        v = self.veiculo
        if self.passadas_perto is None:
            self.passadas_perto = {}
        if not v or v.tipo in ('heli', 'aviao', 'barco') or abs(v.v) < 14:
            return
        fx, fz = math.sin(v.yaw), math.cos(v.yaw)
        for o in self.veiculos:
            if o is v or o.modo not in ('ia', 'policia') or self.tempo < self.passadas_perto.get(o, 0):
                continue
            dx, dz = o.x - v.x, o.z - v.z
            frente, lado = dx * fx + dz * fz, abs(dx * fz - dz * fx)
            folga = lado - medidas(v)[1] - medidas(o)[1]
            if abs(frente) < 1.5 and 0 < folga < 1.1 and abs(math.cos(o.yaw - v.yaw)) > .8:
                self.passadas_perto[o] = self.tempo + 5
                self.premiar('TIROU TINTA!', 15)

    def passo_manobras(self, dt):
        """Bônus de salto e de derrapagem, e relógio do desafio."""
        v = self.veiculo
        carro = v is not None and v.tipo not in ('heli', 'aviao', 'barco')
        if carro and v.y > .4:
            self.t_ar += dt
        else:
            if carro and self.t_ar > .6:
                self.premiar('SALTO INSANO! %.1f s' % self.t_ar, int(self.t_ar * 100))
            self.t_ar = 0.0
        if carro and v.y <= .4 and abs(v.v) > 15 and abs(v.lat) > (.3 if v.moto else .55):
            self.t_drift += dt
        else:
            if carro and self.t_drift > 1.2:
                self.premiar('DERRAPAGEM! %.1f s' % self.t_drift, int(self.t_drift * 50))
            self.t_drift = 0.0
        if self.destruicao and self.tempo > self.destruicao[0]:
            self.destruicao = None
            self.avisar('TEMPO ESGOTADO\nTente de novo', 3)

    def premiar(self, texto, valor):
        self.dinheiro += valor
        self.avisar('%s\n+ R$ %d' % (texto, valor), 2)

    def iniciar_destruicao(self):
        self.destruicao = [self.tempo + 60, 0]
        self.avisar('DESTRUIÇÃO!\nDerrube 15 objetos com o carro em 60 s', 4)

    def contar_destruicao(self):
        if self.destruicao:
            self.destruicao[1] += 1
            if self.destruicao[1] >= 15:
                self.destruicao = None
                self.premiar('DESAFIO CUMPRIDO!', 1500)
            else:
                self.avisar('Destruição %d de 15' % self.destruicao[1], 1)

    banco, garagem, pedido, pesca = 0, (), None, None
    casas_ent = casa_gps = None

    def marcar_casa(self):
        portas = [mundo(x, z - 5) for x, z in CASAS_ASSALTO]
        self.casa_gps = min(portas, key=lambda p: math.dist(p, (self.px, self.pz)))
        self.avisar('Casa marcada no mapa', 2)

    def passo_casas(self):
        if self.casas_ent is None:
            item = Malha()
            item.caixa(0, 0, 0, .5, .35, .5, (1.0, .8, .1))
            item.fechar()
            marca = fazer_marca()
            self.casas_ent = [dict(pegos=set(), volta=0.0,
                                   marca=Ente(self.camada_feixe, [marca], (1.0, .75, 0.0)),
                                   itens=[Ente(self.camada, [item]) for _ in SAQUES]) for _ in CASAS_ASSALTO]
        gx, gz = grade(self.px, self.pz)
        for (cx, cz), c in zip(CASAS_ASSALTO, self.casas_ent):
            X, Z = mundo(cx, cz)
            perto = math.hypot(X - self.px, Z - self.pz) < 120
            aberta = abs(gx - cx) < 9 and abs(gz - cz) < 8      # perto: mostra o que dá para pegar
            dentro = abs(gx - cx) < 5 and abs(gz - cz) < 4
            if c['volta'] and self.tempo > c['volta']:
                c['pegos'], c['volta'] = set(), 0.0
            c['marca'].mostrar(perto and not dentro and not c['pegos'])
            if perto:
                porta = mundo(cx, cz - 5)
                c['marca'].por(porta[0], .1, porta[1], self.tempo)
            if dentro:
                self.casa_gps = None
            for n, (dx, dz, nome, valor) in enumerate(SAQUES):
                livre = perto and aberta and n not in c['pegos']
                c['itens'][n].mostrar(livre)
                if not livre:
                    continue
                ix, iz = mundo(cx + dx, cz + dz)
                c['itens'][n].por(ix, .9, iz, self.tempo * 2)
                if dentro and not self.veiculo and math.hypot(gx - cx - dx, gz - cz - dz) < 1.2:
                    if not c['pegos']:
                        self.crime(2)                          # o alarme toca
                    c['pegos'].add(n)
                    c['volta'] = self.tempo + 300
                    self.premiar('PEGOU %s' % nome, valor)

    def menu_atividades(self):
        self.abrir_menu('ATIVIDADES', [('Corrida', self.corrida), ('Massacre', self.massacre),
                                       ('Assaltar loja', self.assaltar), ('Destruição', self.iniciar_destruicao),
                                       ('Pescar', self.pescar), ('Exportar carro', self.exportar),
                                       ('Garagem', self.menu_garagem), ('Banco', self.menu_banco),
                                       ('Casas para assaltar', self.marcar_casa)])

    # ---- corrida e massacre usam o sistema de missões (feixe e minimapa)
    def comecar(self, titulo, premio, etapas):
        self.fim_missao(0)
        self.servico = None
        self.titulo, self.premio, self.etapas = titulo, premio, etapas
        self.iniciar_etapa()

    def corrida(self):
        if not self.veiculo or self.veiculo.tipo in ('heli', 'aviao', 'barco'):
            self.avisar('Entre num carro ou moto primeiro', 2)
            return
        pontos = [self.ponto_rua(60, 220) for _ in range(5)]
        trajeto = [(self.px, self.pz)] + pontos
        prazo = 20 + int(sum(math.dist(a, b) for a, b in zip(trajeto, trajeto[1:])) / 11)
        self.comecar('CORRIDA', 800, [self.etapa('Corrida: ponto %d de 5' % (k + 1), p, 8, 'veiculo',
                                                 None if k else prazo, mantem=True) for k, p in enumerate(pontos)])
        self.avisar('VALENDO! %d segundos' % prazo, 3)

    def massacre(self):
        e = self.etapa('Massacre: derrote 8 da gangue', self.ponto_rua(20, 60), tempo=90, mantem=True,
                       tipo='derrotar')
        e['quantos'], e['bando'] = 8, random.choice(list(GANGUES))
        self.comecar('MASSACRE', 1200, [e])

    # ---- garagem e exportação
    def carro_guardavel(self):
        v = self.veiculo
        if v and v is not self.meu_carro and v.tipo not in ('heli', 'aviao', 'barco', 'policia'):
            return v
        return None

    def sumir(self, v):
        self.descer(forcado=True)
        v.hp, v.fogo = 100.0, 0.0
        if v.temp:
            self.remover_veiculo(v)
        elif v.casa:
            v.x, v.z, v.yaw = v.casa
        else:                                   # volta para o trânsito, longe daqui
            v.modo = 'ia'
            self.renascer(v, 90, 180)

    def perto_de(self, loja, raio=14):
        return any(t == loja and math.dist(p, (self.px, self.pz)) < raio for t, p, _, _ in self.lojas)

    def menu_garagem(self):
        if not self.perto_de('casa'):
            self.avisar('A garagem fica na SUA CASA', 2)
            return
        v = self.carro_guardavel()
        if v:
            if len(self.garagem) >= 6:
                self.avisar('Garagem cheia', 2)
                return
            self.garagem = list(self.garagem) + [dict(tipo=v.tipo, cor=list(v.cor), turbo=v.turbo,
                                                      blindado=v.blindado, hidraulica=v.hidraulica, nitro=v.nitro)]
            self.sumir(v)
            self.salvar()
            self.avisar('Veículo guardado', 2)
        elif self.veiculo:
            self.avisar('Esse veículo não pode ser guardado', 2)
        elif not self.garagem:
            self.avisar('Garagem vazia. Chegue aqui com um veículo.', 3)
        else:
            self.abrir_menu('GARAGEM', [(d['tipo'].upper(), lambda k=k: self.retirar(k))
                                        for k, d in enumerate(self.garagem)])

    def retirar(self, k):
        lista = list(self.garagem)
        d = lista.pop(k)
        self.garagem = lista
        gx, gz = grade(self.px, self.pz)
        v = self.parar(d['tipo'], tuple(d['cor']), gx, round(gz / B) * B + 2.9, 1, 0)
        v.temp = True
        for nome in ('turbo', 'blindado', 'hidraulica', 'nitro'):
            setattr(v, nome, d[nome])
        self.salvar()
        self.avisar('Seu veículo está na rua', 2)

    def exportar(self):
        v = self.carro_guardavel()
        if self.pedido is None:
            tipos = sorted({o.tipo for o in self.veiculos
                            if o is not self.meu_carro and o.tipo not in ('heli', 'aviao', 'barco', 'policia')})
            self.pedido = random.choice(tipos)
            v = None                            # primeiro avisa o pedido
        if v and v.tipo == self.pedido and self.perto_de('oficina'):
            valor = 400 + int(v.hp * 6)
            self.sumir(v)
            self.pedido = None
            self.premiar('EXPORTADO!', valor)
        else:
            self.avisar('Pedido: %s\nLeve até a OFICINA e escolha Exportar' % self.pedido.upper(), 5)

    # ---- banco: o dinheiro depositado não se perde
    def menu_banco(self):
        def depositar():
            self.banco, self.dinheiro = self.banco + self.dinheiro, 0
            self.salvar()

        def sacar():
            self.dinheiro, self.banco = self.dinheiro + self.banco, 0
            self.salvar()

        self.abrir_menu('BANCO: R$ %d' % self.banco, [('Depositar tudo', depositar), ('Sacar tudo', sacar)])

    def voltar_em(self, loja, texto, custo):
        perda = self.dinheiro // 2
        self.dinheiro -= perda
        super().voltar_em(loja, texto, custo)
        if perda:
            self.avisar('%s\nPerdeu R$ %d que estava na mão' % (texto, perda), 4)

    def dados_conteudo(self):
        return dict(super().dados_conteudo(), banco=self.banco, garagem=list(self.garagem))

    def carregar_conteudo(self, d):
        super().carregar_conteudo(d)
        self.banco, self.garagem = int(d.get('banco', 0)), list(d.get('garagem', []))

    # ---- pesca na beira do mar
    def pescar(self):
        gx, gz = grade(self.px, self.pz)
        if self.veiculo or max(abs(gx), abs(gz)) < LIM + RUA - 8 or em_agua(gx, gz):
            self.avisar('Fique a pé na beira do mar', 2)
            return
        self.pesca = (self.tempo + random.uniform(3, 7), self.px, self.pz)
        self.avisar('Pescando... fique parado', 3)

    def passo_pesca(self):
        if not self.pesca:
            return
        fim, x, z = self.pesca
        if self.veiculo or math.hypot(self.px - x, self.pz - z) > 1:
            self.pesca = None
            self.avisar('A linha soltou', 2)
        elif self.tempo >= fim:
            self.pesca = None
            self.premiar(*random.choice([('Sardinha', 20), ('Robalo', 80), ('Atum!', 250), ('Bota velha', 0)]))

    def assaltar(self):
        if self.loja_perto() not in ('armas', 'roupas', 'lanches', 'pizzaria', 'barbeiro'):
            self.avisar('Chegue a pé na porta de uma loja', 2)
        elif self.arma == 'soco':
            self.avisar('Pegue uma arma primeiro', 2)
        elif self.tempo < self.assalto_livre:
            self.avisar('O caixa ainda está vazio', 2)
        else:
            self.assalto_livre = self.tempo + 120
            self.premiar('ASSALTO!', random.randint(200, 800))
            self.crime(3)

    """Fome, apostas, tatuagem e dinheiro largado por pedestres."""
    fome = 0.0

    def passo_conteudo(self, dt):
        super().passo_conteudo(dt)
        self.passo_manobras(dt)
        self.passo_radar()
        self.passo_tirou_tinta()
        self.passo_pesca()
        self.passo_casas()
        antes = self.fome
        self.fome = min(100.0, self.fome + dt * .2)          # enche em ~8 min
        if antes < 75 <= self.fome:
            self.avisar('Você está com fome. Procure uma lanchonete.', 3)
        if self.fome >= 100 and self.vida > 15:
            self.vida = max(15.0, self.vida - dt)

    def derrubar(self, p):
        if p.estado != 'caido':
            valor = random.randint(5, 40)
            self.dinheiro += valor
            self.avisar('+R$ %d' % valor, 1)
        super().derrubar(p)

    def apostar(self, valor):
        if self.dinheiro < valor:
            self.avisar('Dinheiro insuficiente', 2)
            return
        ganhou = random.random() < .45
        self.dinheiro += valor if ganhou else -valor
        self.avisar(('Ganhou R$ %d!' if ganhou else 'Perdeu R$ %d') % valor, 2)

    def tatuar(self):
        if self.dinheiro < 200:
            self.avisar('Dinheiro insuficiente', 2)
            return
        self.dinheiro -= 200
        self.mudar_estat(respeito=3)
        self.avisar('Tatuagem nova: +respeito', 2)

    def menu_loja_extra(self, tipo, op):
        super().menu_loja_extra(tipo, op)
        if tipo in ('lanches', 'pizzaria'):
            def matar_fome(f):
                def fazer():
                    antes = self.dinheiro
                    f()
                    if self.dinheiro < antes:
                        self.fome = 0.0
                return fazer
            op[:2] = [(t, matar_fome(f)) for t, f in op[:2]]
            op.append(('Apostar R$ 100 no caça-níquel', lambda: self.apostar(100)))
        elif tipo == 'barbeiro':
            op.append(('Tatuagem (R$ 200)', self.tatuar))


NIVEIS = [('ALTO', .65), ('MÉDIO', .55), ('BAIXO', .45), ('FUDIDO', .4)]


class Menus:
    """Menu inicial e configurações de gráficos."""

    def aplicar_graficos(self, nivel, gravar=True):
        self.qual, self.escala = nivel, NIVEIS[nivel][1]
        for rc in (self.rc, self.rc2, self.rc3, self.pos_fx):
            rc['qual'] = float(nivel)
        self.passadas.clear()
        if nivel < 2:
            self.passadas.add(self.sfbo)
        if nivel < 2:
            self.passadas.add(self.refl)
        if nivel == 1:
            self.rc2['qual'] = 2.0                # o reflexo usa o desenho simples
        self.ultimo_tam = (0, 0)                  # refaz o tamanho das imagens
        self.passadas.add(self.fbo)
        self.passadas.add(self.pos_fx)
        self.sombra_em = None
        if gravar:
            try:
                with open(os.path.join(self.pasta, 'cidade_config.json'), 'w') as f:
                    json.dump({'graficos': nivel}, f)
            except OSError:
                self.avisar('Não consegui salvar a configuração', 2)

    def ler_graficos(self):
        try:
            with open(os.path.join(self.pasta, 'cidade_config.json')) as f:
                return max(0, min(3, int(json.load(f)['graficos'])))
        except (OSError, ValueError, KeyError, TypeError):
            return 0

    orbitando = False

    def tela_cheia(self, titulo, opcoes):
        """Menu de tela cheia: a cidade ao vivo ao fundo e as opções à esquerda."""
        self.fechar_menu()
        w, h = Window.size
        margem = lambda w, h: (w * .07, h * .08, w * .56, h * .09)
        caixa = BoxLayout(orientation='vertical', size=(w, h), pos=(0, 0), spacing=h * .006, padding=margem(w, h))
        caixa.cheio = True
        sombra = Texture.create(size=(64, 1), colorfmt='rgba')     # escuro à esquerda, sumindo à direita
        sombra.blit_buffer(bytes(c for k in range(64) for c in (4, 6, 10, int(238 * (1 - (k / 63) ** 1.6)))),
                           colorfmt='rgba', bufferfmt='ubyte')
        fundo = RenderContext(use_parent_projection=True, use_parent_modelview=True)   # a mesma imagem do jogo
        fundo.shader.fs = POS
        with fundo:
            Color(1, 1, 1, 1)
            imagem = Rectangle(texture=self.fbo.texture, size=(w, h))
        caixa.canvas.before.add(fundo)
        with caixa.canvas.before:
            Color(1, 1, 1, 1)
            veu = Rectangle(texture=sombra, size=(w * .8, h))
            Color(0, 0, 0, 1)
            barra_baixo = Rectangle(size=(w, h * .045))
            barra_cima = Rectangle(pos=(0, h * .955), size=(w, h * .045))
        caixa.fundo, caixa.imagem = fundo, imagem

        def ajustar(_, tam):
            w, h = tam
            imagem.size, veu.size = (w, h), (w * .8, h)
            barra_baixo.size = barra_cima.size = (w, h * .045)
            barra_cima.pos = (0, h * .955)
            caixa.padding = margem(w, h)

        def linha(item, altura):
            item.size_hint_y, item.height = None, altura
            item.halign, item.valign = 'left', 'middle'
            item.bind(size=lambda i, tam: setattr(i, 'text_size', tam))
            caixa.add_widget(item)
            return item

        caixa.bind(size=ajustar)
        linha(Label(text=titulo, bold=True, font_size=min(h * .13, w * .068, w * .53 / len(titulo))), h * .17)
        risco = Widget(size_hint_y=None, height=h * .012)
        with risco.canvas:
            Color(1, .68, .12, 1)
            traco = Rectangle(size=(w * .07, h * .008))
        risco.bind(pos=lambda i, p: setattr(traco, 'pos', p))
        caixa.add_widget(risco)
        if titulo == 'CIDADE 3D':
            linha(Label(text='Na rua, ninguém te deve nada.', font_size=h * .034, color=(.78, .8, .84, 1)), h * .07)
        caixa.add_widget(Widget())                                  # empurra os botões para baixo
        botoes = []
        for texto, fn in opcoes:
            botao = linha(Button(text=texto, font_size=h * .042, bold=True, background_normal='',
                                 background_down='', background_color=(0, 0, 0, 0),
                                 color=(.92, .93, .95, 1)), h * .088)
            with botao.canvas.after:
                Color(1, 1, 1, .16)
                fio = Rectangle()
                marca = Color(1, .68, .12, 0)
                pino = Rectangle()

            def arrumar(b, _, fio=fio, pino=pino):
                fio.pos, fio.size = b.pos, (b.width, 1)
                pino.pos, pino.size = (b.x - w * .018, b.y + b.height * .2), (w * .006, b.height * .6)

            def tocado(b, estado, marca=marca):
                apertado = estado == 'down'
                marca.a = 1 if apertado else 0
                b.color = (1, .76, .25, 1) if apertado else (.92, .93, .95, 1)

            botao.bind(pos=arrumar, size=arrumar, state=tocado)
            botao.bind(on_release=lambda _, fn=fn: self.escolher(fn))
            botoes.append(botao)
        self.botoes_menu = botoes
        self.painel = caixa
        self.toques.clear()
        self.add_widget(caixa)

    def camera_menu(self, w, h):
        """Câmera baixa que balança devagar em volta do carro enquanto o menu está aberto."""
        self.orbitando = True
        c = self.meu_carro
        perto = math.hypot(c.x - self.px, c.z - self.pz) < 12
        x, z = (c.x, c.z) if perto else (self.px, self.pz)
        if perto:
            c.ente.mostrar(True)
            c.ente.por(c.x, c.y, c.z, c.yaw, c.inclina)
        previa = getattr(self.painel, 'previa', False)
        if previa or not self.veiculo:
            self.eu.mostrar(True)
            self.desenhar_eu()
        else:
            self.eu.mostrar(False)
        if previa:
            if self.veiculo:
                self.veiculo.ente.mostrar(False)
            x, z, longe, lado, alto, arfa = self.px, self.pz, 3.2, .85, 1.35, .12
            yaw = self.pyaw + math.pi + .25 * math.sin(self.tempo * .6)
        else:
            longe, lado, alto, arfa = 7.0, 2.0, 1.9, .1
            yaw = c.yaw - 2.35 + .22 * math.sin(self.tempo * .15)
        fx, fz = math.sin(yaw), math.cos(yaw)
        camx, camz = x - fx * longe - fz * lado, z - fz * longe + fx * lado
        camy = chao_mundo(x, z) + alto
        self.cam_extra = yaw - self.cam_yaw
        self.t_vis -= 1 / 30
        if self.t_vis <= 0:
            self.t_vis = .2
            self.atualizar_vistas(camx, camz)
        if self.qual < 2:
            self.atualizar_sombras()
        for rc in (self.rc, self.rc2):
            rc['casaLuz'] = [0.0, 0.0, 0.0, 0.0]
            rc['vs_chuva'] = float(self.chuva)
            rc['cam'] = rc['olho'] = [float(camx), float(camy), float(camz)]
            rc['rot'] = [math.cos(yaw), math.sin(yaw)]
            rc['incl'] = [math.cos(arfa), math.sin(arfa)]
            rc['asp'] = float(w / h)
            rc['tempo'] = rc['fs_tempo'] = float(self.tempo % 100)
            rc['farolOn'] = 0.0
        self.pos_fx['solPos'] = [.5, 2.0]
        self.pos_fx['solForca'] = 0.0
        self.pos_fx['incl'] = [math.cos(arfa), math.sin(arfa)]
        self.pos_fx['giro'] = [fz, fx]
        self.pos_fx['prop'] = float(w / h)
        self.pos_fx['relogio'] = float(self.tempo % 600)
        fundo = self.painel.fundo
        for nome in ('solCeu', 'noite', 'chuva', 'dourado', 'horizonte', 'qual', 'solPos', 'solForca',
                     'incl', 'giro', 'prop', 'relogio'):
            fundo[nome] = self.pos_fx[nome]
        self.painel.imagem.texture = self.fbo.texture
        if self.qual < 2:
            self.refl.ask_update()

    cena = fila_cena = None

    def abertura(self):
        self.fila_cena = ((4, 0.0, 1.2, 45, 30, 28, 16, 'CIDADE 3D'),
                          (4, 2.0, 3.1, 14, 9, 3.5, 2.5, 'Na rua, ninguém te deve nada.'),
                          (3.5, 3.1, 6.28, 8, 8, 2.2, 3.4, 'Sua história começa agora.'))

    def iniciar_cena(self, planos):    # plano: segundos, giro, distância e altura (início e fim), legenda
        w, h = Window.size
        tela = Button(size=(w, h), pos=(0, 0), background_normal='', background_down='',
                      background_color=(0, 0, 0, 0), font_size=h * .042, halign='center', valign='bottom',
                      text_size=(w * .9, h * .98))
        with tela.canvas.before:
            Color(0, 0, 0, 1)
            Rectangle(pos=(0, 0), size=(w, h * .13))
            Rectangle(pos=(0, h * .87), size=(w, h * .13))
        tela.bind(on_release=lambda *_: self.fim_cena())
        self.cena, self.cena_t = planos, self.tempo
        self.painel, self.botoes_menu = tela, [tela]
        self.toques.clear()
        self.add_widget(tela)

    def fim_cena(self):
        self.cena, self.cam_extra = None, 0.0
        self.fechar_menu()

    def quadro_cena(self):
        t = self.tempo - self.cena_t
        for dur, a0, a1, d0, d1, h0, h1, texto in self.cena:
            if t < dur:
                k = t / dur
                k = k * k * (3 - 2 * k)
                a, d, h = self.cam_yaw + a0 + (a1 - a0) * k, d0 + (d1 - d0) * k, h0 + (h1 - h0) * k
                if self.painel:
                    self.painel.text = texto + '\ntoque para pular'
                self.cam_extra, self.t_vis = a - self.cam_yaw, 0
                base = chao_mundo(self.px, self.pz) + max(0, self.veiculo.y if self.veiculo else self.py)
                return (self.px - math.sin(a) * d, base + h, self.pz - math.cos(a) * d, a,
                        math.atan2(h - 1.2, d))
            t -= dur
        self.fim_cena()

    def menu_inicial(self):
        self.tela_cheia('CIDADE 3D', [('JOGAR', self.abertura), ('MULTIPLAYER', lambda: self.menu_amigos(True)), ('CONFIGURAÇÕES', lambda: self.menu_config(True))])

    def menu_config(self, do_inicio=False):
        def escolher_nivel(n):
            self.aplicar_graficos(n)
            self.menu_config(do_inicio)

        op = [(('> %s <' if n == self.qual else '%s') % nome, lambda n=n: escolher_nivel(n))
              for n, (nome, _) in enumerate(NIVEIS)]
        op.append(('VOLTAR', self.menu_inicial if do_inicio else self.menu_principal))
        self.tela_cheia('GRÁFICOS', op)


for _k, (_n, _x, _z) in ESTACOES.items():
    LOJAS[_k], COR_LOJA[_k], TITULO_LOJA[_k] = (_x, _z, False), (.2, .5, 1), 'METRÔ ' + _n


class Metro:
    def usar_loja(self):
        tipo = self.loja_perto()
        if tipo not in ESTACOES:
            return super().usar_loja()
        if self.procurado:
            self.avisar('Fechado: a polícia está atrás de você!', 2)
            return

        def viajar(x, z):
            def ir():
                self.px, self.pz = mundo(x, z)
                self.py, self.vy = .14, 0.0
            return lambda: self.pagar(10, ir, 'Você chegou')

        self.abrir_menu(TITULO_LOJA[tipo], [('%s - R$ 10' % n, viajar(x, z))
                                            for k, (n, x, z) in ESTACOES.items() if k != tipo])


# ---------------------------------------------------------------- multiplayer
SERVIDOR = ('broker.hivemq.com', 1883)      # servidor MQTT público e gratuito


def _pacote(tipo, corpo):
    n, tam = len(corpo), bytearray()
    while True:
        n, b = n // 128, n % 128
        tam.append(b | (128 if n else 0))
        if not n:
            return bytes([tipo]) + bytes(tam) + corpo


def _texto(t):
    b = t.encode('utf-8')
    return struct.pack('>H', len(b)) + b


class Rede:
    """Cliente MQTT mínimo numa linha de execução separada (não trava o jogo)."""

    def __init__(self, sala):
        self.id = '%08x' % random.SystemRandom().getrandbits(32)
        self.base = 'cidadedavida-v1/%s/' % sala
        self.saida, self.voz, self.amigos, self.vozes = None, None, {}, []
        self.ligado, self.online = True, False
        threading.Thread(target=self.rodar, daemon=True).start()

    def rodar(self):
        while self.ligado:
            try:
                with socket.create_connection(SERVIDOR, timeout=8) as s:
                    s.sendall(_pacote(0x10, _texto('MQTT') + b'\x04\x02\x00\x3c' + _texto('cv' + self.id)))
                    s.sendall(_pacote(0x82, b'\x00\x01' + _texto(self.base + '+') + b'\x00'))
                    self.online, buf = True, b''
                    while self.ligado:
                        msg, self.saida = self.saida, None
                        if msg:
                            s.sendall(_pacote(0x30, _texto(self.base + self.id) + msg))
                        msg, self.voz = self.voz, None
                        if msg:
                            s.sendall(_pacote(0x30, _texto(self.base + self.id) + msg))
                        if select.select([s], [], [], .03)[0]:
                            dados = s.recv(4096)
                            if not dados:
                                break
                            buf = self.ler(buf + dados)
            except (OSError, ValueError):
                pass
            self.online = False
            if self.ligado:
                threading.Event().wait(2)          # tenta de novo

    def ler(self, buf):
        while len(buf) >= 2:
            n, k, i = 0, 0, 1
            while True:
                if i >= len(buf):
                    return buf
                n += (buf[i] & 127) << k
                k, i = k + 7, i + 1
                if buf[i - 1] < 128:
                    break
                if k > 21:
                    raise ValueError('pacote inválido')
            if n > 70000:
                raise ValueError('pacote grande demais')
            if len(buf) < i + n:
                return buf
            if buf[0] >> 4 == 3:
                self.receber(buf[i:i + n])
            buf = buf[i + n:]
        return buf

    def receber(self, corpo):
        try:
            t = struct.unpack('>H', corpo[:2])[0]
            quem = corpo[2:2 + t].decode().rsplit('/', 1)[-1]
            if quem == self.id or (quem not in self.amigos and len(self.amigos) >= 7):
                return
            if corpo[2 + t:3 + t] == b'V':
                if quem in self.amigos and len(self.vozes) < 4 and len(corpo) - t <= 48003:
                    self.vozes.append((quem, corpo[3 + t:]))
                return
            d = json.loads(corpo[2 + t:].decode())
            nums = [float(a) for a in d['p']]          # x y z yaw inclina anim arfa v
            if len(nums) != 8 or not all(math.isfinite(a) and abs(a) < 5000 for a in nums):
                return
            cor = tuple(max(0.0, min(1.0, float(a))) for a in d['c'])[:3]
            if len(cor) == 3:
                self.amigos[quem] = (str(d['n'])[:12], str(d['t'])[:12], cor, nums, bool(d['r']), Clock.get_time(), tuple(ler_visual(d['a'])))
        except (ValueError, KeyError, TypeError, struct.error):
            pass


CALCAS = [(.05, .1, .28), (.06, .06, .08), (.4, .34, .22), (.3, .3, .32), (.35, .05, .05)]
OPCOES_VISUAL = (('PELE', range(len(PELES))), ('CAMISA', range(len(CAMISAS))), ('CALÇA', range(len(CALCAS))),
                 ('CABELO', range(4)), ('COR DO CABELO', range(3)))
_MODELOS_VISUAL = {}


def ler_visual(v):
    """Confere o que veio da rede ou do arquivo: cinco índices válidos."""
    tam = (len(PELES), len(CAMISAS), len(CALCAS), len(CABELOS), len(TONS))
    if len(v) != 5:
        raise ValueError('visual inválido')
    return [int(n) % t for n, t in zip(v, tam)]


def modelo_visual(v, arma=None):
    chave = (tuple(v), arma)
    if chave not in _MODELOS_VISUAL:
        p, c, k, e, t = v
        _MODELOS_VISUAL[chave] = boneco(PELES[p], CALCAS[k], TONS[t][1], CABELOS[e][1], 2, camisa=CAMISAS[c],
                                        sapato=(.8, .8, .8), mira=arma)
    return _MODELOS_VISUAL[chave]


def piloto_visual(v):
    chave = ('moto', tuple(v))
    if chave not in _MODELOS_VISUAL:
        _MODELOS_VISUAL[chave] = piloto(PELES[v[0]], CALCAS[v[2]], CAMISAS[v[1]], (.85, .08, .06), 2)
    return _MODELOS_VISUAL[chave]


def _mulaw(x):
    sinal = 128 if x < 0 else 0
    x = min(abs(x), 32635) + 132
    e = x.bit_length() - 8
    return ~(sinal | e << 4 | (x >> (e + 3)) & 15) & 255


def _unmulaw(b):
    b = ~b & 255
    x = ((((b & 15) << 3) + 132) << ((b >> 4) & 7)) - 132
    return -x if b & 128 else x


def pedir_microfone():
    try:
        from android.permissions import request_permissions, Permission
        request_permissions([Permission.RECORD_AUDIO])
    except Exception:           # computador ou Pydroid: segue sem pedir
        traceback.print_exc()


def gravar_microfone(continua):
    """PCM 16 bits, mono, 8 kHz. Android usa jnius; computador usa sounddevice."""
    pedacos = []
    try:
        from jnius import autoclass, detach
    except ImportError:
        import sounddevice
        with sounddevice.RawInputStream(samplerate=8000, channels=1, dtype='int16') as mic:
            while continua() and len(pedacos) < 60:
                pedacos.append(bytes(mic.read(800)[0]))
        return b''.join(pedacos)
    try:
        AudioRecord = autoclass('android.media.AudioRecord')
        mic = AudioRecord(1, 8000, 16, 2, max(AudioRecord.getMinBufferSize(8000, 16, 2), 6400))
        if mic.getState() != 1:
            mic.release()
            raise OSError('microfone não abriu')
        try:
            mic.startRecording()
            buf = bytearray(1600)
            while continua() and len(pedacos) < 60:
                n = mic.read(buf, 0, len(buf))
                if n <= 0:
                    break
                pedacos.append(bytes(buf[:n]))
            mic.stop()
        finally:
            mic.release()
        return b''.join(pedacos)
    finally:
        detach()


class Amigos:
    rede, nome_eu, t_rede = None, 'Jogador', 0.0

    visual, gravando = None, False

    def carregar_visual(self):
        if self.visual is not None:
            return
        self.visual = [0, 1, 0, 3, 0]           # pele, camisa, calça, cabelo, cor do cabelo
        try:
            with open(os.path.join(self.pasta, 'cidade_visual.json')) as f:
                d = json.load(f)
            self.visual, self.nome_eu = ler_visual(d['v']), str(d['n'])[:12]
        except (OSError, ValueError, KeyError, TypeError):
            pass

    def salvar_visual(self):
        try:
            with open(os.path.join(self.pasta, 'cidade_visual.json'), 'w') as f:
                json.dump({'v': self.visual, 'n': self.nome_eu}, f)
        except OSError:
            self.avisar('Não consegui salvar o personagem', 2)

    def visual_mp(self):
        return tuple(self.visual) if self.rede or getattr(self.painel, 'previa', False) else None

    def menu_amigos(self, do_inicio=False):
        self.carregar_visual()
        Window.softinput_mode = 'below_target'

        def entrar():
            codigo = ''.join(c for c in sala.text.lower() if c.isalnum())[:24]
            self.nome_eu = nome.text.strip()[:12] or 'Jogador'
            if len(codigo) < 4:
                self.avisar('O código da sala precisa de 4 letras ou mais', 3)
                self.menu_amigos(do_inicio)
                return
            self.sair_sala()
            self.rede, self.amigos_ent = Rede(codigo), {}
            self.salvar_visual()
            pedir_microfone()
            self.avisar('Entrando na sala ' + codigo, 3)

        def personalizar():
            self.nome_eu = nome.text.strip()[:12] or 'Jogador'
            self.menu_personagem(do_inicio)

        def sair():
            self.sair_sala()
            self.menu_amigos(do_inicio)

        opcoes = [('ENTRAR NA SALA', entrar), ('PERSONALIZAR PERSONAGEM', personalizar)]
        if self.rede:
            opcoes.append(('SAIR DA SALA', sair))
        opcoes.append(('VOLTAR', self.menu_inicial if do_inicio else None))
        self.tela_cheia('MULTIPLAYER', opcoes)
        h = Window.height
        campos = []
        for texto, dica in ((self.nome_eu, 'Seu nome'), ('', 'Código da sala (igual para todos)')):
            c = TextInput(text=texto, hint_text=dica, multiline=False, font_size=h * .034,
                          size_hint_y=None, height=h * .082)
            self.painel.add_widget(c, index=len(opcoes))
            campos.append(c)
        nome, sala = campos

    def menu_personagem(self, do_inicio):
        def trocar(k):
            self.visual[k] = (self.visual[k] + 1) % len(OPCOES_VISUAL[k][1])
            self.salvar_visual()
            self.menu_personagem(do_inicio)

        opcoes = []
        for k, (rotulo, lista) in enumerate(OPCOES_VISUAL):
            n = self.visual[k]
            valor = CABELOS[n][0] if k == 3 else '%d de %d' % (n + 1, len(lista))
            opcoes.append(('%s: %s' % (rotulo, valor), lambda k=k: trocar(k)))
        opcoes.append(('PRONTO', lambda: self.menu_amigos(do_inicio)))
        self.tela_cheia('PERSONAGEM', opcoes)
        caixa = self.painel                       # prévia das cores escolhidas
        w, h = Window.size
        caixa.previa = True                       # mostra o boneco 3D em vez do carro

    def sair_sala(self):
        if self.rede:
            self.rede.ligado = False
            self.rede = None
            for q in list(self.amigos_ent):
                self.tirar_amigo(q)

    def tirar_amigo(self, q):
        a = self.amigos_ent.pop(q)
        a.ente.mostrar(False)
        a.piloto.mostrar(False)
        self.canvas.after.remove(a.marca)

    def rede_passo(self, dt):
        r = self.rede
        if not r:
            return
        falando = bool(not self.painel and self.apertado('falar', ord('v')))
        if falando and not self.gravando:
            self.gravando = True
            threading.Thread(target=self.gravar_voz, args=(r,), daemon=True).start()
        elif not falando:
            self.gravando = False
        while r.vozes:
            self.tocar_voz(*r.vozes.pop(0))
        self.t_rede -= dt
        if self.t_rede <= 0:
            self.t_rede = .1                       # 10 atualizações por segundo
            v = self.veiculo
            if v:
                tipo, cor = v.tipo, v.cor
                p = (v.x, v.y, v.z, v.yaw, v.inclina, 0, 0, v.v)
            else:
                tipo, cor = 'pe', (1, 1, 1)
                x, y, z = self.eu.t.xyz
                p = (x, y, z, math.radians(self.eu.r.angle), 0, self.eu.c.a, self.eu.p.angle, 0)
            r.saida = json.dumps({'a': self.visual,
                                  'n': self.nome_eu, 't': tipo, 'c': cor[:3], 'r': bool(v and (v.rolo or v.vrolo)),
                                  'p': [round(float(a), 3) for a in p]}).encode()
        agora = Clock.get_time()
        for q, (nome, tipo, cor, p, tombado, quando, visual) in list(r.amigos.items()):
            if agora - quando > 6 or (tipo != 'pe' and (tipo not in self.modelos or tipo == 'gente')):
                r.amigos.pop(q, None)
                if q in self.amigos_ent:
                    self.tirar_amigo(q)
                continue
            a = self.amigos_ent.get(q)
            if a and (a.tipo != tipo or a.visual != visual):
                self.tirar_amigo(q)
                a = None
            if not a:
                a = self.amigos_ent[q] = Amigo(self, tipo, cor, p, visual)
            a.nome = nome
            x, y, z, yaw, incl, anim, arfa, vel = p
            idade = min(.5, agora - quando)          # adivinha onde ele está agora
            k = min(1.0, 10 * dt)
            a.x += (x + math.sin(yaw) * vel * idade - a.x) * k
            a.z += (z + math.cos(yaw) * vel * idade - a.z) * k
            a.y += (y - a.y) * k
            a.yaw += dif_ang(yaw, a.yaw) * k
            a.v = vel
            if (tipo != 'pe' and abs(vel) > 4 and not self.veiculo and not self.salto
                    and math.hypot(a.x - self.px, a.z - self.pz) < 2.0):
                self.atropelado(a.x, a.z, vel)
            perto = math.hypot(a.x - self.px, a.z - self.pz) < 200
            a.ente.mostrar(perto)
            a.piloto.mostrar(perto and tipo in ('moto', 'bike', 'barco'))
            if tipo == 'pe':
                a.ente.por(a.x, 0, a.z, a.yaw, 0, anim)
                a.ente.t.xyz = (a.x, a.y, a.z)
                a.ente.p.angle = arfa
            else:
                a.ente.tomba = tombado
                a.ente.por(a.x, a.y, a.z, a.yaw, incl)
                if a.piloto.visivel:
                    a.piloto.por(a.x, a.y, a.z, a.yaw, incl)
            w, h = Window.size                        # bolinha azul no minimapa
            lado, tam = h * .3, h * .026
            escala = lado / 2 / 130.0
            dx = max(-lado / 2, min(lado / 2, (a.x - self.px) * escala))
            dz = max(-lado / 2, min(lado / 2, (a.z - self.pz) * escala))
            a.ponto.pos = (-999, -999) if self.painel or self.mapa_aberto or self.cena else (
                w - lado / 2 - h * .025 + dx - tam / 2, h - lado / 2 - h * .025 + dz - tam / 2)
            a.ponto.size = (tam, tam)

    atropelado_ate = 0.0

    def atropelado(self, x, z, vel):
        if self.tempo < self.atropelado_ate:
            return
        self.atropelado_ate = self.tempo + 1.2
        self.sons.tocar('soco', 1.0)
        dx, dz = self.px - x, self.pz - z
        d = math.hypot(dx, dz) or 1
        nx, nz = self.px + dx / d * 2.0, self.pz + dz / d * 2.0
        if not self.cidade.bate(*grade(nx, nz), .4):
            self.px, self.pz = nx, nz
        self.ferir(min(60.0, abs(vel) * 3))

    def gravar_voz(self, rede):
        """Walkie-talkie: grava enquanto FALAR está apertado (até 6 s) e envia."""
        try:
            pcm = gravar_microfone(lambda: self.gravando and rede.ligado)
            if len(pcm) > 3200:
                rede.voz = b'V' + bytes(map(_mulaw, array('h', pcm[:96000])))
        except Exception:                       # sem microfone ou sem permissão
            traceback.print_exc()
            Clock.schedule_once(lambda dt: self.avisar('Microfone indisponível neste aparelho', 3))

    def tocar_voz(self, quem, dados):
        self.n_voz = (getattr(self, 'n_voz', 0) + 1) % 4
        caminho = os.path.join(self.pasta, 'cidade_voz%d.wav' % self.n_voz)
        try:
            with wave.open(caminho, 'wb') as f:
                f.setnchannels(1)
                f.setsampwidth(2)
                f.setframerate(8000)
                f.writeframes(array('h', map(_unmulaw, dados)).tobytes())
            self.som_voz = SoundLoader.load(caminho)
            if self.som_voz:
                self.som_voz.play()
                nome = self.amigos_ent[quem].nome if quem in self.amigos_ent else 'Amigo'
                self.avisar(nome + ' está falando', 2)
        except OSError:
            traceback.print_exc()

    def bater_amigos(self, v, raio):
        if not self.rede:
            return
        for a in self.amigos_ent.values():
            if a.tipo in ('pe', 'heli', 'aviao') or abs(a.y - chao_mundo(a.x, a.z) - v.y) > 3:
                continue
            empurra = separacao(v, a)
            if not empurra:
                continue
            choque = math.hypot(math.sin(v.yaw) * v.v - math.sin(a.yaw) * a.v,
                                math.cos(v.yaw) * v.v - math.cos(a.yaw) * a.v)
            if choque > 18:
                self.capotar(v, random.choice((-1, 1)), choque)
            if choque > 5:
                self.amassar(v, a.x, a.z, choque)
                v.v *= .8
            ex, ez = empurra
            if not self.cidade.bate(*grade(v.x + ex, v.z + ez), raio * .8):
                v.x, v.z = v.x + ex, v.z + ez

    def texto_amigos(self):
        if not self.rede:
            return ''
        if not self.rede.online:
            return '   |   conectando...'
        lista = ['%s %d m' % (a.nome, math.hypot(a.x - self.px, a.z - self.pz)) for a in self.amigos_ent.values()]
        return '   |   ' + (', '.join(lista) or 'esperando amigos')

    # ------------------------------------------------------------ capotagem
    def capotar(self, v, lado, forca):
        if v.moto or v.tipo in ('heli', 'aviao', 'barco') or v.rolo or v.vrolo:
            return False
        v.vrolo = (1 if lado > 0 else -1) * min(10.0, 4 + forca * .18)
        v.vy, v.beira = max(v.vy, 3.0), 0.0
        self.dano_veiculo(v, 12)
        if math.hypot(v.x - self.px, v.z - self.pz) < 40:
            self.sons.tocar('soco', 1.0)
        return True

    def passo_capotagem(self, dt):
        for v in self.veiculos:
            if not v.vrolo:
                continue
            # o peso puxa o carro para a face mais próxima: rodas, lado ou teto
            atrito = 1.0 if abs(v.vrolo) > 3 else 4.0
            v.vrolo += (-9 * math.sin(4 * v.rolo) - atrito * v.vrolo) * dt
            v.rolo += v.vrolo * dt
            face = round(v.rolo / (math.pi / 2))
            if abs(v.vrolo) < .5 and abs(v.rolo - face * math.pi / 2) < .08:
                v.rolo, v.vrolo = (face % 4) * math.pi / 2, 0.0
                v.pode_virar = self.tempo + 1
                if v is self.veiculo and v.rolo:
                    self.avisar('Capotou! Toque em ACELERAR para desvirar', 3)
            v.inclina = v.rolo
            if v is not self.veiculo:
                ex, ez = v.emp
                nx, nz = v.x + ex * dt, v.z + ez * dt
                if not self.cidade.bate(*grade(nx, nz), 1.0):
                    v.x, v.z = nx, nz
                v.emp = (ex * (1 - 2 * dt), ez * (1 - 2 * dt))
                self.fisica_vertical(v, dt)


class Amigo:
    def __init__(self, jogo, tipo, cor, p, visual):
        self.visual = visual
        self.tipo, self.moto = tipo, tipo in ('moto', 'bike')
        self.x, self.y, self.z, self.yaw, self.v, self.nome = p[0], p[1], p[2], p[3], 0.0, ''
        self.ente = Ente(jogo.camada, [modelo_visual(visual) if tipo == 'pe' else jogo.modelos[tipo]], cor)
        self.ente.arfa = tipo not in ('pe', 'heli', 'aviao', 'barco')
        self.ente.alt = 2.6 if tipo in ('caminhao', 'bombeiro', 'ambulancia') else 1.45
        self.piloto = Ente(jogo.camada, [piloto_visual(visual)])
        self.marca = InstructionGroup()
        self.ponto = Ellipse(pos=(-999, -999), size=(1, 1))
        self.marca.add(Color(.2, .6, 1, 1))
        self.marca.add(self.ponto)
        jogo.canvas.after.add(self.marca)


class Jogo(Amigos, Metro, Menus, Novidades, Historia, Conteudo, Extras, Widget):
    def __init__(self, **kw):
        super().__init__(**kw)
        random.seed(8)
        self.cidade = Cidade()
        self.atlas, self.atlas_n, self.atlas_b = gerar_atlas()
        self.atlas_l = gerar_letreiros()
        self.sol, self.noite = SOL, 0.0
        self.modelos = {t: carroceria(t) for t in ('sedan', 'hatch', 'suv', 'picape', 'taxi', 'policia')}
        self.modelos['moto'] = fazer_moto()
        self.modelos['caminhao'] = fazer_caminhao()
        self.modelos.update(bike=fazer_bicicleta(), heli=fazer_heli(), barco=fazer_barco(), aviao=fazer_aviao(),
                            ambulancia=fazer_emergencia('ambulancia'), bombeiro=fazer_emergencia('bombeiro'))
        self.modelos['gente'] = fazer_pedestres()
        self.piloto_ia = piloto(PELES[1], (.07, .08, .12), DA_INSTANCIA, (.08, .08, .1), 0)
        self.piloto_eu = piloto(PELES[0], (.05, .1, .28), (.07, .07, .08), (.85, .08, .06), 2)
        self.eu_modelo = boneco(PELES[0], (.05, .1, .28), (.07, .03, .015), 'bone', 2, camisa=(.08, .08, .09),
                                sapato=(.8, .8, .8))
        self.graficos()

        self.camada.add(Color(1, 1, 1, 1))
        self.eu = Ente(self.camada, [self.eu_modelo])
        self.eu.mostrar(True)
        self.poeira = Ente(self.camada, [fazer_poeira()])
        self.poeira.mostrar(True)

        # posição inicial: na calçada, ao lado do seu carro
        self.px, self.pz = mundo(14, 7.8)
        self.py, self.vy, self.pyaw, self.fase, self.balanco = .14, 0.0, rumo(14, 7.8, 1, 0), 0.0, 0.0
        self.veiculo = None
        self.cam_yaw, self.cam_extra = self.pyaw, 0.0
        self.veiculos = []
        meu = self.parar('sedan', (.85, .03, .02), 18, 3.6, 1, 0)
        self.meu_carro = meu
        self.parar('moto', (.95, .45, .02), 27, 4.4, 1, 0)
        for gx, gz, t in ((34, -4.0, 'hatch'), (-25, 4.0, 'suv'), (64, 30, 'picape'), (-56, -24, 'moto')):
            self.parar(t, random.choice(TINTAS), gx, gz, 0 if gx in (64, -56) else 1, 1 if gx in (64, -56) else 0)
        for k in range(TRANSITO_CARROS + TRANSITO_MOTOS):
            tipo = 'moto' if k >= TRANSITO_CARROS else TIPOS_CARRO[k % len(TIPOS_CARRO)]
            v = Veiculo(self, tipo, random.choice(TINTAS))
            self.veiculos.append(v)
            self.renascer(v, 20, 170)
        self.pedestres = [Pedestre(self) for _ in range(PEDESTRES)]
        for p in self.pedestres:
            self.renascer_pedestre(p, 0, 90)

        # missões
        self.dinheiro, self.n_missao, self.etapas, self.relogio_missao = 0, 0, [], None
        self.espera_missao, self.titulo = 0.5, ''
        self.feixe = Ente(self.camada_feixe, [fazer_feixe()])
        self.passageiro = Ente(self.camada, [self.modelos['gente'][3]], (.95, .9, .1))
        modelo_pacote = fazer_pacote()
        self.pacotes = [Ente(self.camada, [modelo_pacote]) for _ in range(5)]

        self.toques, self.teclas, self.joy = {}, set(), (0.0, 0.0)
        self.criar_hud()
        self.iniciar_conteudo()
        self.iniciar_extras()
        Window.bind(on_key_down=self.tecla, on_key_up=self.solta_tecla)
        self.tempo, self.t_vis, self.ultimo_tam, self.sombra_em = 0.0, 0.0, None, None
        self.t_hud = 0.0
        self.vistas = None
        gx, gz = grade(self.px, self.pz)
        for i in range(int(gx // B) - 2, int(gx // B) + 3):
            for j in range(int(gz // B) - 2, int(gz // B) + 3):
                if -N <= i < N and -N <= j < N:
                    self.cidade.meshes(i, j)
        Clock.schedule_interval(self.passo_seguro, 1 / 30)
        self.aplicar_graficos(self.ler_graficos(), False)
        self.menu_inicial()

    def parar(self, tipo, cor, gx, gz, dx, dz):
        X, Z = mundo(gx, gz)
        v = Veiculo(self, tipo, cor, X, Z, rumo(gx, gz, dx, dz))
        self.veiculos.append(v)
        return v

    # ------------------------------------------------------------ gráficos
    def novo_contexto(self, fbo, limpar):
        rc = RenderContext()
        rc.shader.vs = VS
        rc.shader.fs = FS
        if not rc.shader.success:
            raise RuntimeError('o shader 3D não compilou neste aparelho')
        with fbo:
            ClearColor(*limpar)
            ClearBuffers(clear_depth=True)
            Callback(lambda *a: glEnable(GL_DEPTH_TEST))
        fbo.add(rc)
        with fbo:
            Callback(lambda *a: glDisable(GL_DEPTH_TEST))
        return rc

    def graficos(self):
        self.fbo = Fbo(size=(64, 64), with_depthbuffer=True)
        self.refl = Fbo(size=(64, 64), with_depthbuffer=True)
        self.sfbo = Fbo(size=(1024, 1024), with_depthbuffer=True)
        self.sfbo.texture.mag_filter = self.sfbo.texture.min_filter = 'nearest'
        self.rc = self.novo_contexto(self.fbo, (.4, .44, .55, 0))
        self.rc2 = self.novo_contexto(self.refl, (.45, .45, .55, 1))
        self.rc3 = self.novo_contexto(self.sfbo, (0, 0, 0, 1))
        self.g_main, self.g_refl, self.g_sombra = InstructionGroup(), InstructionGroup(), InstructionGroup()
        self.camada, self.camada_feixe = InstructionGroup(), InstructionGroup()
        self.liga_refl = BindTexture(texture=self.refl.texture, index=1)
        for rc in (self.rc, self.rc2, self.rc3):
            if rc is self.rc:
                rc.add(self.liga_refl)
            if rc is not self.rc3:
                rc.add(BindTexture(texture=self.sfbo.texture, index=2))
            rc.add(BindTexture(texture=self.atlas_n, index=3))
            rc.add(BindTexture(texture=self.atlas_b, index=4))
            rc.add(BindTexture(texture=self.atlas, index=5))
            rc.add(BindTexture(texture=self.atlas_l, index=6))
            rc['atlasL'] = 6
            rc['solCor'], rc['nevCor'] = [2.75, 2.2, 1.65], [.68, .68, .72]
            rc['ambCima'], rc['ambBaixo'] = [.42, .53, .78], [.3, .26, .23]
            rc['noite'] = rc['chuva'] = rc['farolOn'] = rc['fs_tempo'] = rc['vs_chuva'] = 0.0
            rc['casaLuz'] = [0.0, 0.0, 0.0, 0.0]
            for k in range(4):
                rc['onda%d' % k] = [0.0, 0.0, 0.0, 0.0]
            rc['farol'] = [0.0, 0.0, 0.0, 1.0]
            for nome, valor in (('sombraTex', 2), ('atlasN', 3), ('atlasB', 4), ('atlas', 5), ('reflexoTex', 1)):
                rc[nome] = valor
            rc['solDir'] = list(SOL)
            rc['espelho'] = 1.0
            rc['vs_modo'] = rc['fs_modo'] = rc['fs_corte'] = 0.0
            rc['res'] = [64.0, 64.0]
        self.rc2['espelho'] = -1.0
        self.rc2['fs_corte'] = 1.0
        self.rc3['vs_modo'] = self.rc3['fs_modo'] = 1.0
        for rc, g in ((self.rc, self.g_main), (self.rc2, self.g_refl), (self.rc3, self.g_sombra)):
            rc.add(g)
        camada_rastro = InstructionGroup()
        self.rc.add(camada_rastro)
        self.rastros = Rastros(camada_rastro)
        self.rc.add(self.camada)
        ressaca = InstructionGroup()        # translúcida: depois do chão
        for malha in fazer_ressaca():
            ressaca.add(malha)
        self.rc.add(ressaca)
        self.rc.add(self.camada_feixe)      # translúcido: desenhado por último
        self.camada_chuva = InstructionGroup()
        self.rc.add(self.camada_chuva)
        self.malha_chuva, self.chovendo = fazer_chuva(), False
        camada_respingo = InstructionGroup()
        self.rc.add(camada_respingo)
        modelo = fazer_respingo()
        self.respingos = [[Ente(camada_respingo, [modelo]), -9.0] for _ in range(8)]
        self.i_respingo, self.i_onda, self.t_respingo = 0, 0, 0.0
        self.fim_ondas, self.rodas = [0.0] * 4, None
        self.tombados, self.amassados = [], {}
        self.rc2.add(self.camada)
        self.pos_fx = RenderContext(use_parent_projection=True, use_parent_modelview=True)
        self.pos_fx.shader.fs = POS
        if not self.pos_fx.shader.success:
            raise RuntimeError('o shader de pós-processamento não compilou')
        with self.pos_fx:
            Color(1, 1, 1, 1)
            self.tela = Rectangle(texture=self.fbo.texture)
        self.pos_fx['solCeu'] = list(SOL)
        self.pos_fx['noite'] = self.pos_fx['chuva'] = self.pos_fx['dourado'] = 0.0
        self.pos_fx['horizonte'] = [.68, .68, .72]
        self.passadas = InstructionGroup()
        self.canvas.add(self.passadas)

    # ------------------------------------------------------------ interface
    def criar_hud(self):
        # minimapa: as ruas são desenhadas uma vez numa textura
        self.mapa = Fbo(size=(512, 512))

        def m(gx, gz):
            X, Z = mundo(gx, gz)
            return ((X + 450) / 900 * 512, (Z + 450) / 900 * 512)

        with self.mapa:
            ClearColor(.05, .17, .26, 1)
            ClearBuffers()
            for i in range(-N, N):
                for j in range(-N, N):
                    t = tipo_quadra(i, j)
                    Color(*{'parque': (.2, .42, .16), 'praca': (.2, .42, .16), 'oficina': (.9, .45, .05),
                            'pizzaria': (.8, .12, .1), 'posto': (.1, .5, .8), 'industria': (.3, .26, .22),
                            'casas': (.27, .29, .25), 'comercio': (.34, .3, .24), 'centro': (.3, .3, .35),
                            'academia': (.75, .75, .8), 'barbeiro': (.1, .55, .6), 'bombeiros': (.75, .1, .05),
                            'aeroporto': (.12, .12, .14), 'praia': (.88, .76, .48),
                            'estacionamento': (.2, .2, .22), 'quadra': (.7, .35, .2), 'obra': (.55, .45, .2),
                            'armas': (.15, .55, .2), 'roupas': (.65, .2, .65), 'lanches': (.9, .55, .1),
                            'hospital': (.9, .3, .3), 'delegacia': (.15, .25, .75), 'casa': (.1, .7, .65)}[t], 1)
                    x0, z0 = i * B, j * B
                    Quad(points=[c for p in ((x0, z0), (x0 + B, z0), (x0 + B, z0 + B), (x0, z0 + B)) for c in m(*p)])
            Color(.82, .82, .84, 1)
            for a in range(-N, N + 1):
                for b in range(-N, N + 1):
                    for d in ((1, 0), (0, 1)):
                        if tem_rua(a, b, *d):
                            pts = [c for s in range(7) for c in m(a * B + d[0] * s * 10, b * B + d[1] * s * 10)]
                            Line(points=pts, width=2.6)
        self.canvas.add(self.mapa)
        with self.canvas:
            Color(0, 0, 0, .65)
            self.mapa_borda = Rectangle()
            Color(1, 1, 1, .95)
            self.mapa_ret = Rectangle(texture=self.mapa.texture)
            Color(.2, .8, 1, 1)
            self.mapa_carro = Ellipse()
            Color(1, .8, .05, 1)
            self.mapa_alvo = Ellipse()
            Color(1, .15, .1, 1)
            self.mapa_eu = Triangle()
            Color(1, 1, 1, .35)
            self.joy_aro = Line(circle=(0, 0, 1), width=2)
            self.joy_bola = Ellipse()
        nomes = {'esq': '<', 'dir': '>', 'freio': 'FREIO', 'acel': 'ACELERA', 'acao': 'ENTRAR',
                 'correr': 'CORRER', 'pular': 'PULAR', 'atirar': 'SOCO', 'arma': 'ARMA', 'loja': 'ABRIR',
                 'radio': 'RÁDIO', 'subir': 'SUBIR', 'descer': 'DESCER', 'menu': 'MENU', 'nitro': 'NITRO',
                 'hidra': 'PULO', 'tiro': 'ATIRAR', 'mirar': 'MIRAR', 'buzina': 'BUZINA', 'servico': 'SERVIÇO', 'paraquedas': 'PARA\nQUEDAS', 'falar': 'FALAR'}
        self.botoes = {}
        for nome, texto in nomes.items():
            g = InstructionGroup()
            cor, bola = Color(0, 0, 0, .42), Ellipse()
            g.add(cor)
            g.add(bola)
            self.canvas.add(g)
            self.botoes[nome] = {'cor': cor, 'bola': bola, 'centro': (0, 0), 'raio': 0, 'ativo': False,
                                 'texto': Label(text=texto, bold=True)}
        for b in self.botoes.values():
            self.add_widget(b['texto'])
        estilo = dict(outline_width=2, outline_color=(0, 0, 0, 1), bold=True)
        self.l_mira = Label(text='+', font_size=Window.height * .07, **estilo)
        self.add_widget(self.l_mira)
        self.l_grana = Label(halign='left', color=(.45, 1, .45, 1), **estilo)
        self.l_missao = Label(halign='left', valign='top', **estilo)
        self.l_info = Label(**estilo)
        self.l_aviso = Label(halign='center', color=(1, .85, .2, 1), **estilo)
        self.aviso_ate = 0.0
        for lab in (self.l_grana, self.l_missao, self.l_info, self.l_aviso):
            self.add_widget(lab)
        self.barras, self.estrelas = [], []
        with self.canvas:
            for cor in ((.9, .15, .12), (.3, .6, 1), (.95, .8, .1)):
                Color(0, 0, 0, .6)
                fundo = Rectangle()
                Color(*cor)
                self.barras.append((fundo, Rectangle()))
            for _ in range(5):
                c = Color(1, .8, .1, 0)
                self.estrelas.append((c, Mesh(mode='triangle_fan', fmt=[(b'vPosition', 2, 'float'),
                                                                          (b'vTexCoords0', 2, 'float')])))
        self.mapa_aberto = False
        g = InstructionGroup()
        self.mg_cor, self.mg_ret = Color(1, 1, 1, 1), Rectangle()
        g.add(self.mg_cor)
        g.add(self.mg_ret)
        g.add(Color(1, .1, .1, 1))
        self.mg_eu = Ellipse()
        g.add(self.mg_eu)
        self.mg_grupo = g
        self.mg_areas = InstructionGroup()
        self.mg_rotulos = [Label(bold=True, outline_width=2, outline_color=(0, 0, 0, 1)) for _ in TERRITORIOS]
        self.mg_nomes = [(Label(text=nome, bold=True, outline_width=2, outline_color=(0, 0, 0, 1)), gx, gz)
                         for nome, gx, gz in (('ACADEMIA', 150, -30), ('BARBEARIA', -150, 30), ('BOMBEIROS', 30, 150),
                                              ('AEROPORTO', 150, 60), ('ARMAS', 30, 90), ('ROUPAS', -90, 30), ('LANCHES', 90, -30),
                                              ('HOSPITAL', 90, 30), ('DELEGACIA', -105, -30), ('SUA CASA', -30, 90),
                                              ('OFICINA', -30, 30), ('PIZZA', 30, -30), ('BARCO', 24, -431))]

    def avisar(self, texto, seg=3.0):
        self.l_aviso.text = texto
        self.aviso_ate = self.tempo + seg

    def botoes_visiveis(self):
        v = self.veiculo
        if v:
            vis = ('esq', 'dir', 'freio', 'acel', 'acao', 'radio', 'menu')
            if v.tipo not in ('heli', 'aviao'):
                vis += ('buzina',)
            if v.tipo in ('heli', 'aviao'):
                vis += ('subir', 'descer')
            if v.nitro and v.tipo not in ('heli', 'aviao'):
                vis += ('nitro',)
            if v.hidraulica:
                vis += ('hidra',)
            if v.tipo in SERVICOS:
                vis += ('servico',)
            if v.tipo not in ('heli', 'aviao'):
                vis += ('tiro',)
            return vis + (('loja',) if self.loja_perto() else ())
        if self.salto:
            return ('menu',) + (() if self.salto['aberto'] else ('paraquedas',))
        vis = ('correr', 'pular', 'atirar', 'arma', 'mirar', 'menu')
        if self.veiculo_perto():
            vis += ('acao',)
        if self.loja_perto():
            vis += ('loja',)
        return vis

    def layout(self, w, h):
        u = min(h, w * .6)
        lugares = {'esq': (u * .16, u * .19, u * .12), 'dir': (u * .44, u * .19, u * .12),
                   'freio': (w - u * .46, u * .17, u * .12), 'acel': (w - u * .16, u * .24, u * .14),
                   'acao': (w - u * .14, u * .495, u * .1), 'correr': (w - u * .17, u * .2, u * .13),
                   'pular': (w - u * .47, u * .15, u * .1), 'atirar': (w - u * .43, u * .42, u * .12),
                   'arma': (w - u * .44, u * .68, u * .085), 'radio': (w - u * .44, u * .68, u * .085),
                   'mirar': (w - u * .69, u * .42, u * .09), 'loja': (w * .5, u * .22, u * .1), 'subir': (w - u * .7, u * .4, u * .1),
                   'descer': (w - u * .7, u * .16, u * .1), 'menu': (w - h * .3 - u * .13, h - u * .085, u * .065),
                   'nitro': (w - u * .4, u * .43, u * .09), 'tiro': (w - u * .66, u * .42, u * .09), 'hidra': (w - u * .69, u * .15, u * .085),
                   'buzina': (u * .16, u * .45, u * .085),
                   'servico': (w - u * .66, u * .62, u * .085), 'paraquedas': (w - u * .17, u * .24, u * .13),
                   'falar': (u * .16, u * .68, u * .085)}
        vis = () if self.mapa_aberto or self.painel else self.botoes_visiveis()
        if self.rede and not (self.mapa_aberto or self.painel):
            vis = tuple(vis) + ('falar',)
        for nome, b in self.botoes.items():
            x, y, r = lugares[nome]
            b['ativo'] = nome in vis
            b['centro'], b['raio'] = (x, y), r
            b['bola'].size = (r * 2, r * 2)
            b['bola'].pos = (x - r, y - r) if b['ativo'] else (-999, -999)
            b['texto'].center = (x, y) if b['ativo'] else (-999, -999)
            b['texto'].font_size = r * (.75 if nome in ('esq', 'dir') else .33)
        self.botoes['acao']['texto'].text = 'SAIR' if self.veiculo else 'ENTRAR'
        self.botoes['atirar']['texto'].text = 'SOCO' if self.arma == 'soco' else 'ATIRAR'
        self.botoes['arma']['texto'].text = ARMAS[self.arma][0] + (
            '\nTROCAR' if self.arma == 'soco' else '\n%d' % self.municao[self.arma])
        self.botoes['mirar']['texto'].text = 'BAIXAR' if self.mirando else 'MIRAR'
        self.l_mira.center = (w / 2, h * .58) if self.mirando else (-999, -999)
        v = self.veiculo
        self.botoes['nitro']['texto'].text = 'NITRO\n%d' % (v.nitro if v else 0)
        self.botoes['servico']['texto'].text = 'PARAR' if self.servico else 'SERVIÇO'
        self.botoes['radio']['texto'].text = 'RÁDIO\n%s' % (self.radio or 'off')
        fs = h * .036
        for lab, tam in ((self.l_grana, 1.3), (self.l_missao, 1.0), (self.l_info, 1.0), (self.l_aviso, 1.5)):
            lab.font_size = fs * tam
        self.l_grana.size = self.l_grana.texture_size
        self.l_grana.pos = (h * .03, h - self.l_grana.height - h * .012)
        y = self.l_grana.y - h * .006
        for (fundo, barra), valor in zip(self.barras, (self.vida, self.colete, self.folego)):
            y -= h * .022
            fundo.pos, fundo.size = (h * .03, y), (h * .34, h * .016)
            barra.pos, barra.size = (h * .03, y), (max(.01, h * .34 * valor / 100), h * .016)
        pisca = self.sem_ver > 4 and int(self.tempo * 4) % 2
        for k, (cor, mesh) in enumerate(self.estrelas):
            cor.a = 0 if not self.procurado else (.22 if k >= self.procurado or pisca else 1)
            cx, cy, r = h * .42 + k * h * .056, h - h * .045, h * .027
            pts = [(cx, cy)] + [(cx + math.sin(a * math.pi / 5) * (r if a % 2 == 0 else r * .45),
                                 cy + math.cos(a * math.pi / 5) * (r if a % 2 == 0 else r * .45))
                                for a in range(11)]
            mesh.vertices = [c for p in pts for c in (p[0], p[1], 0, 0)]
            mesh.indices = list(range(len(pts)))
        self.l_missao.text_size = (w * .5, None)
        self.l_missao.size = self.l_missao.texture_size
        self.l_missao.pos = (h * .03, y - self.l_missao.height - h * .012)
        self.l_info.center = (w / 2, h * .05)
        self.l_aviso.text_size = (w * .7, None)
        self.l_aviso.center = (w / 2, h * .68)
        if self.tempo > self.aviso_ate:
            self.l_aviso.text = ''

    def abrir_mapa(self, abrir):
        if abrir == self.mapa_aberto:
            return
        self.mapa_aberto = abrir
        self.toques.clear()
        if abrir:
            w, h = Window.size
            lado = h * .96
            x0, y0 = (w - lado) / 2, h * .02
            self.mg_ret.texture = self.mapa.texture
            self.mg_ret.pos, self.mg_ret.size = (x0, y0), (lado, lado)

            def tela(X, Z):
                return x0 + (X + 450) / 900 * lado, y0 + (Z + 450) / 900 * lado

            px, py = tela(self.px, self.pz)
            self.mg_eu.pos, self.mg_eu.size = (px - h * .016, py - h * .016), (h * .032, h * .032)
            self.canvas.after.add(self.mg_grupo)
            self.mg_areas.clear()
            for k, (nome, _, i, j) in enumerate(TERRITORIOS):
                dono = self.donos[k]
                cor = MINHA_COR if dono is None else GANGUES[dono][1]
                self.mg_areas.add(Color(cor[0], cor[1], cor[2], .55))
                cantos = [tela(*mundo((i + a) * B, (j + b) * B)) for a, b in ((0, 0), (2, 0), (2, 2), (0, 2))]
                self.mg_areas.add(Quad(points=[c for p in cantos for c in p]))
                lab = self.mg_rotulos[k]
                lab.text, lab.font_size = nome, h * .022
                lab.center = tela(*mundo((i + 1) * B, (j + 1) * B))
            self.canvas.after.add(self.mg_areas)
            for lab in self.mg_rotulos:
                self.canvas.after.add(lab.canvas)
            for lab, gx, gz in self.mg_nomes:
                lab.font_size = h * .022
                lab.center = tela(*mundo(gx, gz))
                self.canvas.after.add(lab.canvas)
        else:
            self.canvas.after.remove(self.mg_grupo)
            self.canvas.after.remove(self.mg_areas)
            for lab in self.mg_rotulos:
                self.canvas.after.remove(lab.canvas)
            for lab, _, _ in self.mg_nomes:
                self.canvas.after.remove(lab.canvas)

    def no_minimapa(self, x, y):
        w, h = Window.size
        return x > w - h * .34 and y > h - h * .34

    def desenhar_minimapa(self, w, h, x, z, yaw):
        lado = h * .3
        mx, my = w - lado - h * .025, h - lado - h * .025
        vista = 130.0                                                # metros até a borda
        self.mapa_borda.pos, self.mapa_borda.size = (mx - 4, my - 4), (lado + 8, lado + 8)
        self.mapa_ret.pos, self.mapa_ret.size = (mx, my), (lado, lado)
        u0, v0 = (x - vista + 450) / 900, (z - vista + 450) / 900
        u1, v1 = (x + vista + 450) / 900, (z + vista + 450) / 900
        self.mapa_ret.tex_coords = (u0, v0, u1, v0, u1, v1, u0, v1)
        cx, cy, k = mx + lado / 2, my + lado / 2, lado / 2 / vista
        fx, fz, s = math.sin(yaw), math.cos(yaw), lado * .06
        self.mapa_eu.points = [cx + fx * s * 1.4, cy + fz * s * 1.4, cx - fx * s + fz * s * .8,
                               cy - fz * s - fx * s * .8, cx - fx * s - fz * s * .8, cy - fz * s + fx * s * .8]

        def marca(el, pos, tam):
            if pos is None:
                el.pos = (-999, -999)
                return
            dx = max(-lado / 2, min(lado / 2, (pos[0] - x) * k))
            dz = max(-lado / 2, min(lado / 2, (pos[1] - z) * k))
            el.pos, el.size = (cx + dx - tam / 2, cy + dz - tam / 2), (tam, tam)

        marca(self.mapa_alvo, self.alvo(), lado * .1)
        marca(self.mapa_carro, None if self.veiculo else (self.meu_carro.x, self.meu_carro.z), lado * .065)

    # ------------------------------------------------------------ entrada
    def botao_em(self, x, y):
        for nome, b in self.botoes.items():
            if b['ativo'] and math.dist((x, y), b['centro']) < b['raio'] * 1.2:
                return nome
        return None

    def on_touch_down(self, t):
        if self.painel:
            self.painel.dispatch('on_touch_down', t)
            return True
        if self.mapa_aberto:
            self.abrir_mapa(False)
            return True
        nome = self.botao_em(*t.pos)
        if nome:
            self.toques[t.uid] = ['botao', t.pos, t.pos]
            acoes = {'acao': self.acao, 'pular': self.pular, 'atirar': self.atacar, 'arma': self.trocar_arma,
                     'loja': self.usar_loja, 'radio': self.proxima_radio, 'menu': self.menu_principal,
                     'nitro': self.usar_nitro, 'hidra': self.pular_carro, 'servico': self.alternar_servico,
                     'paraquedas': self.abrir_paraquedas, 'tiro': self.atacar, 'mirar': self.alternar_mira,
                     'buzina': self.buzinar}
            if nome in acoes:
                acoes[nome]()
        elif self.no_minimapa(*t.pos):
            self.abrir_mapa(True)
        elif not self.veiculo and t.x < Window.width * .45:
            self.toques[t.uid] = ['joy', t.pos, t.pos]
        else:
            self.toques[t.uid] = ['cam', t.pos, t.pos]
        return True

    def alternar_mira(self):
        if self.veiculo:
            return
        if self.arma == 'soco':
            self.trocar_arma()              # pega a primeira arma que tiver
        self.mirando = self.arma != 'soco' and not self.mirando

    def proxima_radio(self):
        self.radio = (self.radio + 1) % 4
        self.avisar(('Rádio desligado', 'Rádio Asfalto FM', 'Rádio Maré Mansa', 'Rádio Madrugada')[self.radio], 1.5)

    cam_pitch = 0.0

    def on_touch_move(self, t):
        if self.painel:
            self.painel.dispatch('on_touch_move', t)
        q = self.toques.get(t.uid)
        if q:
            if q[0] == 'cam':
                giro = (t.x - q[2][0]) / Window.width * 4.2
                if self.veiculo:
                    self.cam_extra += giro
                else:
                    self.cam_yaw += giro
                sobe = (t.y - q[2][1]) / Window.height * 3.0      # arrastar para cima olha para cima
                self.cam_pitch = max(-1.3, min(1.3, self.cam_pitch + sobe))
            q[2] = t.pos
        return True

    def on_touch_up(self, t):
        if self.painel:
            self.painel.dispatch('on_touch_up', t)
        self.toques.pop(t.uid, None)
        return True

    def tecla(self, win, key, *a):
        if self.painel:             # com menu aberto, letra digitada não é atalho do jogo
            digitando = any(getattr(c, 'focus', False) for c in self.painel.children)
            if key == ord('p') and not digitando:
                self.menu_principal()
            return
        self.teclas.add(key)
        if key == ord('e'):
            self.acao()
        elif key == 32 and self.salto:
            self.abrir_paraquedas()
        elif key == 32 and not self.veiculo:
            self.pular()
        elif key == ord('f'):
            self.atacar()
        elif key == ord('r'):
            self.alternar_mira()
        elif key == ord('q'):
            self.trocar_arma()
        elif key == ord('b'):
            self.usar_loja()
        elif key == ord('p'):
            self.menu_principal()
        elif key == ord('g'):
            self.buzinar()
        elif key == ord('n'):
            self.usar_nitro()
        elif key == ord('h'):
            self.pular_carro()
        elif key == ord('j'):
            self.alternar_servico()
        elif key == ord('m'):
            self.abrir_mapa(not self.mapa_aberto)

    def solta_tecla(self, win, key, *a):
        self.teclas.discard(key)

    def apertado(self, nome, *teclas):
        if any(k in self.teclas for k in teclas):
            return True
        return any(q[0] == 'botao' and self.botao_em(*q[2]) == nome for q in self.toques.values())

    # ------------------------------------------------------------ ações
    def veiculo_perto(self):
        melhor, dist = None, 99.0
        for v in self.veiculos:
            alcance = {'heli': 5.0, 'barco': 6.5, 'aviao': 5.5, 'bombeiro': 5.5, 'ambulancia': 4.8}.get(v.tipo, 4.0)
            d = math.hypot(v.x - self.px, v.z - self.pz)
            if not v.morto and v.fogo <= 0 and d < alcance and d < dist:
                melhor, dist = v, d
        return melhor

    def pular(self):
        if not self.veiculo and .0 <= self.py <= .15:
            self.vy = 4.6

    def descer(self, forcado=False):
        v = self.veiculo
        if not v:
            return
        if not forcado:
            if abs(v.v) > 6 and not (v.tipo in ('heli', 'aviao') and v.y > 4):
                self.avisar('Freie antes de sair', 1.5)
                return
        if self.servico:
            self.parar_servico('Serviço encerrado')
        if v.tipo in ('heli', 'aviao') and v.y > 4:
            self.saltar(v)
            return
        fx, fz = math.sin(v.yaw), math.cos(v.yaw)
        lados = [(v.x + fz * r * s, v.z - fx * r * s) for r in (2.0, 4.0, 6.0) for s in (-1, 1)]
        livres = [p for p in lados if not self.cidade.bate(*grade(*p), .4)]
        if v.tipo == 'barco':
            livres.sort(key=lambda p: em_agua(*grade(*p)))        # prefere a terra
        x, z = livres[0] if livres else self.lugar_livre(v.x, v.z)
        self.px, self.pz, self.pyaw = x, z, v.yaw
        self.py = .14 if v.tipo in ('heli', 'aviao') else v.y if em_agua(*grade(x, z)) else max(.14, v.y)
        v.modo, v.v, v.lat, v.inclina = 'parado', 0.0, 0.0, 0.0
        if v.tipo in ('heli', 'aviao'):
            v.y = 0.0
        self.veiculo = None
        self.cam_yaw, self.cam_extra = self.cam_yaw + self.cam_extra, 0.0
        self.eu.mostrar(True)
        if v.piloto:
            v.piloto.mostrar(False)
            v.piloto.montar([self.piloto_ia])

    def acao(self):
        if self.salto:
            return
        if self.veiculo:
            self.descer()
            return
        v = self.veiculo_perto()
        if not v:
            return
        if v.modo in ('ia', 'policia') and v.v > 3 and random.random() < .5:
            self.crime(1)                       # levar um carro em movimento chama atenção
        if v.tipo == 'policia' and not v.casa:
            self.crime(2)
        v.modo, self.veiculo = 'jogador', v
        v.v = max(0.0, min(v.v, 4))
        self.eu.mostrar(False)
        if v.piloto:
            v.piloto.mostrar(False)
            v.piloto.cor = (1, 1, 1)
            v.piloto.montar([piloto_visual(self.visual_mp()) if self.rede else self.piloto_eu])
        self.cam_extra = 0.0

    # ------------------------------------------------------------ população
    def renascer(self, v, dmin, dmax):
        gx, gz = grade(self.px, self.pz)
        for _ in range(40):
            a, b = random.randint(-N, N), random.randint(-N, N)
            d = random.choice([(1, 0), (-1, 0), (0, 1), (0, -1)])
            frac = random.random()
            x, z = a * B + d[0] * B * frac, b * B + d[1] * B * frac
            if tem_rua(a, b, *d) and dmin < math.hypot(x - gx, z - gz) < dmax:
                v.rota(a, b, d, frac)
                x, z, tx, tz = v.na_rota()
                if all(math.hypot(o.x - mundo(x, z)[0], o.z - mundo(x, z)[1]) > 8 for o in self.veiculos if o is not v):
                    v.x, v.z = mundo(x, z)
                    v.yaw = rumo(x, z, tx, tz)
                    return
        v.rota(*random.choice([(0, -N, (0, 1)), (-N, 0, (1, 0))]))
        v.x, v.z = mundo(*v.na_rota()[:2])

    def renascer_pedestre(self, p, dmin, dmax):
        gx, gz = grade(self.px, self.pz)
        for _ in range(30):
            i = int((gx + random.uniform(-dmax, dmax)) // B)
            j = int((gz + random.uniform(-dmax, dmax)) // B)
            d = math.hypot(i * B + B / 2 - gx, j * B + B / 2 - gz)
            if -N <= i < N and -N <= j < N and dmin <= d < dmax + B / 2:
                break
        else:
            i, j = max(-N, min(N - 1, int(gx // B))), max(-N, min(N - 1, int(gz // B)))
        p.nascer(i, j)
        x, z, _, _ = p.ponto()
        p.x, p.z = mundo(x, z)

    # ------------------------------------------------------------ simulação
    def passo_dirigindo(self, dt):
        v = self.veiculo
        # em alta velocidade anda em pedacinhos, para não "pular" por dentro de outro carro
        partes = 1 if v.tipo in ('heli', 'aviao') else max(1, math.ceil(abs(v.v) * dt / .5))
        for _ in range(partes):
            if self.veiculo is not v:
                break
            self.mover_veiculo(dt / partes)

    def mover_veiculo(self, dt):
        v = self.veiculo
        acel = self.apertado('acel', ord('w'), 273)
        freio = self.apertado('freio', ord('s'), 274, 32)
        giro_in = self.apertado('dir', ord('d'), 275) - self.apertado('esq', ord('a'), 276)
        if v.fogo > 0:
            acel = False
        if v.tipo == 'heli':
            self.voar(v, dt, acel, freio, giro_in)
            return
        if v.tipo == 'aviao':
            self.voar_aviao(v, dt, acel, freio, giro_in)
            return
        barco = v.tipo == 'barco'
        if v.rolo or v.vrolo:           # capotado: sem controle; parado, ACELERAR desvira
            if acel and not v.vrolo and abs(v.v) < 3 and self.tempo > v.pode_virar:
                v.rolo = v.inclina = 0.0
                v.vy = 3.0
            acel, freio, giro_in = False, False, 0
            v.v *= max(0.0, 1 - 1.6 * dt)
        else:                           # curva fechada em alta velocidade tomba o carro
            v.beira = v.beira + dt if abs(giro_in) > .85 and abs(v.v) > 26 else max(0.0, v.beira - 2 * dt)
            if v.beira > (.8 if v.tipo in ('suv', 'picape', 'caminhao', 'ambulancia', 'bombeiro') else 1.3):
                self.capotar(v, giro_in, abs(v.v))
        forca, maximo = {'moto': (14.0, 99.0), 'bike': (6.0, 9.0), 'barco': (7.0, 17.0)}.get(v.tipo, (11.5, 99.0))
        if v.tipo == 'bombeiro':
            forca = 9.0
        if v.turbo:
            forca *= 1.3
        if v.hp < 30:
            forca *= .55
        if v.boost > 0:
            forca, acel = forca + 14, True
        if acel and v.v < maximo:
            v.v += max(2.0, forca - v.v * .2) * dt
        if freio:
            v.v -= (18 if v.v > 0 else 6) * (.4 if barco else 1) * dt
        v.v = max(-9, v.v - (v.v * (.25 if barco else .08) + v.v * abs(v.v) * .001) * dt)
        limite = 18 if v.moto else 14.5
        molhado = 1 - .25 * self.chuva
        giro = giro_in * min(abs(v.v) / 7, limite * molhado / max(abs(v.v), 1)) * (1 if v.v >= 0 else -1)
        velho = (v.x, v.z, v.yaw)
        v.yaw += giro * dt
        desliza = (.1 if v.moto else .25) * (1 + 1.2 * self.chuva) * (2.5 if barco else 1)
        v.lat += (-giro * v.v * desliza - v.lat * (2.0 if barco else 5)) * dt
        alvo = -giro_in * min(1.0, abs(v.v) / 14) * (.55 if v.moto else -.12 if barco else 0.0)
        v.inclina = v.rolo if v.rolo or v.vrolo else v.inclina + (alvo - v.inclina) * min(1, 6 * dt)
        fx, fz = math.sin(v.yaw), math.cos(v.yaw)
        nx = v.x + (fx * v.v + fz * v.lat) * dt
        nz = v.z + (fz * v.v - fx * v.lat) * dt
        meio, raio = (.6, .5) if v.moto else (2.4, 1.2) if v.tipo == 'bombeiro' else (1.5, 1.0)
        frente = meio if v.v >= 0 else -meio

        def livre(x, z):
            gx, gz = grade(x + fx * frente, z + fz * frente)
            if barco:
                return em_agua(gx, gz) and max(abs(gx), abs(gz)) < LIM + 92
            return (abs(gx) < LIM + 92 and abs(gz) < LIM + 92 and not self.cidade.bate(gx, gz, raio, abs(v.v) <= 3)
                    and not self.cidade.bate(*grade(x, z), raio, abs(v.v) <= 3))

        if not barco and abs(v.v) > 3:          # postes e objetos finos não seguram o carro
            self.atropelar_objetos(v, nx, nz, fx, fz, frente, raio)
        if livre(nx, nz):
            v.x, v.z = nx, nz
        elif abs(v.v) < 12 and livre(nx, v.z):
            v.x, v.v = nx, v.v * .9
        elif abs(v.v) < 12 and livre(v.x, nz):
            v.z, v.v = nz, v.v * .9
        else:
            impacto = abs(v.v)
            if impacto > 4:
                sentido = 2.0 if v.v >= 0 else -2.0
                self.amassar(v, v.x + fx * sentido, v.z + fz * sentido, impacto)
            self.dano_veiculo(v, max(0.0, impacto - 7) * 2.2)
            if impacto > 16:
                self.ferir((impacto - 16) * 2.0 * (2.5 if v.moto else 1))
            if impacto > 19:
                self.capotar(v, random.choice((-1, 1)), impacto)
            v.v *= -.25
        if self.veiculo is not v:
            return
        for o in self.veiculos:
            if o is v or o.tipo == 'heli' or abs(o.y - v.y) > 3:
                continue
            empurra = separacao(v, o)
            if empurra:
                choque = max(0.0, abs(v.v) - 9)
                self.dano_veiculo(v, choque * .8)
                self.dano_veiculo(o, choque * 1.2)
                if abs(v.v) > 4:
                    self.amassar(v, o.x, o.z, abs(v.v))
                    self.amassar(o, v.x, v.z, abs(v.v))
                if o.modo == 'policia' and abs(v.v) > 5:
                    self.crime(2)
                if abs(v.v) > 20:
                    self.capotar(v, random.choice((-1, 1)), abs(v.v) * .7)
                    if self.capotar(o, random.choice((-1, 1)), abs(v.v)):
                        o.modo, o.v, o.emp = 'parado', 0.0, (fx * v.v * .4, fz * v.v * .4)
                v.v *= .6
                ex, ez = empurra
                if not self.cidade.bate(*grade(v.x + ex, v.z + ez), raio * .8):
                    v.x, v.z = v.x + ex, v.z + ez
        self.bater_amigos(v, raio)
        if self.encostou(v, velho):               # não deu para empurrar para fora: volta
            v.x, v.z, v.yaw = velho
            v.v, v.lat = v.v * -.2, 0.0
        if barco:
            v.y = -.55 + onda_mar(v.x, v.z, self.tempo) + math.sin(self.tempo * 2.2) * .03
        else:                                             # chão, morros, viaduto e hidráulica
            self.fisica_vertical(v, dt)
        if not barco and v.y < .5 and abs(v.v) > 1:        # a subida freia e a descida embala
            dx, dz = math.sin(v.yaw) * 2, math.cos(v.yaw) * 2
            v.v -= (chao_mundo(v.x + dx, v.z + dz) - chao_mundo(v.x - dx, v.z - dz)) * dt
        self.px, self.pz = v.x, v.z
        agua = -.6 - fundo_mar(*grade(v.x, v.z))                   # água acima das rodas
        if not barco and agua > 0:
            v.v *= max(0.0, 1 - agua * dt)               # a água segura o veículo
            ombros = {'moto': 1.25, 'bike': 1.25, 'caminhao': 2.2, 'bombeiro': 2.2, 'ambulancia': 1.8}
            if v.y < -.6 and agua >= ombros.get(v.tipo, 1.2):
                v.v = v.vy = 0.0
                self.descer(forcado=True)
                self.avisar('A água chegou nos ombros: nade!', 3)

    def fisica_vertical(self, v, dt):
        """Gravidade do carro: decola no alto das subidas e cai de volta."""
        chao = chao_mundo(v.x, v.z)
        g = grade(v.x, v.z)
        extra = fundo_mar(*g) if em_agua(*g) else altura_extra(*g, v.y)
        ant = v.solo
        if ant is None or math.hypot(v.x - ant[0], v.z - ant[1]) > 3:     # acabou de aparecer aqui
            ant = (v.x, v.z, chao, 0.0)
        subida = (chao - ant[2]) / max(dt, .001)       # quanto o chão sobe por segundo
        no_chao = v.y <= extra + .05
        if no_chao and ant[3] > 0 >= subida and abs(v.v) > 12:       # passou do topo: decola
            sentido = 1 if v.v > 0 else -1
            dx, dz = math.sin(v.yaw) * sentido * 30, math.cos(v.yaw) * sentido * 30
            ladeira = max(0.0, chao - chao_mundo(v.x - dx, v.z - dz)) / 30
            v.vy = max(v.vy, abs(v.v) * min(.28, ladeira * 3))
        v.vy -= 14 * dt
        altura = ant[2] + v.y + v.vy * dt              # altura real, sem depender do chão
        if altura <= chao + extra:                     # encostou: acompanha o chão
            altura = chao + extra
            v.vy = subida
        v.y = altura - chao
        v.solo = (v.x, v.z, chao, subida)

    def voar(self, v, dt, acel, freio, giro_in):
        sobe = self.apertado('subir', ord('r')) - self.apertado('descer', ord('c'))
        v.y = max(0.0, min(60.0, v.y + sobe * 9 * dt - (6 * dt if v.fogo > 0 else 0)))
        no_ar = v.y > .8
        v.v += ((12 if acel else 0) - (12 if freio else 0)) * dt * no_ar
        v.v = max(-8, min(30, v.v * (1 - (.35 if no_ar else 6) * dt)))
        v.yaw += giro_in * 1.5 * dt * no_ar
        v.inclina += (-giro_in * .2 * no_ar - v.inclina) * min(1, 4 * dt)
        nx, nz = v.x + math.sin(v.yaw) * v.v * dt, v.z + math.cos(v.yaw) * v.v * dt
        gx, gz = grade(nx, nz)
        self.cidade.bate(gx, gz, .1)                     # garante que a quadra existe
        if self.cidade.altura_em(gx, gz) > v.y + .4 or max(abs(gx), abs(gz)) > LIM + 85:
            self.dano_veiculo(v, max(0.0, abs(v.v) - 4) * 3)
            v.v *= -.3
        else:
            v.x, v.z = nx, nz
        gx, gz = grade(v.x, v.z)
        teto = self.cidade.altura_em(gx, gz)
        if v.y < teto:
            v.y = teto                                   # pousa em cima do prédio
        if v.y <= .8 and em_agua(gx, gz):
            v.y = .8
        self.px, self.pz = v.x, v.z

    def passo_a_pe(self, dt):
        jx = (100 in self.teclas or 275 in self.teclas) - (97 in self.teclas or 276 in self.teclas)
        jy = (119 in self.teclas or 273 in self.teclas) - (115 in self.teclas or 274 in self.teclas)
        if self.joy != (0.0, 0.0):
            jx, jy = self.joy
        if self.salto:
            self.passo_salto(dt, jx, jy)
            return
        forca = min(1.0, math.hypot(jx, jy))
        gx, gz = grade(self.px, self.pz)
        nadando = nado(gx, gz)
        if self.arma == 'soco' or nadando:
            self.mirando = False
        correr = self.apertado('correr', 304, 303) and not self.cansado and not self.mirando
        veloc = 0.0
        if forca > .12:
            c, s = math.cos(self.cam_yaw), math.sin(self.cam_yaw)
            dx, dz = s * jy + c * jx, c * jy - s * jx
            m = math.hypot(dx, dz) or 1
            dx, dz = dx / m, dz / m
            veloc = ((3.2 if correr else 2.0) if nadando else (7.5 if correr else 3.4)) * forca
            veloc *= 1 - self.estat['gordura'] * .002
            alvo = math.atan2(dx, dz)
            if self.mirando:
                veloc *= .55
            else:
                self.pyaw += dif_ang(alvo, self.pyaw) * min(1, 12 * dt)
            for passo_x, passo_z in ((dx, dz), (dx, 0), (0, dz)):
                nx, nz = self.px + passo_x * veloc * dt, self.pz + passo_z * veloc * dt
                gx, gz = grade(nx, nz)
                if max(abs(gx), abs(gz)) < LIM + 90 and not self.cidade.bate(gx, gz, .35):
                    self.px, self.pz = nx, nz
                    break
            if jy > 0 and not self.mirando:     # a câmera acompanha devagar
                self.cam_yaw += dif_ang(self.pyaw, self.cam_yaw) * min(1, .9 * dt * jy)
        gasto = 14 if (correr and veloc > 2.5) else 3 if nadando else -16
        if gasto > 0:
            gasto *= 1 - self.estat['resistencia'] * .007
            if correr:
                self.mudar_estat(resistencia=.12 * dt, gordura=-.1 * dt)
        self.folego = max(0.0, min(100.0, self.folego - gasto * dt))
        self.cansado = self.folego <= 0 or (self.cansado and self.folego < 30)
        if nadando and self.folego <= 0:
            self.ferir(4 * dt)
        for v in self.veiculos:
            if abs(v.y - self.py) > 3:
                continue
            comp, larg = medidas(v)                      # o veículo inteiro é sólido, do capô ao porta-malas
            comp, larg = comp + .35, larg + .35          # mais a largura do corpo
            sn, cs = math.sin(v.yaw), math.cos(v.yaw)
            dx, dz = self.px - v.x, self.pz - v.z
            frente, lado = dx * sn + dz * cs, dx * cs - dz * sn
            if abs(frente) >= comp or abs(lado) >= larg:
                continue
            if v.modo in ('ia', 'policia') and abs(v.v) > 6 and self.tempo > self.ferido_ate:
                self.ferido_ate = self.tempo + 1.2
                self.ferir(abs(v.v) * 1.6)               # atropelamento
                v.v = 0.0
            # sai pelo lado mais perto que não seja dentro de uma parede
            saidas = sorted([(larg - lado, frente, larg), (larg + lado, frente, -larg),
                             (comp - frente, comp, lado), (comp + frente, -comp, lado)])
            pontos = [(v.x + f * sn + l * cs, v.z + f * cs - l * sn) for _, f, l in saidas]
            self.px, self.pz = next((q for q in pontos if not self.cidade.bate(*grade(*q), .3)), pontos[0])
        if self.apertado('atirar') and self.arma in AUTOMATICAS:
            self.atacar()
        gx, gz = grade(self.px, self.pz)
        if nado(gx, gz):
            self.py, self.vy = -1.72 + onda_mar(self.px, self.pz, self.tempo) + math.sin(self.tempo * 2.5) * .03, 0.0
            chao = self.py
        else:
            chao = .14 if (gx % B > RUA and gx % B < B - RUA and gz % B > RUA and gz % B < B - RUA) else 0.0
            chao = fundo_mar(gx, gz) if em_agua(gx, gz) else max(chao, altura_extra(gx, gz, self.py))
            self.vy -= 14 * dt
            self.py = max(chao, self.py + self.vy * dt)
            if self.py == chao:
                self.vy = 0.0
        if self.mirando:
            self.pyaw = self.cam_yaw
        self.vel_pe, self.no_ar = veloc, not nado(gx, gz) and self.py > chao + .05
        self.fase += veloc * dt * (2.6 if veloc < 5 else 1.7)
        alvo = math.sin(self.fase) * (.95 if veloc > 5 else .6) if veloc > .2 else 0.0
        if self.py > chao + .02:
            alvo = .55
        self.balanco += (alvo - self.balanco) * min(1, 18 * dt)

    def respingar(self, x, y, z, tamanho):
        r = self.respingos[self.i_respingo % len(self.respingos)]
        self.i_respingo += 1
        r[0].e.xyz = (tamanho, tamanho, tamanho)
        r[0].por(x, y, z, 0)
        r[0].mostrar(True)
        r[1] = self.tempo
        k = self.i_onda % 4
        self.i_onda += 1
        for rc in (self.rc,):
            rc['onda%d' % k] = [float(x), float(z), float(self.tempo % 100), float(min(1.0, tamanho))]
        self.fim_ondas[k] = self.tempo + 1.5

    def passo_agua(self, dt):
        """Respingos, anéis na água e rastro de pneu."""
        for r in self.respingos:
            idade = (self.tempo - r[1]) / .6
            if idade >= 1:
                r[0].mostrar(False)
            else:
                r[0].c.a = max(0.0, idade)
        for k in range(4):
            if self.fim_ondas[k] and self.tempo > self.fim_ondas[k]:
                self.rc['onda%d' % k] = [0.0, 0.0, 0.0, 0.0]
                self.fim_ondas[k] = 0.0
        v = self.veiculo
        self.t_respingo -= dt
        x, z = (v.x, v.z) if v else (self.px, self.pz)
        vel = abs(v.v) if v else self.vel_pe
        gx, gz = grade(x, z)
        mar = em_agua(gx, gz)
        na_rua = not (RUA < gx % B < B - RUA and RUA < gz % B < B - RUA)
        if v:
            no_chao = v.tipo not in ('heli', 'aviao', 'barco') and v.y < .3 and not mar
        else:
            no_chao = not self.no_ar and not self.salto and not mar

        if self.t_respingo <= 0:
            if mar and not self.salto and (not v or vel > 2):
                nivel = -.6 + onda_mar(x, z, self.tempo)
                atras = 2.0 if v else 0.0
                yaw = v.yaw if v else self.pyaw
                self.respingar(x - math.sin(yaw) * atras, nivel, z - math.cos(yaw) * atras,
                               1.2 if v else .7 if vel > .2 else .35)
                self.t_respingo = .18 if vel > .2 else .9
            elif no_chao and vel > (3 if v else .5) and em_poca(x, z):
                self.respingar(x, 0 if na_rua else .14, z, min(1.4, .4 + vel / 20) if v else min(.7, .25 + vel / 14))
                self.t_respingo = .13 if v else .28

        # rastro de pneu: só o seu veículo, com os pneus no chão
        if v and no_chao and vel > .5:
            fx, fz = math.sin(v.yaw), math.cos(v.yaw)
            y = .07 if na_rua else .22
            rodas = []
            for lado in ((0.0,) if v.moto or v.tipo == 'bike' else (-.8, .8)):
                rx = v.x - fx * 1.25 + fz * lado
                rz = v.z - fz * 1.25 - fx * lado
                rodas.append((rx, chao_mundo(rx, rz) + y, rz))
            antes = self.rodas
            passo = math.dist(antes[0], rodas[0]) if antes and len(antes) == len(rodas) else 99
            if passo > 5:
                self.rodas = rodas
            elif passo > .9:
                derrapa = self.apertado('freio', ord('s'), 274, 32) or (
                    vel > 12 and (self.apertado('dir', ord('d'), 275) or self.apertado('esq', ord('a'), 276)))
                for a, b in zip(antes, rodas):
                    self.rastros.marcar(a, b, .09 if v.moto or v.tipo == 'bike' else .16, .85 if derrapa else .55, 0.0 if na_rua else 1.0)
                self.rodas = rodas
        else:
            self.rodas = None
        self.rastros.enviar()

    def amassar(self, v, ox, oz, forca):
        """Marca o lado do veículo que levou a pancada."""
        if v.tipo in ('heli', 'aviao', 'barco'):
            return
        niveis, ultima = self.amassados.get(v, ([0, 0, 0, 0], -9.0))
        if self.tempo - ultima < .4:
            return
        dx, dz = ox - v.x, oz - v.z
        frente = dx * math.sin(v.yaw) + dz * math.cos(v.yaw)
        lado = dx * math.cos(v.yaw) - dz * math.sin(v.yaw)
        k = (0 if frente > 0 else 1) if abs(frente) > abs(lado) * 1.2 else (3 if lado > 0 else 2)
        niveis[k] = min(3, niveis[k] + (2 if forca > 14 else 1))
        self.amassados[v] = niveis, self.tempo
        v.hp = min(v.hp, 99.0)          # hp cheio de novo (conserto) limpa o estrago
        v.ente.estrago = v.ente.c.a = 100 + niveis[0] + 4 * niveis[1] + 16 * niveis[2] + 64 * niveis[3]

    def atropelar_objetos(self, v, nx, nz, fx, fz, frente, raio):
        for ponto in (frente, 0.0):
            gx, gz = grade(nx + fx * ponto, nz + fz * ponto)
            chave = (int(gx // B), int(gz // B))
            lista = self.cidade.frageis.get(chave)
            for o in list(lista or ()):
                if (gx - o['x']) ** 2 + (gz - o['z']) ** 2 < (o['r'] + raio) ** 2:
                    lista.remove(o)
                    self.tombar_objeto(v, chave, o)

    def tombar_objeto(self, v, chave, o):
        """Apaga o objeto da quadra e cria uma cópia solta, que cai ou é arremessada."""
        malha = self.cidade.meshes(*chave)[o['lote']]
        todos = list(malha.vertices)
        v0, v1 = o['v0'], o['v1']
        peca = todos[v0:v1]
        for a in range(v0, v1, 14):
            todos[a:a + 3] = 0.0, -100.0, 0.0
        malha.vertices = todos
        X, Z = mundo(o['x'], o['z'])
        base = min(peca[1::14])
        direcao = v.yaw if v.v >= 0 else v.yaw + math.pi
        c, s = math.cos(-direcao), math.sin(-direcao)
        solta = Malha()
        for a in range(0, len(peca), 14):
            px, py, pz, nx, ny, nz = peca[a:a + 6]
            px, pz = px - X, pz - Z
            solta.v += (px * c + pz * s, py - base, pz * c - px * s, nx * c + nz * s, ny, nz * c - nx * s)
            solta.v += peca[a + 6:a + 14]
        primeiro = v0 // 14
        solta.i = [n - primeiro for n in list(malha.indices)[o['i0']:o['i1']]]
        ente = Ente(self.camada, [solta])
        vel = abs(v.v)
        alto = max(peca[1::14]) - base
        self.tombados.append(dict(                     # só tomba e cai no chão
            ente=ente, chave=chave, obj=o, peca=peca, x=X, y=base, z=Z, chao=chao_mundo(X, Z) + .3,
            vx=math.sin(direcao) * vel * .08, vz=math.cos(direcao) * vel * .08,
            ang=0.0, giro=.6, yaw=direcao))
        ente.t.xyz = (X, base, Z)
        ente.r.angle = math.degrees(direcao)
        ente.mostrar(True)
        self.sons.tocar('soco', 1.0)
        self.amassar(v, X, Z, vel)
        self.contar_destruicao()
        v.v *= .9 if alto > 2.6 else .96

    def passo_objetos(self, dt):
        for t in list(self.tombados):
            if math.hypot(t['x'] - self.px, t['z'] - self.pz) > 170:      # longe: volta ao lugar
                malha = self.cidade.meshes(*t['chave'])[t['obj']['lote']]
                todos = list(malha.vertices)
                todos[t['obj']['v0']:t['obj']['v1']] = t['peca']
                malha.vertices = todos
                self.cidade.frageis[t['chave']].append(t['obj'])
                t['ente'].mostrar(False)
                self.tombados.remove(t)
                continue
            if t['ang'] is None:          # já parou
                continue
            t['giro'] += 6.0 * math.sin(t['ang'] + .15) * dt      # tomba a partir da base
            t['ang'] += t['giro'] * dt
            t['x'] += t['vx'] * dt
            t['z'] += t['vz'] * dt
            t['vx'] *= max(0.0, 1 - 2 * dt)
            t['vz'] *= max(0.0, 1 - 2 * dt)
            parou = t['ang'] >= 1.53
            if parou:
                t['y'], t['ang'] = t['chao'], math.pi / 2
            t['ente'].t.xyz = (t['x'], t['y'], t['z'])
            t['ente'].p.angle = math.degrees(t['ang'])
            if parou:
                t['ang'] = None
        for v in list(self.amassados):
            if v.hp >= 100 or v not in self.veiculos:      # consertado ou renascido
                v.ente.estrago = v.ente.c.a = 0
                del self.amassados[v]

    def desenhar_eu(self):
        """Escolhe a pose: nadar, boiar, pular, mirar ou andar."""
        nadando = not self.salto and nado(*grade(self.px, self.pz))
        armado = self.arma != 'soco' and not nadando
        self.montar_eu(self.arma if armado else None)
        x, y, z, inclina = self.px, self.py, self.pz, 0.0
        if nadando and self.vel_pe > .2:     # nado de braçada, corpo deitado
            modo, valor = 1, (self.tempo * 5.5) % math.tau - math.pi
            x, z = x - math.sin(self.pyaw) * .9, z - math.cos(self.pyaw) * .9
            y, inclina = -.72 + onda_mar(self.px, self.pz, self.tempo) + math.sin(self.tempo * 3) * .03, 75.0
        elif nadando:
            modo, valor = 5, math.sin(self.tempo * 3.5)
        elif self.salto or self.no_ar:
            modo, valor = 2, min(1.0, self.vel_pe / 5.5)
        elif armado and (self.mirando or self.tempo < self.mira_ate):
            modo, valor = 3, self.balanco
        elif self.tempo < self.mira_ate:
            modo, valor = 4, self.balanco
        else:
            modo, valor = 0, self.balanco
        self.eu.por(x, y, z, self.pyaw, 0, modo * 10 + valor)
        self.eu.p.angle = inclina

    def encostou(self, v, velho):
        """O veículo em que v passou a entrar ao sair da posição velha, ou None."""
        novo = (v.x, v.z, v.yaw)
        for o in self.veiculos:
            if o is v or abs(o.x - v.x) > 8 or abs(o.z - v.z) > 8 or abs(o.y - v.y) > 3:
                continue
            agora = separacao(v, o)
            if not agora:
                continue
            v.x, v.z, v.yaw = velho
            antes = separacao(v, o)
            v.x, v.z, v.yaw = novo
            if not antes or math.hypot(*agora) > math.hypot(*antes) + 1e-4:     # afastar é permitido
                return o
        return None

    def bater(self, v, o):
        """Batida entre dois carros do trânsito: amassa os dois e para."""
        forca = v.v
        v.distraido = 0.0
        for a, b in ((v, o), (o, v)):
            self.amassar(a, b.x, b.z, forca)
            if not a.morto and a.hp > 35:          # amassa, mas não pega fogo sozinho
                a.hp = max(35.0, a.hp - (forca - 3) * 2)
        if o.modo in ('ia', 'policia'):
            o.v *= .3
        dist = math.hypot(v.x - self.px, v.z - self.pz)
        if dist < 40:
            self.sons.tocar('soco', max(.15, 1 - dist / 40))

    def andar_na_rota(self, v, dt, seguinte):
        """Anda pela rota sem atravessar ninguém; se ficar encostado, dá ré."""
        antes = (v.s, v.no, v.d, v.pts, v.comp, v.curva)
        velho = (v.x, v.z, v.yaw)
        v.espera = False
        if v.re > 0:
            v.re, v.v = v.re - dt, 0.0
            v.s = max(0.0, v.s - 2.5 * dt)
        else:
            v.s += v.v * dt
            if v.s >= v.comp:
                # um carro por vez em cada cruzamento, senão eles travam uns nos outros
                if v.modo == 'ia' and not v.curva and any(
                        o is not v and o.modo == 'ia' and o.curva and o.no == v.no and not o.morto and not o.fogo
                        for o in self.veiculos):
                    v.s, v.v, v.espera = v.comp, 0.0, True
                else:
                    resto = v.s - v.comp
                    seguinte()
                    v.s = resto
        x, z, tx, tz = v.na_rota()
        v.x, v.z = mundo(x, z)
        v.yaw = rumo(x, z, tx, tz)
        o = self.encostou(v, velho)
        if o:
            if v.v > 3:
                self.bater(v, o)
            v.s, v.no, v.d, v.pts, v.comp, v.curva = antes
            v.x, v.z, v.yaw = velho
            v.v, v.re = 0.0, 0.0
            v.preso += dt
            if v.preso > random.uniform(1.5, 40 * dt + 3):     # cada um espera um tempo diferente
                v.re, v.preso = 1.5, 0.0
        elif v.v > 2:
            v.preso = 0.0

    def passo_transito(self, dt):
        gx, gz = grade(self.px, self.pz)
        pos = {}
        for v in self.veiculos:
            if v.tipo == 'heli' and v.y > 2:
                continue
            if v.modo == 'ia':
                pos[v] = v.na_rota()[:2]
            else:
                pos[v] = grade(v.x, v.z)
        obst = list(pos.items())
        for v in list(self.veiculos):
            dist = math.hypot(v.x - self.px, v.z - self.pz)
            if v.modo in ('jogador', 'policia', 'caindo') or v is self.incendio:
                continue
            if v.morto and self.tempo < v.morto and dist < 90:
                continue
            if v.casa:                      # seus veículos voltam para o lugar quando destruídos
                if (v.morto or v.y < -1 and v.tipo != 'barco') and dist > 40:
                    v.x, v.z, v.yaw = v.casa
                    v.y, v.hp, v.morto, v.modo, v.v = 0.0, 100.0, 0.0, 'parado', 0.0
                    v.ente.c.rgb = v.cor
                    v.rolo = v.vrolo = v.inclina = 0.0
                if v.tipo == 'barco':
                    v.y = -.55 + onda_mar(v.x, v.z, self.tempo) + math.sin(self.tempo * 2.2) * .03
                continue
            if v.temp and dist > 150 and not v.suspeito:
                self.remover_veiculo(v)
                continue
            if dist > (195 if v.modo == 'ia' else 240) and not v.suspeito:
                v.hp, v.fogo, v.morto = 100.0, 0.0, 0.0
                v.turbo, v.blindado, v.hidraulica, v.nitro = False, False, False, 0
                v.ente.c.rgb = v.ente.cor
                self.renascer(v, 80, 180)
                continue
            if v.modo != 'ia' or v.morto or v.fogo > 0:
                continue
            x, z, tx, tz = v.na_rota()
            alvo = v.vel_alvo * (.6 if v.curva else 1.0) * (1.7 if self.tempo < v.pressa else 1.0)
            if not v.curva and random.random() < dt / 20:      # motorista distraído no celular
                v.distraido = self.tempo + 5
            v.fantasma = max(0.0, v.fantasma - dt)
            for o, (ox, oz) in obst:
                if o is v or (v.curva and o is not None and o.modo == 'ia' and o.espera):
                    continue
                # distraído não freia para outro do trânsito (freia para você)
                if self.tempo < v.distraido and o is not None and o.modo != 'jogador':
                    continue
                dx, dz = ox - x, oz - z
                if abs(dx) > 14 or abs(dz) > 14:
                    continue
                frente, lado = dx * tx + dz * tz, abs(dx * tz - dz * tx)
                (a1, r1), (a2, r2) = medidas(v), medidas(o) if o else (.4, .4)
                c, sn = (abs(math.cos(v.yaw - o.yaw)), abs(math.sin(v.yaw - o.yaw))) if o else (1.0, 0.0)
                parada = a1 + c * a2 + sn * r2 + .6          # distância entre centros para frear
                if 0 < frente < parada + 3.8 and lado < max(2.0, sn * a2 + c * r2 + .9):
                    freia = max(0.0, (frente - parada) * 3)
                    if v.fantasma > 0 and o is not None and o.modo != 'jogador':
                        freia = max(freia, 2.0)         # destravando: avança devagar até encostar
                    alvo = min(alvo, freia)
            v.v += max(-30 * dt, min(6 * dt, alvo - v.v))
            v.parado_ha = v.parado_ha + dt if v.v < .5 else 0.0
            if v.parado_ha > 6:            # destrava engarrafamento
                v.fantasma, v.parado_ha = 2.5, 0.0
            if v.v > 4:                                    # o trânsito atropela quem está na frente
                if not self.veiculo and not self.salto and math.hypot(v.x - self.px, v.z - self.pz) < 1.9:
                    self.atropelado(v.x, v.z, v.v)
                for p in self.pedestres:
                    if p.estado != 'caido' and math.hypot(v.x - p.x, v.z - p.z) < 1.6:
                        self.derrubar(p)
            yaw_antes = v.yaw
            self.andar_na_rota(v, dt, v.proximo)
            if v.moto:
                v.inclina = max(-.4, min(.4, -dif_ang(v.yaw, yaw_antes) / max(dt, .001) * v.v * .03))
            v.travado = v.travado + dt if v.v < .5 else 0.0
            if v.travado > 12 and dist > 60 and not v.suspeito:      # longe da vista: some do nó
                v.travado = 0.0
                self.renascer(v, 80, 180)
        for v in self.veiculos:
            perto = math.hypot(v.x - self.px, v.z - self.pz) < 190
            v.ente.arfa = v.tipo not in ('heli', 'aviao', 'barco')
            if v.piloto:
                v.piloto.arfa = v.ente.arfa
            v.ente.mostrar(perto)
            if perto:
                v.ente.tomba = bool(v.rolo or v.vrolo)
                v.ente.alt = 2.6 if v.tipo in ('caminhao', 'bombeiro', 'ambulancia') else 1.45
                v.ente.por(v.x, v.y, v.z, v.yaw, v.inclina)
            if v.piloto:
                com = perto and v.modo != 'parado' and not v.morto
                v.piloto.mostrar(com)
                if com:
                    sobe = {'bike': .06, 'barco': .2}.get(v.tipo, 0.0)
                    v.piloto.por(v.x, v.y + sobe, v.z, v.yaw, v.inclina)

    def passo_pedestres(self, dt):
        v = self.veiculo
        for p in self.pedestres:
            if math.hypot(p.x - self.px, p.z - self.pz) > 130:
                self.renascer_pedestre(p, 45, 90)
            if p.estado != 'normal' and self.tempo > p.ate:
                if p.estado == 'caido':
                    self.renascer_pedestre(p, 45, 90)
                p.estado = 'normal'
            if p.estado == 'caido':
                p.ente.mostrar(True)
                p.ente.por(p.x, .34, p.z, p.ente.r.angle * math.pi / 180, 1.5)
                continue
            vel = p.vel * (3.2 if p.estado == 'fugindo' else 1)
            p.s += p.dir * vel * dt
            p.fase += vel * dt * (3 if vel < 3 else 2)
            x, z, tx, tz = p.ponto()
            X, Z = mundo(x, z)
            dx, dz = X - self.px, Z - self.pz
            d = math.hypot(dx, dz)
            if v and v.tipo != 'heli' and d < 2.2 and abs(v.v) > 4:        # atropelado
                p.x, p.z = X, Z
                self.derrubar(p)
                self.sons.tocar('soco')
                self.crime(1, 1)
                continue
            if not v and d < .7:
                k = (.7 - d) / (d or 1)
                self.px, self.pz = self.px - dx * k, self.pz - dz * k
            p.x, p.z = X, Z
            perto = d < 100
            p.ente.mostrar(perto)
            if perto:
                p.ente.por(X, .14 + abs(math.sin(p.fase)) * .04, Z, rumo(x, z, tx, tz), 0,
                           math.sin(p.fase) * (.95 if p.estado == 'fugindo' else .55))

    # ------------------------------------------------------------ missões
    def ponto_rua(self, dmin, dmax):
        for _ in range(200):
            a, b = random.randint(-N + 1, N - 1), random.randint(-N + 1, N - 1)
            d = random.choice([(1, 0), (0, 1)])
            t = random.uniform(16, B - 16)
            X, Z = mundo(a * B + d[0] * t + d[1] * 2.9, b * B + d[1] * t - d[0] * 2.9)
            if tem_rua(a, b, *d) and dmin < math.hypot(X - self.px, Z - self.pz) < dmax:
                return (X, Z)
        return mundo(30, 2.9)

    def etapa(self, texto, alvo, raio=4.0, exige=None, tempo=None, mantem=False, parar=False, tipo='ir'):
        return dict(texto=texto, alvo=alvo, raio=raio, exige=exige, tempo=tempo, mantem=mantem, parar=parar,
                    tipo=tipo)

    def nova_missao(self):
        if self.capitulo < len(HISTORIA):
            self.missao_historia()
            return
        n = self.n_missao % 8
        nivel = 1 + self.n_missao // 8
        prazo = lambda a, b: int(math.dist(a, b) * 1.4 / 9) + max(18, 34 - nivel * 4)
        pizza = mundo(30, -2.9)
        eu = (self.px, self.pz)
        if n == 0:
            self.titulo, premio = 'PRIMEIROS PASSOS', 50
            et = [self.etapa('Vá até o seu carro vermelho e toque em ENTRAR', self.meu_carro, 4, tipo='entrar'),
                  self.etapa('Dirija até o POSTO', mundo(-30, -2.9), 6, 'veiculo')]
        elif n == 1:
            self.titulo, premio = 'ENTREGA DE PIZZA', 150 * nivel
            casa = self.ponto_rua(120, 260)
            gx, gz = grade(*casa)
            if gz % B < 9 or gz % B > B - 9:
                porta = mundo(gx, round(gz / B) * B + 7.8)
            else:
                porta = mundo(round(gx / B) * B + 7.8, gz)
            et = [self.etapa('Busque a pizza na PIZZARIA', pizza, 6),
                  self.etapa('Leve a pizza até a rua do cliente', casa, 7, 'veiculo', prazo(pizza, casa)),
                  self.etapa('Desça e entregue a pé na calçada', porta, 2.5, 'ape', mantem=True)]
        elif n == 2:
            self.titulo, premio = 'TAXISTA', 220 * nivel
            de = self.ponto_rua(70, 160)
            para = self.ponto_rua(180, 360)
            et = [self.etapa('Pare o carro ao lado do passageiro', de, 6, 'carro', parar=True, tipo='passageiro'),
                  self.etapa('Leve o passageiro ao destino', para, 7, 'carro', prazo(de, para), parar=True)]
        elif n == 3:
            self.titulo, premio = 'CORRIDA DE MOTO', 300 * nivel
            et = [self.etapa('Pegue qualquer moto e toque em ENTRAR', None, tipo='entrar_moto')]
            a, b, d = 0, 0, (1, 0)
            pontos = []
            for k in range(7):
                opcoes = [o for o in (d, (d[1], -d[0]), (-d[1], d[0])) if tem_rua(a, b, *o)]
                d = random.choice(opcoes) if opcoes else (-d[0], -d[1])
                a, b = a + d[0], b + d[1]
                pontos.append(mundo(a * B, b * B))
            total = int(len(pontos) * B / 11) + max(14, 30 - nivel * 4)
            largada = mundo(0, 0)
            et.append(self.etapa('Vá de moto até a largada na PRAÇA', largada, 7, 'moto'))
            for k, p in enumerate(pontos):
                et.append(self.etapa('Checkpoint %d de %d' % (k + 1, len(pontos)), p, 7, 'moto',
                                     total if k == 0 else None, mantem=k > 0))
        elif n == 5:
            self.titulo, premio = 'ACERTO DE CONTAS', 350 * nivel
            livres = [k for k, g in enumerate(self.donos) if g is not None]
            k = min(livres or range(len(TERRITORIOS)),
                    key=lambda k: math.dist(mundo((TERRITORIOS[k][2] + 1) * B, (TERRITORIOS[k][3] + 1) * B), eu))
            nome, _, i, j = TERRITORIOS[k]
            centro = mundo((i + 1) * B, (j + 1) * B)
            if livres:
                et = [self.etapa('Vá até %s' % nome, centro, 45),
                      self.etapa('Derrube 3 da gangue (compre uma arma antes)', centro, tipo='derrotar',
                                 mantem=True)]
                et[1]['quantos'] = 3
            else:
                et = [self.etapa('A cidade é sua: visite %s' % nome, centro, 45)]
        elif n == 6:
            self.titulo, premio = 'CORREIO AÉREO', 450 * nivel
            et = [self.etapa('Pegue o avião (aeroporto) ou o helicóptero', mundo(150, 20), tipo='voar')]
            rota = [mundo(x, z) for x, z in ((150, 150), (30, 210), (-150, 90), (-90, -90), (90, -150))]
            for k, p in enumerate(rota):
                et.append(self.etapa('Passe voando pelo ponto %d de 5' % (k + 1), p, 18, 'ar',
                                     150 if k == 0 else None, mantem=k > 0))
        elif n == 7:
            self.titulo, premio = 'FUGA', 400 * nivel
            et = [self.etapa('Despiste a polícia! Fuja ou repinte na OFICINA', mundo(-30, 3.0), tipo='despistar')]
        else:
            self.titulo, premio = 'ENCOMENDAS PERDIDAS', 200 * nivel
            cx, cz = 1 * B + B / 2, 1 * B + B / 2
            centro = mundo(cx, cz - 16)
            locais = [mundo(cx + dx, cz + dz) for dx, dz in ((-8, -8), (9, -7), (-9, 9), (8, 10), (0, 18))]
            et = [self.etapa('Vá até o PARQUE (marcado no mapa)', centro, 9),
                  self.etapa('Desça e recolha as 5 encomendas a pé', locais, 1.6, 'ape', 70, tipo='coletar')]
        premio = int(premio * (1 + self.estat['respeito'] / 200))      # respeito paga melhor
        self.etapas, self.premio = et, premio
        self.relogio_missao = None
        self.avisar('NOVA MISSÃO\n%s  -  R$ %d' % (self.titulo, premio))
        if self.em_historia:
            self.fila_cena = ((3.5, 2.5, 0.0, 12, 7, 6, 2.6, 'CAPÍTULO %d\n%s' % (self.capitulo + 1, self.titulo)),)
        self.iniciar_etapa()

    def iniciar_etapa(self):
        e = self.etapas[0]
        if e['tipo'] == 'derrotar':
            e['base'] = self.abatidos
            for _ in range(min(3, e['quantos']) if 'bando' in e else 0):
                self.novo_bandido(e['bando'], True)
        elif e['tipo'] == 'despistar':
            self.crime(3)
        elif e['tipo'] == 'apagar':
            self.encerrar_alvos()
            self.criar_incendio(e['alvo'])
        elif e['tipo'] == 'perseguir':
            self.encerrar_alvos()
            self.criar_suspeito()
        if e['tempo']:
            self.relogio_missao = float(e['tempo'])
        elif not e['mantem']:
            self.relogio_missao = None
        if e['tipo'] == 'coletar':
            e['faltam'] = list(e['alvo'])
            for ente, p in zip(self.pacotes, e['faltam']):
                ente.mostrar(True)
                ente.por(p[0], .14, p[1], 0)
        if e['tipo'] == 'passageiro':
            X, Z = e['alvo']
            gx, gz = grade(X, Z)
            dx = gx - round(gx / B) * B
            dz = gz - round(gz / B) * B
            if abs(dx) < abs(dz):
                p = mundo(round(gx / B) * B + math.copysign(7.2, dx), gz)
            else:
                p = mundo(gx, round(gz / B) * B + math.copysign(7.2, dz))
            self.passageiro.mostrar(True)
            deitado = e.get('deitado')
            self.passageiro.por(p[0], .34 if deitado else .14, p[1], math.atan2(X - p[0], Z - p[1]),
                                1.5 if deitado else 0.0)

    def alvo(self):
        """Posição (x, z) do objetivo atual, para o feixe e o minimapa."""
        if self.casa_gps:
            return self.casa_gps
        if self.guerra:                       # marca o inimigo mais perto
            vivos = [b for b in self.bandidos if not b.caido]
            if vivos:
                b = min(vivos, key=lambda b: math.hypot(b.x - self.px, b.z - self.pz))
                return (b.x, b.z)
        if not self.etapas:
            return None
        e = self.etapas[0]
        a = e['alvo']
        if e['tipo'] == 'pegar':
            v = next((v for v in self.veiculos if v.tipo == e['quer'] and not v.morto), None)
            return (v.x, v.z) if v else None
        if e['tipo'] == 'entrar_moto':
            motos = [v for v in self.veiculos if v.tipo == 'moto']
            if not motos:
                return None
            v = min(motos, key=lambda v: math.hypot(v.x - self.px, v.z - self.pz))
            return (v.x, v.z)
        if e['tipo'] == 'entrar':
            return (a.x, a.z)
        if e['tipo'] == 'perseguir':
            return (self.suspeito.x, self.suspeito.z) if self.suspeito else None
        if e['tipo'] == 'despistar' and not self.procurado:
            return None
        if e['tipo'] == 'coletar':
            return min(e['faltam'], key=lambda p: math.dist(p, (self.px, self.pz))) if e['faltam'] else None
        return a

    def passo_missao(self, dt):
        if not self.etapas:
            self.espera_missao -= dt
            if self.espera_missao <= 0:
                if self.servico:
                    self.novo_servico()
                else:
                    self.nova_missao()
            return
        e = self.etapas[0]
        v = self.veiculo
        ex = e['exige']
        ok_modo = (ex is None or (ex == 'ape' and not v) or (ex == 'veiculo' and v and v.y < 2) or
                   (ex == 'carro' and eh_carro(v)) or (ex == 'moto' and v and v.tipo == 'moto') or
                   (ex == 'ar' and v and v.tipo in ('heli', 'aviao') and v.y > 3))
        feito = False
        if 'bando' in e and not (v and v.y > 3) and \
                sum(not b.caido for b in self.bandidos) < min(3, e['quantos'] - self.abatidos + e['base']):
            self.novo_bandido(e['bando'], True)           # o bando sumiu antes da hora: chegam mais
        if e['tipo'] == 'pegar':
            feito = v is not None and v.tipo == e['quer']
        elif e['tipo'] == 'entrar':
            feito = v is not None
        elif e['tipo'] == 'entrar_moto':
            feito = v is not None and v.tipo == 'moto'
        elif e['tipo'] == 'coletar':
            if ok_modo:
                for p in list(e['faltam']):
                    if math.dist(p, (self.px, self.pz)) < e['raio']:
                        e['faltam'].remove(p)
                        self.avisar('Encomenda %d de 5' % (5 - len(e['faltam'])), 1.5)
                for k, ente in enumerate(self.pacotes):
                    ente.mostrar(k < len(e['faltam']))
                    if k < len(e['faltam']):
                        ente.por(e['faltam'][k][0], .14, e['faltam'][k][1], self.tempo)
            feito = not e['faltam']
        elif e['tipo'] in ('derrotar', 'despistar', 'voar', 'apagar', 'perseguir'):
            feito = self.etapa_especial(e, dt)
        elif ok_modo and math.dist(e['alvo'], (self.px, self.pz)) < e['raio']:
            feito = not e['parar'] or abs(v.v) < 3
        if self.relogio_missao is not None:
            self.relogio_missao -= dt
        if feito:
            if e['tipo'] == 'passageiro':
                self.passageiro.mostrar(False)
                self.avisar('Passageiro a bordo!', 2)
            self.etapas.pop(0)
            if self.em_historia and e.get('fim_bloco') and self.etapas:
                self.parte += 1
                self.avisar('PONTO DE CONTROLE', 2)
                self.salvar()
            if self.etapas:
                self.iniciar_etapa()
            else:
                self.dinheiro += self.premio
                self.sons.tocar('moeda')
                if self.em_historia:
                    self.capitulo, self.parte = self.capitulo + 1, 0
                    self.avisar('CAPÍTULO CONCLUÍDO!\n+ R$ %d' % self.premio, 3.5)
                    self.fila_cena = ((3, -1.2, 1.2, 8, 8, 2.5, 4, 'CAPÍTULO CONCLUÍDO'),)
                    self.fim_missao(4)
                    if self.capitulo == len(HISTORIA):
                        self.falar('FIM DA HISTÓRIA', FIM)
                elif self.servico:
                    self.nivel_servico += 1
                    self.avisar('+ R$ %d' % self.premio, 2.5)
                    self.fim_missao(3)
                else:
                    self.avisar('MISSÃO CUMPRIDA!\n+ R$ %d' % self.premio, 3.5)
                    self.n_missao += 1
                    self.mudar_estat(respeito=3)
                    self.fim_missao(5)
                self.salvar()
        elif self.relogio_missao is not None and self.relogio_missao <= 0:
            self.servico = None
            self.avisar('TEMPO ESGOTADO\nTente de novo', 3.5)
            self.fim_missao(4)

    def fim_missao(self, espera):
        self.etapas, self.relogio_missao, self.espera_missao = [], None, espera
        self.em_historia = False
        self.passageiro.mostrar(False)
        for p in self.pacotes:
            p.mostrar(False)
        self.encerrar_alvos()

    # ------------------------------------------------------------ quadro a quadro
    def atualizar_vistas(self, camx, camz):
        """Só entram na placa as quadras próximas e que estão à frente da câmera."""
        fx, fz = math.sin(self.cam_yaw + self.cam_extra), math.cos(self.cam_yaw + self.cam_extra)
        gx, gz = grade(self.px, self.pz)
        ci, cj = int(gx // B), int(gz // B)
        main, faltando = [], []
        for i in range(max(-N, ci - 5), min(N, ci + 6)):
            for j in range(max(-N, cj - 5), min(N, cj + 6)):
                X, Z = mundo(i * B + B / 2, j * B + B / 2)
                d = math.hypot(X - self.px, Z - self.pz)
                if d > (215, 180, 150, 120)[self.qual]:
                    continue
                atras = d > 70 and (X - camx) * fx + (Z - camz) * fz < -20
                if (i, j) not in self.cidade.quadras:
                    faltando.append((atras, d, i, j))
                    continue
                if atras:
                    continue
                main.append((d, i, j))
        if faltando:
            atras, d, i, j = min(faltando)
            self.cidade.meshes(i, j)      # uma quadra nova por vez, para não travar
            if not atras:
                main.append((d, i, j))
            if len(faltando) > 1:
                self.t_vis = .08
        # fora do alcance de visão (215 m, com folga para não recarregar na borda): sai do cache
        for i, j in list(self.cidade.quadras):
            X, Z = mundo(i * B + B / 2, j * B + B / 2)
            if math.hypot(X - self.px, Z - self.pz) > (250, 215, 185, 155)[self.qual]:
                del self.cidade.quadras[(i, j)]
        main.sort(key=lambda q: int(q[0] // 30))     # faixas de 30 m: a ordem muda pouco
        refl = [(i, j) for d, i, j in main if d < 90]
        main = [(i, j) for _, i, j in main]
        chave = (tuple(main), tuple(refl))
        if chave != self.vistas:
            self.vistas = chave
            for g, lista in ((self.g_main, main), (self.g_refl, refl)):
                g.clear()
                for q in lista:
                    for mesh in self.cidade.quadras[q]:
                        g.add(mesh)

    def atualizar_sombras(self):
        """O mapa de sombras só é refeito quando o jogador anda 30 m."""
        sol = self.sol
        if (self.sombra_em and math.dist(self.sombra_em, (self.px, self.pz)) < 30
                and sum(a * b for a, b in zip(sol, self.sombra_sol)) > .9985):
            return
        self.sombra_sol = sol
        desl = (-sol[0] / sol[1], -sol[2] / sol[1])
        cx, cz = self.px, self.pz
        self.sombra_em = (cx, cz)
        centro = (cx + desl[0] * 6, cz + desl[1] * 6)
        gx, gz = grade(cx, cz)
        self.g_sombra.clear()
        for i in range(max(-N, int(gx // B) - 3), min(N, int(gx // B) + 3)):
            for j in range(max(-N, int(gz // B) - 3), min(N, int(gz // B) + 3)):
                X, Z = mundo(i * B + B / 2, j * B + B / 2)
                if math.hypot(X - cx, Z - cz) < 185:
                    for mesh in self.cidade.meshes(i, j):
                        self.g_sombra.add(mesh)
        dados = [float(centro[0]), float(centro[1]), float(desl[0]), float(desl[1])]
        self.rc3['vs_sombra'] = dados
        for rc in (self.rc, self.rc2):
            rc['fs_sombra'] = dados
        self.sfbo.ask_update()

    def passo_seguro(self, dt):
        try:
            self.passo(dt)
        except Exception as erro:
            try:
                with open('erro_jogo.txt', 'w') as arq:
                    arq.write(traceback.format_exc())
            except OSError:
                pass
            self.avisar('ERRO: %s' % erro, 8)

    def passo(self, dt):
        dt = min(dt, .05)
        self.tempo += dt
        w, h = Window.size
        tam = (int(w * self.escala), int(h * self.escala))
        if tam != self.ultimo_tam:
            self.ultimo_tam = tam
            self.fbo.size = tam
            self.tela.texture = self.fbo.texture
            d = 4 if self.qual == 1 else 2
            self.refl.size = (tam[0] // d, tam[1] // d)
            self.liga_refl.texture = self.refl.texture
            self.rc['res'] = [float(tam[0]), float(tam[1])]
        self.tela.size = (w, h)
        self.rede_passo(dt)
        if (self.painel and not self.cena) or self.mapa_aberto:        # jogo pausado
            self.sons.motor(False)
            for nome in ('sirene', 'chuva'):
                self.sons.manter(nome, False)
            if getattr(self.painel, 'cheio', False) and not self.mapa_aberto:    # menu de tela cheia
                self.painel.size = (w, h)
                self.camera_menu(w, h)
            self.layout(w, h)
            self.fbo.ask_update()
            return

        if self.orbitando:              # saiu do menu: a câmera volta para o jogador
            self.orbitando, self.cam_extra, self.t_vis = False, 0.0, 0.0
            self.eu.mostrar(not self.veiculo)
        if self.fila_cena and not self.cena:
            planos, self.fila_cena = self.fila_cena, None
            self.iniciar_cena(planos)
        if self.cena:                  # o mundo congela enquanto a câmera filma
            dt = 1e-4
        if self.lento > 0:
            self.lento -= dt
            dt *= .4
        self.passo_bichos(dt)

        # joystick
        self.joy = (0.0, 0.0)
        u = min(h, w * .6)
        base, bola = (u * .26, u * .26), None
        for q in self.toques.values():
            if q[0] == 'joy' and not self.veiculo:
                base = q[1]
                dx, dy = (q[2][0] - q[1][0]) / (u * .13), (q[2][1] - q[1][1]) / (u * .13)
                m = max(1.0, math.hypot(dx, dy))
                self.joy = (dx / m, dy / m)
                bola = (base[0] + dx / m * u * .13, base[1] + dy / m * u * .13)
        if self.veiculo:
            self.joy_aro.circle = (-999, -999, 1)
            self.joy_bola.pos = (-999, -999)
        else:
            r = u * .06
            bola = bola or base
            self.joy_aro.circle = (base[0], base[1], u * .15)
            self.joy_bola.pos, self.joy_bola.size = (bola[0] - r, bola[1] - r), (r * 2, r * 2)

        if self.veiculo:
            self.passo_dirigindo(dt)
        else:
            self.passo_a_pe(dt)
        self.passo_clima(dt)
        self.passo_transito(dt)
        self.passo_capotagem(dt)
        self.passo_pedestres(dt)
        self.passo_policia(dt)
        self.passo_efeitos(dt)
        self.passo_agua(dt)
        self.passo_objetos(dt)
        self.passo_conteudo(dt)
        self.passo_missao(dt)
        self.passo_sons()
        if not self.veiculo and self.vida < 25:
            self.vida = min(25.0, self.vida + 1.5 * dt)
        for tipo, pos, veic, ente in self.lojas:
            mostra = math.dist(pos, (self.px, self.pz)) < 90 and veic == (self.veiculo is not None)
            ente.mostrar(mostra)
            if mostra:
                ente.por(pos[0], 0, pos[1], 0)
                ente.e.xyz = (1.6, .7, 1.6) if veic else (.8, .5, .8)

        # personagem, poeira e feixe
        v = self.veiculo
        if not v:
            self.desenhar_eu()
            self.corpo()
            self.poeira.por(0, 0, 0, 0)
        else:
            self.poeira.por(v.x, 0, v.z, v.yaw, 0,
                            1.0 if abs(v.v) > 13 and v.tipo not in ('heli', 'barco') and v.y < .5 else 0.0)
        a = self.alvo()
        self.feixe.mostrar(a is not None)
        if a:
            self.feixe.por(a[0], 0, a[1], self.tempo * 2)

        # câmera
        if v:
            self.cam_yaw += dif_ang(v.yaw, self.cam_yaw) * min(1, 5 * dt)
            if not any(q[0] == 'cam' for q in self.toques.values()):
                self.cam_extra *= max(0.0, 1 - 2.2 * dt)
            dist, alt = {'heli': (13.0, 5.5), 'aviao': (14.0, 5.0), 'bombeiro': (12.0, 5.2), 'barco': (10.0, 4.2), 'bike': (5.5, 2.8),
                         'moto': (6.4, 3.0)}.get(v.tipo, (8.6, 3.9))
        else:
            dist, alt = (8.0, 3.2) if self.salto else (2.6, 2.15) if self.mirando else (4.8, 2.6)
        yaw = self.cam_yaw + self.cam_extra
        fx, fz = math.sin(yaw), math.cos(yaw)
        livre = dist
        for k in range(2, 11):          # a câmera não atravessa prédios
            d = dist * k / 10
            gx, gz = grade(self.px - fx * d, self.pz - fz * d)
            voando = self.py if self.salto else v.y if v and v.tipo in ('heli', 'aviao') else None
            casa = voando is None and casa_em(gx, gz, 5.3, 4.4)
            if casa and abs(gx - casa[0]) < 1.1 and gz < casa[1]:       # pela porta pode
                casa = None
            if casa or self.cidade.altura_em(gx, gz) > (1 if voando is None else voando + 1.5):
                livre = dist * (k - 1) / 10 - .3
                break
        livre = max(1.6, livre)
        incl = (math.cos(self.cam_pitch), math.sin(self.cam_pitch))
        camx, camz = self.px - fx * livre * incl[0], self.pz - fz * livre * incl[0]
        if self.mirando and not v:          # câmera por cima do ombro
            camx, camz = camx + math.cos(yaw) * .65, camz - math.sin(yaw) * .65
        camy = alt - (dist - livre) / dist * alt * .25 + (max(0.0, v.y) if v else max(-.9, self.py))

        camy += chao_mundo(self.px, self.pz)
        camy = max(camy - incl[1] * livre, chao_mundo(camx, camz) + .5)

        aqui = None if v or self.salto else casa_em(*grade(self.px, self.pz), 5.0, 4.0)
        luz_casa = [0.0, 0.0, 0.0, 0.0]
        if aqui:
            cx, cz = aqui
            perto = 0.0                       # o mais longe que dá para ficar sem atravessar a parede
            while perto < 3.6 and casa_em(*grade(self.px - fx * (perto + .15), self.pz - fz * (perto + .15)), 4.6, 3.6):
                perto += .15
            camx, camz = self.px - fx * perto, self.pz - fz * perto
            X, Z = mundo(cx, cz)
            base = terreno(cx, cz)
            camy = base + 2.5
            olhar = max(0.0, math.atan2(1.5, max(perto, .2)) - .42)     # quanto mais perto, mais olha para baixo
            arfa = max(-1.2, min(.3, self.cam_pitch) - olhar)
            incl = (math.cos(arfa), math.sin(arfa))
            luz_casa = [float(X), float(base + 2.6), float(Z), 1.0]

        quadro = self.cena and self.quadro_cena()
        if quadro:
            camx, camy, camz, yaw, arfa = quadro
            incl, fx, fz = (math.cos(arfa), math.sin(arfa)), math.sin(yaw), math.cos(yaw)

        self.t_vis -= dt
        if self.t_vis <= 0:
            self.t_vis = .2
            self.atualizar_vistas(camx, camz)
        if self.qual < 2:
            self.atualizar_sombras()

        for rc in (self.rc, self.rc2):
            rc['casaLuz'] = luz_casa
            rc['vs_chuva'] = 0.0 if aqui else float(self.chuva)       # não chove dentro de casa
            rc['cam'] = [float(camx), float(camy), float(camz)]
            rc['olho'] = [float(camx), float(camy), float(camz)]
            rc['rot'] = [math.cos(yaw), math.sin(yaw)]
            rc['incl'] = list(incl)
            rc['asp'] = float(w / h)
            rc['tempo'] = float(self.tempo % 100)
            rc['fs_tempo'] = float(self.tempo % 100)
            farois = v is not None and v.tipo not in ('bike', 'heli', 'aviao') and self.noite > .05 and not v.morto
            rc['farolOn'] = 1.0 if farois else 0.0
            if farois:
                rc['farol'] = [float(v.x), float(v.z), math.sin(v.yaw), math.cos(v.yaw)]
        sol = self.sol
        frente = sol[0] * fx + sol[2] * fz
        lx = sol[0] * fz - sol[2] * fx
        cima = sol[1] * incl[0] - frente * incl[1]
        frente = frente * incl[0] + sol[1] * incl[1]
        fr = max(frente, .12)
        self.pos_fx['solPos'] = [.5 + .75 * lx / (fr * w / h), .5 + .5 * (cima * 1.5 + fr * .22) / fr]
        self.pos_fx['incl'] = list(incl)
        self.pos_fx['solForca'] = float(max(0.0, min(1.0, frente * 2)))
        self.pos_fx['giro'] = [fz, fx]
        self.pos_fx['prop'] = float(w / h)
        self.pos_fx['relogio'] = float(self.tempo % 600)
        if self.qual < 2:
            self.refl.ask_update()
        self.fbo.ask_update()

        # textos (redesenhar texto é caro: 10 vezes por segundo bastam)
        if self.tempo >= self.t_hud:
            self.t_hud = self.tempo + .1
            self.textos_hud(a, v)
        self.layout(w, h)
        self.desenhar_minimapa(w, h, self.px, self.pz, v.yaw if v else self.pyaw)

    def textos_hud(self, a, v):
        gx, gz = grade(self.px, self.pz)
        tipo = tipo_quadra(int(gx // B), int(gz // B))
        local = 'MAR' if em_agua(gx, gz) else NOMES.get(tipo) or BAIRROS.get(tipo, '')
        self.l_grana.text = 'R$ %d   %02d:%02d' % (self.dinheiro, int(self.hora), int(self.hora * 60) % 60)
        if self.etapas:
            txt = '%s\n%s' % (self.titulo, self.etapas[0]['texto'])
            if a:
                txt += '  (%d m)' % math.dist(a, (self.px, self.pz))
            if self.relogio_missao is not None:
                txt += '\nTempo: %d s' % math.ceil(max(0, self.relogio_missao))
        else:
            txt = 'Explore a cidade...'
        self.l_missao.text = txt
        if v:
            estado = '%d km/h   %s   motor %d%%' % (abs(v.v) * 3.6, local, max(0, v.hp))
            if v.tipo in ('heli', 'aviao'):
                estado = '%d km/h   altura %d m   motor %d%%' % (abs(v.v) * 3.6, v.y, max(0, v.hp))
        else:
            estado = local
        self.l_info.text = estado + self.texto_amigos()


class CidadeApp(App):
    def build(self):
        return Jogo()

    def on_pause(self):
        self.root.sons.calar()          # nada tocando com o jogo minimizado
        self.root.salvar()
        return True

    def on_stop(self):
        self.root.salvar()

    def on_resume(self):
        self.root.sombra_em = None      # redesenha o mapa de sombras


# a sua gravação do motor (OGG em texto; não precisa mexer)
MOTOR_GRAVADO = (
    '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'
    'E0UAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABxNAzTP'
    'AzTPAwAAAAAAAADL8wBPFAHPEwEAAAAAAABA8zzAE0XAE0UAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABAAABDgAAARZCoSErAoA4AQCHJEGSIEnQ'
    'NIBkWdA0aBpMEyBZFjQNmgbTBAAAAAAAAAAAAEDyNGgaNA2iCJA0D5oGTYMoAgAAAAAAAAAAACBpGjQNmgZRBEiaBk2DpkEUAQAA'
    'AAAAAAAAANBME6IIUYRpAjzThChCFGGaAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIAAAIABBwCAABPKQKEhKwKAOAEAh6JYFgAAOJJj'
    'WQAA4DiSZQEAgGVZoggAAJaliSIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAgAAAgAEHAIAAE8pAoSErAYAoAACHolgWcBzLAo5jWUCSLAtgWQDNA2gaQBQBgAAAgAIHAIAAGzQlFgcoNGQlABAF'
    'AOBQFMvSNFHkOJalaaLIkSxL00SRZWma55kmNM3zTBGi53mmCc/zPNOEaYqiqgJRNE0BAAAFDgAAATZoSiwOUGjISgAgJADA4TiW'
    '5Xmi6HmiaJqqynEsy/NEURRNU1VVleNolueJoiiapqqqKsvSNM8TRVE0TVVVXWia54miKJqmqrouPM/zRFEUTVNVXRee53miKIqm'
    'qaquC1EURdM0TVVVVdcFomiapqmqquq6QBRF0zRVVVVdF4iiKJqmqqqu6wLTNE1VVVXXlV2Aaaqqqrqu6wJUVVVd13VlGaCqquq6'
    'rivLANd1XdeVZVkG4Lqu68qyLAAA4MABACDACDrJqLIIG0248AAUGrIiAIgCAACMYUoxpQxjEkIKoWFMQkghZFJSKimlCkIqJZVS'
    'QUilpFIySi2lllIFIZWSSqkgpFJSKQUAgB04AIAdWAiFhqwEAPIAAAhjlGKMMeckQkox5pxzEiGlGHPOOakUY84555yUkjHnnHNO'
    'SumYc845J6VkzDnnnJNSOuecc85JKaV0zjnnpJRSQugcdFJKKZ1zDkIBAEAFDgAAATaKbE4wElRoyEoAIBUAwOA4lqVpnieKpmlJ'
    'kqZ5nueJpqpqkqRpnieKpqmqPM/zRFEUTVNVeZ7niaIomqaqcl1RFEXTNE1VJcuiaIqmqaqqC9M0TdNUVdeFaZqmaaqq68K2VVVV'
    'Xdd1Yduqqqqu68rAdV3XdWUZyK7ruq4sCwAAT3AAACqwYXWEk6KxwEJDVgIAGQAAhDEIKYQQUsggpBBCSCmFkAAAgAEHAIAAE8pA'
    'oSErAYBUAACAEGuttdZaaw1j1lprrbXWEuestdZaa6211lprrbXWWmuttdZaa6211lprrbXWWmuttdZaa6211lprrbXWWmuttdZa'
    'a6211lprrbXWWmuttdZaa6211lprrbXWWmuttdZaa6211lprrbVWACB2hQPAToQNqyOcFI0FFhqyEgAIBwAAjEGIMegklFJKhRBj'
    '0ElIpbUYK4QYg1BKSq21mDznHIRSWmotxuQ55yCk1FqMMSbXQkgppZZii7G4FkIqKbXWYqzJGJVSai22GGvtxaiUSksxxhhrMMbm'
    '1FqMMdZaizE6txJLjDHGWoQRxsUWY6y11yKMEbLF0lqttQZjjLG5tdhqzbkYI4yuLbVWa80FAJg8OABAJdg4w0rSWeFocKEhKwGA'
    '3AAAAiGlGGPMOeeccw5CCKlSjDnnHIQQQgihlFJSpRhzzjkIIYRQQimlpIwx5hyEEEIIpZRSSmkpZcw5CCGEUEoppZTSUuuccxBC'
    'CKWUUkopJaXUOecghFBKKaWUUkpKLYQQQiihlFJKKaWUlFJKIYRQSimllFJKKamllEIIpZRSSimllFJSSimFEEIppZRSSimlpJRa'
    'K6WUUkoppZRSSkkttZRSKKWUUkoppZSSWkoppVJKKaWUUkopJaXUUkqllFJKKaWUUkpLqaWUSimllFJKKaWUlFJKKaVUSimllFJK'
    'KSml1FpKKaWUSimllFJaaymlllIqpZRSSimltNRaay21lEoppZRSSmmttZRSSimVUkoppZRSAADQgQMAQIARlRZipxlXHoEjChkm'
    'oEJDVgIAZAAADKOUUkktRYIipRiklkIlFXNQUooocw5SrKlCziDmJJWKMYSUg1QyB5VSzEEKIWVMKQatlRg6xpijmGoqoWMMAAAA'
    'QQAAgZAJBAqgwEAGABwgJEgBAIUFhg4RIkCMAgPj4tIGACAIkRkiEbEYJCZUA0XFdACwuMCQDwAZGhtpFxfQZYALurjrQAhBCEIQ'
    'iwMoIAEHJ9zwxBuecIMTdIpKHQgAAAAAQAMAPAAAJBtAREQ0cxwdHh8gISIjJCUmJygCAAAAAGAGAB8AAEkKEBERzRxHh8cHSIjI'
    'CEmJyQlKAAAggAAAAAAACCAAAQEBAAAAAIAAAAAAAQFPZ2dTAADAvgAAAAAAAK02kyQCAAAARpsd3lM7PP8G/vj2/f8A/wzx/wj3'
    '+/8H+fr/BPv8/wT/A/8F/xD/Bv8a/w3/Cf8F9Pr/E/8H/w7/CP8p/yD/Dv7/B/8I/wr/FP8D/xD/EP8U/v8X/wr/DNyiSb2hYcHU'
    'rkk/onWAvaayLBNVPHeAKzK6ARuO5BCJMCQSHYjuCtdMu8CxbaR9ff07y7eGUhj7VgMA1LKJm3hEXy4bi1HXgfc6vYhMYdXiDlDj'
    '2+QUCfuyoup3KLVCgobuvjQuragVYyNCheBuIOEwDGOgoGMAWkrmcSmSrrR84An1NCwlk0QpLCv1n7InUntQ8gMAiMyQImdLki1z'
    'mGIzwzKESEXcDQIAAAAgNQUSiGaZhvbYDWKSxoKRmZkvq37ViPMqGflcxR+sjhIjP6et9qmhaBLa6jp0JDT0NjbIYzkjY1zumFWM'
    'B3kUCIEHmUYEXQggQ3QmkS18QPKIMElACeJEkbITLGpQgEHEZg862TGz7cnbGQVV0V12BljYkB2FRbnkIaXyJo2kzmk8jRehq45r'
    'ENQE7gIksoiAajNfERD3gkDgr4bQuSB7h9tJFOMXmzcG6fbpgCDJBMbdHQD2AkLgwJjVavvfrGL8E5kAuJAChyBLgaTnbkQAXksG'
    'ukb6JL4Eb6gnJrdkIEuoQ3zgmKmZvAVORRDHA9jNZSuWTZOtxBDSEmpiAAAAAJtVJTW3a82FNATlqBrludFYSBJSg/xRFmLa52sa'
    'neYMlwij2DSCULbTQgQSDiV6ZE0JKSjoZmLI6gdxxfaiQGHoROykRKQAL2DTCJkBwpoV00B7aSpSS1TCO0gth6OBHmXQF0TXtnzu'
    's0RDWsihocBdHS2pBLOCsRjI7HY/jVMwIoFaCzceeRonb9M4mtwrfckDBC5uW92Q7ni0dW4yL4aVJYNRF2uflN8ekxmVzQhwdnfm'
    'HjLuxBWXHBoMGMuOEmB19bQzUmzbG+Zp5QJ+O6YmZlMXdL6GsIdKbsfUp2IbE3S+hrAHii+FNEMkUVZwNgkmp2pUFZ2AlXBjAAAA'
    'gJjUUNbxya5U5IRcgkNxdM0UERW1aKx2htW106hsvTzIKqxAaXBEITTqBoqoJCEScBeHXrJkFiIIwpJIp0CEbRQQCNxmCGRTEKbc'
    'BFjlVCIKY7GaaQFDG0osSrRi7OYpXU1/AdQ1Ve5SUiuJAARrmCUyxqUiZ26tSRTJQxrUvYAjIgTFKOWsCA2ikgYHlTHggQgFVSPF'
    'Ke39OHz6ZPt9BXvga4xebSLt1X/y09kdluxyeZ2lo9kiUHgHybWz3IGCEBkZ2xEGDn47ZrTEdeI30RORPULkVkxpSvgk/sIT7AGT'
    'OywRYKSNmx1sTDWZHBHlnhQAAACAo3NQb/dprW53bEpNUW9409uK0XcesjRIzjCwz65FGAwiSAa9F4YwjEREocmYLSmwwQQFwnIX'
    'KSDPMCI0UQCkAVCDOwDYWLJcMg5JEJmVaMCEmEQAoMBMOB6EW4ODO8wOIQ4IpbFcDIFHMHhUI4bVVTWV9hpTiJpSdlNFZSA0EkEy'
    'uCbjRcgFDdmSDLb0BNgGBdZqSUY4yWmuI7qGTCgtO0dOQl4GWLsXjKzrwbIjsCzjQFgKUceyCGPjgCiGfUnAgBZ2AgAAAJ5LFqxE'
    '+uLCG+ppZJYMcY2JxaJ5Qj0evsB09IjMCHZupqqqGDaQIDffDgAAAIAGW/2/1e3zoWuGYa9OamHbfsfI0DwRNTIsRlTeaBNAkZyZ'
    'BFmsoghA9ZR2TieIIWRglkndUgptZPIDIUWcNIDpKilMSJIAgUqKG+hyCgQLxFYPgBA0CcCAjczqduygMYSCIBFIMZ6wq1gNxQoW'
    '5IrbChxFqK0uIFAlCYkCkKreXA4GQ0rLEBQQMgI4HhssAJYzMzV58udZnM99v39nG6Qpp6bSLZ1Jf8ygJUEuCchgbFhFaJLhZYss'
    'wBDivbaAiFqKXNjrfsUQAMjPV71xawA+W8ayxNSSf+EN9TQyW8aihmryL9xQT0/eCfUWRcgogH6/xUyZa1XMYIsY5M2MAQAAQKPS'
    'fAs5xK/YolJIkxtHrdWdNFMXKcibNbvYjkRkWwV4BShYitAbY/DImEDowId9DtYqCJBAHhCpAMUiDBpzBpjURL1MVyZSb6N4DFjG'
    'ihGIrMJoEjACa9ZKazWgMIinAhcqTqwI4oFMHreiTZUbOxip1lUEQAkCjEqszNXJJzeU0MQMZAXGDQYQJLPSBmxkJHP7Sicge/Z8'
    'wYSxtdLUohvWV3y3ERzF6GoD20kGF1txY9ryzgptaEA2AmnXCizLANi2DasExt2d8OVboQC+W5ayx2gTHjgG4no+3C1LXWOiCQ/J'
    'E1E9lrxTUluIFEGCCGdyYHCKzTOxTJBI+DYMAAAAhlIrITpPbVSNkUXjxBoNamsN8XhC3JcIsUf1vdQDGPZG07HGBGuzwGAsAkWM'
    'AVgli1VKpBQDfMJuw92Ka9EmoKDaBsC2wDRLmLJgOk7Ct+/oDBvetKqRMUommagdGQoI2kBFFPXQdNQQ0jhka5Q446Z1MMXyRFG4'
    'v6ZrRSGMkVJ6tXHlNj/l7fIx8z4BW6gqxEJ4ISVyH2hknuE34BhEdNnZ1GKNK+e3ae8J8wuw6qx7K8t9Z137AJIM3grSdFkhAt8i'
    'MIAipmkhiupZE8MWxnv2HQRYBhx+Swa6J+sTBMcI+1GyS6auJasJgm2iHp+8walCUCwJ0Q/m4BTLVmJZJWqEAAAAADW9q1PRVf0b'
    'kaBUKceSOgfDTMZUOnbsGBVVRkQg0NaEbcG4lqMOySaGo0ZGXQCbkFpXYXIRVbhSAFFQFZaFLUQ8gDEiEgBLhSlbcnAKdSLxcqCg'
    'gQALdNF4ZYVQay+rl44dsRC91N0aOWpSqsBeNCwipNGqIL3dGlhthycuNUjh5xA1J60EAYgcCFohLBDGuDEOweB4U01m1Apr4fm3'
    'Xi8vUhP+ZswU9rJvWTnD3LZIVqYWdYt/Lyw/BhZjwLJQMuAAHjw2vkTWwQvHgHp4ukuWskT44kP0NKKenlzcIdZ5BSgOy+SqVJRB'
    'tKMAAAAgEsX5PzRYEhNsdedCnjGijWDfN5apDxqK0RYtvbN2v1UfOVrzcnsXUInlBilUstAlVKFRqKID1sRCYSXPo5BJYnYZoana'
    'BYmNrBufkZWrM4CQ9jgE11vyFx8mRWrqmtvKRKsTx0TyLv6w4i3Q0IdLT4QDEqJ1JiEcQS6GNSsEAXJg2uGIIZ6BwimBMylUq3oQ'
    'QE9Ub65qKpQgEiRNk7GIbQtsZGcbsMDgZwlMXrWvmde1yTOhM2XHTOZTVS2XW4h4rhvJ2KsBWatlAdoHsOmtJ2Ro1qBGFgPBgia+'
    'C2YiRcbFJRsW6uFIb1jIFBkPl2paqCfTmw0SNoKt2JiqKpYJBnloKwAAADioinjTisW1O6QWLZLVT6rhpOTTQWdMk0z21ophVS2E'
    'SLqk2YJCsekapJVmTYGFChwhOxEObDSgJBQZBWvHlaFAgQWBBQbIReHgcRaQWITlBiBhUBotMmTM4jlKdXJ3TFXg0Go8IoDJC3XJ'
    '61KzhA7ItbQ2TowkVCFtAKqi7AZACZ34rIxKsZMUkAlhu5AbuBBN6Jv7IJOgfJ3TJS+mt9PMmy06YX/jZCdxm2G8kfprCmsuPKts'
    'xXwWklcAEdgyGINEY8vaIUQAOPUAvvuVpSSLiwc21OPo7lfGmOQXD2yoHb3ZIcG7pmtVpcGmoiMaiuQWAwAAQNyuuNV0Fa9i9dLQ'
    'UDTNZj30DtIX21pCT5pa2YzOvN+91KqJPaPza+kRYYeOCWDwAEBoZAgXmBFAYNoMCjOAuFZwYBAKDJQRZARjBZ0GRA0OsTADLMVC'
    '+tdO6SWKbSwrntKoDQvxhIAiWqn8OAjXg72iThzLILGm02DhJeMnKaAL7aYwQ0wCK8CKAQPLC/C6tL2Kax3ZubXXMXm5DyCEhSKZ'
    '21NljQtJFQgpthEWIAAiGRn8+ePzXgASbIFZFQiBNmSM9SJuEEiSI8YYlIoKZwOeG5YsRujFh2wjtS8lu2EpY/CLFzbYTXKlldJa'
    'lVnOSAxrTA6hWgEQAAA1X/fFSW1stFuDTzCVAR8sO4tlxpjWNSeZVQPTzBfbGZ3ZMFETwhqggnR6bccF2IEDNBI2YBqFLPKKZWit'
    '2C68NIZQIEeutAyhkwQDAV0AUgPyC9cHSdaaoQkB4wZJl1KVg963NkqvZcJLKVhKQYbTOBKWKEyEqYGOW6QceZmCVLQlS1UXZKHf'
    '1fL6xJDBvKLiox+JJkGbUJKEMTZj90l6u4JjDAAAYLnJxchSKEOoG2zL0MHCBqQQ0nNp48kdNatlMICB2GBBBMS2sQiRYjBItrpy'
    'gOFMI+f/BgQC/homQUuKCdhQD09awxxqsTEBG+wHyTuRM4RUZG1PIJijUo1KiY1seRIFAACAXLbmS3n5isaNos12ag0JMWOmM+KV'
    'aKiGrsKIurE9uJVCm1V9ExJLARNV9BonFO6qZWAhNiSsEgNgCOT24CmkGAR2YCAxZmkARKQKJAjTrFWSIUFapRoaAEiDDCwIi7hW'
    'tAYJilpJtrIqANmmO6l1AUYJNIM7HcmpyHSOW6ThGiFwnCAaINFaiSRXIh0OuZA+TCXIMoLAFpgVDGCbbJllmnXPP5qNW92ADYCy'
    'mU/x2zZih8dQGnxz62ULNZ+9UVPBRpZPd5awNjmsqwEBXivGpsTWwQMH7IfIrBjLGhmT+MAUjP0w8paoFklENY5gg1mZbeZuNrFE'
    'nhIFAAAAv5tyslPeOJ5ddF6xN2jd5+a4WTODtqd7DWLH2E5XqO4t5WBLTdtZOOiLJAQC4iIAYwkwbiLESKhkFygrHEGz9RG5wRIr'
    'D5A2yNdgAYQmq0BGpipekLVUkVd2yUhAgQeWIqJyN32bqKfdgpDdvhAT3MNhQCgXTIyZH95LGR9JhFZsZGA1Us5qQ5oujNxNnq4O'
    'OBwWWgZxjAGMFMVoVU+/0yeBL2QnLFcRfcxCsgy+aMG3Ut2G0DUoNmhC9pJbgEdoNWJy+HZf/i0fAF5LxqLGxFI/RMeC/TiMHUOW'
    'kvnESzARsh9GPpAztERmmSIghaGiwFa50hw5JUlQjQAAAMAGxNxv/enbNVM0mWi0v962ptCTYbel1TEkos0RlgrsmN7IoQOMQktj'
    'yeFSBpnGqGNbGaRkGRUYrYgaWLBbYAKDMpQEbqHCprtEbJAhLhC9dOgECCHRmagkgGqz4izJzqPL1CMd3hU+yAm3eGmrppaz7GRA'
    'FAFlvI4CO1hMpCLQXqackI9EmVCltANCRGIOybsLF0FKkEwFsnvMBSIx/rVg0CnphaZItW7oZPreirbQ1ze8d+uR5KT+wbhAux8J'
    'i6rHKuZakwAChBFo9Rj75wBeS8a6ZBMNeEM9POktO+mTdPHADfal+EF69hA78+nOnQg4ehLIda1icyWWDUQ0UAQDYAAACw091zFt'
    'njxkIVQord18UzXZDVfDiuUoUzMhbgoJskTI4qGk5RY6IDkMcoIFC4UTrMbEcUXEwAAIG0cotGS7mghIBNiRYhAATiwajSY3lPwK'
    'aBYbsEgSMyFByLQZ+oAAVBbwZKRE8QyJkFdG4zLIljWdYiz32lLW1KfhM+TT8PCxxOkFSHWZxiCvPAkg9aYtWSAoZkJqIkseVyj0'
    'JNVu+x/jUskkbB2WbRAoBrtPhPzcw1C2V2xB1xZIyMAPQ++GDwZffiIGAJ5LlrKEaMIHbrAfI7llKUuMFx6iN9hPkg+YDpmZpUSC'
    'HDUi0zaqmDwrpWCI5AsYAAAAXlTLj02MOl1GEW0mqKr5t3XdnE17dUtBDNbPWdVKgBWRetmMAwFBSAGLXQgEFBaqkAgAFmMhbKCE'
    'EwLZ8qyrZHIFDdCSMRAubkn0JPemjfde58FL226phLJvSLwqg5wo2mK2Qc0AYtjrSsDlFeIFLAantE0sGHpC0iyR0i4Dg1shg9cB'
    'zCCQqUw8Da4XsHoksKcStytBlme4Q1CG1uslUme/f6kzTScnd0ZWB8QKQgYDk7zNf4Q1rEVzmdWAsCxh0RUA5RO4pyfnAB48NrFE'
    'xqT/wBfq+cnw2LkSfKkvfMF+ltxhw2bCTuRWzGQ4Y6TSEETRBgEDAEBTZUjqdJNd0Kla40ER2khyFZoXtJx8a2lUN2B05iFD7C0G'
    'FG2DsAX6hmjIEshSACGDMCAMdABeCUQymUheRLI87MrAJUxFcGg18oYUJwQkgEUK5Nouv/EbJXxeucLkbbGqti2s+ISbFqwiKofL'
    'G+nVqBAhgY1iLwI7Nax+n1FOYkSIcwaEjYci6CprWj3YMI1ECrAaugcBrE16JGxEGPJrKN/gatR8+AOyLV5fZM+NSrx6PIw+N7K7'
    '6DVfODLrHgMZGRHI9iLgsgEcGoNueYdAaMMGAAQ+THauhlrCL/woUY+Pw2TvS4wv8QNvsJ/Fiw3YqiImz1RFOqRQVIzAAABgaA3T'
    'J5iuaxpJjVZD0STUltqxWHfXrubZuIwc8vZYicFzqnmDhdlWHEs4jtNhYuSAFZCNIZFwhCzhsIUDwEtoKLVFKKsBy3JrFaKHqY4P'
    'Z6uU+rIGyORJYqCgBaFq2XVzmtB9Cmd3o+831V703Bd5J3GaeCGloc1uJwbZQS0DSyTOnljCYkadAlKwmsFJg6AogHSHjRmilmRk'
    'ZHbzuC4Ek4AMRAAQyJkzzCF7le/odDeX8YIFoEUItCCDBcDkrgF4RYARnH8wYRm8goxkoQVdFT8bUSc0wAFeS2Y0JWLxC0+wH8Vb'
    'sqQxEYvf8YR6OnwnVCsWUYaAabFWVcqjUubJM/BlrgIAAEDuPp7f2TL9WC1p9oKBxWKd3jnv94wsW/LzYr+Rab8j7b6KYBHtSFHL'
    'GgIt6ijLITCDx8hSQ0iakIRQVAwAJpIV4My13FQLSQYyhogBEsMAHiKwjZQZ4G6pKdfaoyYmCUN7AaK4L3iWKWEkM3FsAUw2ZTon'
    '0gJFIBEDKIwB5KawbQAWGUmRhgSgOaRcBlUBCVSZgDBcMSvsWIAVGNvkhnBlAsr6hOu1/XO66SZnIjf0/VqUEmO9AIIg+gDYFgNg'
    'I3ekfaRQxMYGDFgCB0EgG+QIymm6BH47xrhEzMUl5qdV7Kdwl8xojeiLC7dV7EfxThskEG0zVaV+VMpKgmjxFwEAADAXuYZW45KM'
    'aSxoHGVPJeZM7OLp+M6Ymff61N2qc+mDbuBS9jF3LGr1TIslLwKzdlKSsQPPU6wgVofIOLtbMLJaLimN2grJTiyqSBzIOAxIsMke'
    'kMYROVrbQHpSJ5C3i8VCYQV2hU9Vq1fWVK+4r2qVDc/ZD8QzWJbAKKNSDoqyaJwZi7WaqVIuJZxuR1WEIi1lNajSVEYiF2jNqQCQ'
    '7BxQCCxkIiFhAGbnDUzopLt2/I2u8ehFl3PYHs0+BqTd+VU6Eg8CtCpAsiwjIHYAsSRAshEBGMLA0o0MxrIsKw5C4DLeK6Y6xrQL'
    '+ELt8FcsRSyoo4En1I7ciB1gY81Bh62qYpJ2Oh1qCAAAAE3gWhKkNLjxJlPjDUgWenGYuWV+LVklCBxbzZ4YuV2UrEZrNUsBjm5S'
    'xSTDad0tj8GQeCyxGgVTCCFlZyByt/v71TChRJlITAdIygEExMgwphawNBYkGBgttqHkVEEMQbvAGWVMBlYkQlURq/AAi0x11cCk'
    'QkfKTA2ulhwRyQlIBsBDAXzc55JEZ01iiUGQK4nQSUhEil2b/lL06j5f7UbW/CC5gxTISAH7T2yI2ncoY2Td5g055SeNcEQA4Bsr'
    'BBK4FcCtAoQdfigaI0WETC/ZFsBqy5KE4rpCqQBeK6Y6ZvQDSjxgt5HbMZUpQ00Q3AjbD+EHQZ0yQllGErDTqSTZilMp50olxctR'
    'mAEwAAAkY22gep32bbBVvUuOw5TuNu9kky+J+nqL68hIwlR12uPAkWmN+qa9IiAMUWcgQ6RZQcjC8e6Tm0S4QpgBMxAQaXkgIAET'
    'EGIWWyBsdyee0IQYDD62NxpM5giqUnGasQj2uxMmUdQSEAQOAiKhyOqpgZJR5U0zzaxBtOOMs6Yyng6BTIhdUGKULtqRClDxSNgd'
    'HBuAisTkkG6KBDuwwPi8TpzW9NxUA0DCIfB8I2tvyVN3/+++DIsJhcABC5IleDJggAcwAIAsFwY9vh+Ap++ZtTCAmjiEFmDswKFl'
    'dXz8WSclxyF8AP47lr7F+OKluC1C9qX4O5auxejiEjytqYfHmwkk9LAWW6lyJTbiHkOSGwQAAAAhylarF4dYoz2e2NiWnCHYjeNb'
    'r9z63FzI5ehEjQPSAzuie0SUUTo0YQiyJGTZdGjAo9QKQsbIzlwaqQlWVdpoNQBqMNI6UF5mXQnCZQByoMm0gmobUAFXRn2wBAjC'
    'ApbQtsN1LYMFdCJ6MmzJaVCfa1VWlRrbO1nI7Qi8AAAAiWMSaDRaQawysCu3ZAgSDFTiWjQGAaFkWaslZAnAJDbLfgw2NmAJtAgT'
    'y4BsIREAoIgVC4ThWYDcMXZosRiEDYZqR9PcHB6QfffvADKyHAkZSQDeRw4bCatBjoSBjAG+K5asRMpJfNCeGKM9GNkdC1mSxMEq'
    'pCcVBFzPJjcTIhM2mSkXO5lKFQwRiQlcBQAAgOTK53jnhBHcvmVJI5lYjtniQ7Zmp6rIOZtksIUxHWl2gWhid7QCowLvaNsWHBtQ'
    'r8hmRDAt5pJOCAhFQ6A2ASBkACIILGEYMhCSAxtgkMnQCVmKlSSD5WloZ4cjVqZRmWA/2m07kU4nZ20zRqsAkdhttdgqfHPbIrUw'
    'M6M8aLz0MEMJBYp73uqcruykdwnB3nN9KoGmM0s0CquyWjagBcvWkc4YHWDJrRyVul6Taqr02h/7EbEBfOPAMDPidWh22PsTAAC4'
    'MQCAmvVMdcBmb3f+mdhfUAKeO9a6JNOJVXZDPT3ZHUtXkvmil71N1OPIGxQ1RSmiLAK0k06xlQabUhScqHwUfwEwAABWwTrJNCsu'
    'qkTJhXiaNtqT1CJiEEGxG2I4pjfow+ZFQBE7jkUKQxiGGJmRsewAKZBSlnMFVizaUWjMgBvhAEcUhIwBA6poB01ZGoICcCvlMuSl'
    'DQAJAGU0+xU09RJiK27RoK/QMsVpKWmsrPKCiNWwDMFbGZ+wpTwOMbIxMBDTQVncEvYCgiYbLVPlW82GHi6w3M5TyLD7I48qhBZx'
    'sMNQtkHSjWwB+JF1CSGOsAmFZLk8HvED8KwAmQ9sGTvufVmhNQAGG4V0ZbFIQjJREEU4AF4LpsbHxsWHaFuL6ulILlhoHxMXn6Jh'
    'TT0+fTAtAxDh5BTJNqpSVWYZDUTKDgAAAFBPK5nfTorh4HSjPWhAFR2lVGP82s3Rhm0LU8MCqwqpiQkCE2JAe8HuboCFjQyWhZDC'
    'JJAMAikEVtQYA7YdgghCaRWTDIDBEJsChlCWBoeACcH7lIAFaDFKXBE2jixaBKaNRABAoRi7CkCUjBVJDAiKtXB29grRRhcv1ghf'
    'FtEMTAMwZAwgkhciQGiWlGQpG3/EBcNKBmk6orLxsW5v7VVtd9LqKHy6+siZCw4gysqWLIwt07UhbPVqYEm2pV56lv9JGAD++9Wy'
    'JOnBigP19GQXLGRK7heX6DaL66nkZsIE2GQdKUUz52ZJeAFzkxYwAAB4VXFO6jsb1uSu02wEtwY6YK9tNqdp3FHFRk2FDIsMEdSw'
    'wLJlgQNXaBkIEWCimw0rIAQWsmwiGVSAugXpZZcgIEC5wiAIAmhqlA+3SyUqTnCJwoNB8nJrZKtTGGWIG+KyxkoriNEQCMUqgJEV'
    'eNHEMBHjyBSBB3wZAQbvNIZ9QLMWFvZCJFI9kQAEuUIBHq2RkEOBTLDKa4yQOV+kXO9EmXv1oajQREV7qpZwt/sFzWMU3gJGEoEA'
    'mVCOjctLzfzV6w4IATuErmU5bQAGXkx2pSS1iRe+UJePwWQRW0yfeEieUI9PLiZM2KqKmVVpKN+QIhMAAAAkksSEBCdIEkuSM2IR'
    'i71dZp7NqgeuSTY5Ib9HjzWrxxhqpZsWhSDiuKHr6Z0ZCxJBKIEHYSzjEC9rg1JCmQhCIElsYCZIdTuRADq0AaWBHHD0UlPvh5CI'
    '+FiWOusodQ5nAJmhtBrHZyjGuTbCnPLMgFVBJxoo0jBL0FrUNbUuHcWaJR3JhSVFJaCDNZMArckAkBScjV9Z1jDWcml1oIxDIcDg'
    'dddrn78vkcd8sFu0qHg6ShZbYMAvorbtyHeILUCg1RBYIAD4CM0BOEC7rsACyR2vP3PHitlv6pYkGYWOxAgi0UgkBAAAAb5LFizG'
    'xMRK/rLtS3F3LISL7JP40uUvOavdIhcThFmcSpmTWDagfK0UXwAMAAB2DKiGDSNx2LlLrjG4jpjUWLp5INtWxSK1WrHFdLTvIQh6'
    'yQxRHACod4CNREjgAjcAIYFjBsoyCUUINmxgaQW9djLLLGgJbGPEGEyvbhCovVK+4o40YCWjCAqyChgKLxvixZXb1oa7fJpaurvk'
    'MUilx2hw2sjqo5Bm8EQaEtd8oZNgbWsSTQENihgPIqSFMV0rTlQ7S4RiFeCo2ZDYcf403FawSpKFZZP+h+3eaEF2DAxg+V0IBJbZ'
    'V6+87dnQgvaIAiAD+7IQpMq+6RYgOjIWcs+CMwUHUAAeXBamxfsSH4ofM/U0DCZLX+J94mX6KlGPhzcTBNhgq1HMmJVYHuEZqNkg'
    'AAAAWFPFtDsdMxwG3dPELCIlltosRsK7x5qY4Dvyy0bXWl6ZkhoOgU1ItrIrFcG0iewAW8QAIJFgMjQZCMmRSgBUyLTsJgRoBWCj'
    'TknKaAUkdckgarRX8mXvimTjpJNpGCVFa65rj1mf/BqYZQnWisLZrcaMKe2Svkk21m4KoWDtZIzClPCC6YG423hZ3CDSWG4jrcaf'
    'h2UtQ0QocYMULmGVMTKytKCmM6cwoEx1yJqe/MohhdudVPCWW6DaNkGbEtDZ/XzGnAK4a0ASAAha2qhEYDoKAGOwe6sLvQBJhI4b'
    'AP46JnBMVgeX6Gst1460jgnok9XFJXrbyrWjb4OMejqypcDIGGuNlHKlxAbC1+kgKWAAAACo8TdnCBcpZ83ijTxLaEjWhe0NuW4P'
    'YSRWy4oVzdr2AxZiahg6kAGTSHIYeBz3QspCSiaRpdUUFoqyBGBhKgQDmEAEsgVOCeEQhJc5SqwQLDwYqFC5sIEnSIZIZMRkI6aa'
    'qGvElop69ke4c0lCkTAkFu4JbMsQANCrQIDioyZ/OrmzVCcFGZOAuB7wHL1vtVi/UBEGgRVKYQyxOooEpcg4KpzfQXomCMb3CxmL'
    'HWAJgx2VQxt2ksj+lZDRThgQIHn1GAApBpAUCFTVWpXS23yPK2YVfitGuiXrEzQT7Ca5FSNTks0Digm1Ix+gEgWTIhKEaE8Hyb41'
    'BzNHZlipzlRqzi4AAECsVWv2jthvHUsQRPk6dmuME8RI28hOzug8AVQHMQSyGFnJcNQEsVE3iUQUI1UVEAx4xtEpdjYjhBoJ6BRJ'
    'Cj8XVA8mtQNUoVhBCIyxvbCkOAhxJZDSqEQzdnTkbFYYeZ9Pcn8dW2fK08eJBp4h1zEGxSJjQKFG66K4SMigctRxk2shTCpH8aiZ'
    'Nw9Ky+GXyfxY8kRg9UgsO0AYgPTa5FWrEG58FMtgY5udJACFCgOQ6dJ9al5VIAm6IJDBoboCxM6Aujwsl4EAudMHEQ4AsPXUS5Iw'
    'CCOQb2yMsI2jzwgcdiwJf2AJDIG80b3Nu1BP991f/yIAAAA+K0YyhXNxyW4EtSO3Y+hT7DmEh+oGuw0/ElkTkWpTIGVEb2acuQo2'
    'DjeH7WtUCoQ7B4KIRwIAAK6RnLe3FVfQbrrPGtcf32zu8GMsekxjyUXYVnOZw+CzgMguWC5He5OnoJZ8wAJAAYKugRHxCMABsAxl'
    'g+RTY7lhOl/YrGVjhzvASGCeMwpMNYBgeg2VtpsMtrl8o+trbw452h6F08uVolfZAxpWpiqEKpZApmMv7rvQtIXAYCNygkmahCWh'
    'KMCUoIuwJpsM7QEv2aYbpia2JrWEyIHIFUGCVdhU2jo2KL684qUCjANjVsA4NFjyIkIjE8W4g54tbFOXGMAHtBiFGV1G1v1aLAAA'
    'scg3pmAACld2W6Ji3TJgDLIcsxDAAV4rFlIXYxxcFv+gHkdqx0C7bOcFwg85am34jkTWZBlkBcwm6xij+llMBUK4I0oRAAAA1pFK'
    'P7aV8XX7pBmRBF+fdpz4jpiYFmOMGEYxQmVvjh7cy+CAIERWSopn07aNDNUUBTIMLfAyyLNpFrNjAGgQoTSR44zcNmXR3kBBFTFF'
    'ZCJKCZQtj2mZihlXxgkUAAAsNoyBZXZ+Q3fyvKQkJ/RNDvGYXU74AGlpLJ5l04eLZjFrUw2Gkimci9wge1RNbRcNdxtqKp/1fJkb'
    'GlrQ9DJVTMsOrEDGl3fWUaxwisOZYSvrh3lasrIT84ttoCrJBuTIsgBiDAAACBstvI4AIiqw3A0MQIOWYSpTNMUBXhum0Ee2S7jE'
    '/EfIXE8mt2JGY6y4hFX0A/XE5GZjZmE3mVWjZlVKhhF4lAAAAABRgj1Qc6LK1mKdStROvYlrTUi06ygWMc3iIoihIBDerRVFYUeq'
    'kJo+XgG2vBoIwMgWIOwEK8ABFgDGDMQgrBVPyhQExbJ3YIYCmWRACi0qNSwJEp359kKMAQwAy1UzXnD9VhD9Ol4+LvtxnI1urmSM'
    'cGwZumnnBojSQJCZEEgAaIQBWoJ1mQBJBjMAdM4CyKSIJucAMkDUISgCQZJVP974z+UlAD/+cDGRwFIgZGzbmNUYCYPC7NfeAtS1'
    '/ACAvHrs9KpSsFuH2ID3WACDDAC+K9Y0xvqC6Afq6UnuWLCYXCfgB+qp+E6YDGG0og1ssq3cVXlUKjWgVMYAAAAwU6m1UUK+23xa'
    'EBU1XKtt9HFCQkM281XBsLRIR4wulCJrebbVbt2NbeEyahS5YmReCVuThVmoAS9GePiHBGMs0tIKELnaIkAQSxI4xEgISINKXmfp'
    'AmTSVK9ykiQAJI1F9EytoO1W5APcDL0w5JbT3SyWUx4LJ9jyWY3SuAAnHRpKgOUeLC8RBobOQqJP+kWarrqqkqygAKhUW0IOjAml'
    'dLE6/w1WDDqfyDLxdbWdf47u0uKpytAv1f5lTQkACCFdMpj0+fYl28iBnm0bAGwDi0LtBAAAAIAAfjuWwkfqpP5S/TOino78jo2L'
    'sT7JL/xBPY68A06tQqYoE6bVsBUnpZyKYSUVpCZ/AQAA4HssbY8x5/XGbHw2AzbfdNj00tp0zRBQwzAtLbOm+WUx5CEMob0S3HQp'
    'LMyg2AiHFDCCRqExxzstXXmNga5ZPcEOYWNKVZYCI92JQOLdiCxwN8myQ6QE0E1HbehW2Wvm6dZhrdecl8lTpmObPgQ86nx18YhX'
    'GTKLSB2DGJrUAqSmUiAR3k9hQ5lTRQ0jJd0QCECrQgnZKWt98jElzgxP6UDiHGyIAAwGABDGsY17k3EUh2i5QyDOzL5BFFAoDObZ'
    'jiBAwn4SHaR3AKRnsDFeBQASWAAeTI46JZcTl8UXsT0w+R1rkzL6BL2vNfVYvFi2ZQ42pW0Wk3g8qhPQnqsAAACQBavG7cST4s5J'
    'CVEkQmYzW/Z5WX2bvZWoxuGuWUEQjRLgUBEIpCiFBho3pVtRQEe5RK5FkqRgPKNwRRSS1L5WyrGwJewI2piE0CCFdnMLyw1kDAwh'
    'gLA+HyEAR6MCHSSXmsYaQg+XrXoDcmzFCqtfaLaNlEG2Z5RqXFYse8mOGhIMNsEYey2MJIT3QioAD1TRRGqaCrBgRHySyd3LmRpg'
    'xihsLAGEqGrJUVdtSyAaIeNuYAeEKJYM2NKgUEmrCoBpBMACQLEhNpYBS0ahFd/37oUAkH1KDgAMuL87PivGMEX6wUPvaxHUk0lt'
    'GOEeuw7o1tuq53oeudkMATbDNtjM5uZWrIQXwyN9BAAAAGM369T+TLwpqR4qxMBQNW1TyQ6TOfus5hoIOjqXn7PIA3Fhb2+EmxCq'
    'qNYdZ7xT0DZqkESr5SS0aFKQSZtSrkBKgFBgqkIrFQphIAnDiCi7wLVRgBSK1RSkuAeahEzF6ZJMKVtLF7itv22z+GhA2rz7KOfu'
    'tTyC0gJyvA6qtw+dJ6gqQReQma1wr2EwC2CABmBZjNtJF07pbMyYV2YBAQhL7pX2k91aN2EjBnZ6mKzsBFonVyplrzIhwrKUekSx'
    'M8DwBwAAr4HAQ8Uo78ESyNBgUDDMfWKq6ggw9mqDg9g2AgC+KxbCR8TBb3hD7UmvWGsfGYf4S/aE2pMLCRunUupTYllJZwSK1wIG'
    'AICemxKTSh2amjASbGpQhqvdiWG9yWI9xihRa/JyBkOehYEhlk6wCdneOyiQInk2br4JicJkCSBUx3IEmBUDBhkh4SGUWuAwHYxk'
    'Ia+yPEcIKCwnJqRwggSsdktTplVMhCYrliqSGEg00OUwQoAQgVsPTRAK8oV2tIoc05AbV5BKymAZoQmxDDZRWl0wzFkAgOMCGQe2'
    '+a5O1LLNhmIMzKfZt5AkZPMs5P3i9VREFnFZAB0TApaAADsKfBcwbXcABoCdZCFLxiPeNcQh2ylWgDBI3tt12A98aABeLE7eh5qE'
    'XzpPsFtkeBy9i62Dh94P1IaPMEkAFFkTYBvcaHPmYkpCzZbG1wEAAIAhQdyRnmFJiickaSKWsmJs8scRsUZzQX4+qTHGAY7oKKHR'
    'Bl2ExlJYIOIEGJAMhaE0hYnJ0Rdm4hVoL7Yd2kr+1Z6VEK+aEJCs6ALAAIg85h6qxNKstlOhx7YINE1XkXY6yIRKEK7KMAHTETb0'
    'hu1yIS1yFaWCTJTCbiZj0jEUT94kfeuzmBVSaodNG2DFqrQ0sIQ2EFh4K/UOrwTajD80SB/Dfh0VUcJQIrBlYjqwiFsGNzKyIHRE'
    'BkuSURwEGGQPIAPoGRMENFUDAD0mOzbGDaAACVuWoacbjanwGgAA/iuO3pTDOuQPa//EGGpHfsfR63ITFy9d/UJt5GbSBphg4065'
    '2XMGw5CQZ4dCcgsAAADOdgwxXWdncN60pxMwM4Z38Inx+ayuRTNyqW3DMTRfyGNkAJT32CAMzu9F1xNBGGQkE4cEFCDsBMiRPmVC'
    'YTpyhmAD1ibvpmyBNiXdNVLvRZiU6maAKC4zpqWnChrHsqfFPHtKZa2wDFcGrTBI0zYD2UFL5WChEKJyAqhsELxuGDMIEmnZhPCk'
    'DRB4X0ykM4kkEHStPAiYGUj1ud5Kv2sEskAsgI2t0CA7zh4TmChqkbBk0ZFNEHYchsYibgddALCM3gAAAQCiCKAjIIwb2ljIrbCf'
    'sWWIoE6IIvrtAJ4rpsbH9oOH6KtMbfg71s7HxMUHvirUSj5JmM1AbUogRMwsUmZulSpxcjGM5tlSswUAAADUBgn1koaX32gavkJv'
    '95kB77acWrpb220lk/QIx1DiowA5BAg74bKFWJAQAJINE1qQY3tSCIGB2Lsy7EZxIR6bIJCQjUIFSYgkkWlF2GBLMHBL5JItRhbT'
    '7p28P6vfI3nb1VoE6jU974TdsJZhBnbrWCKcWdKyiBmSlsGdgHsGwLPCkxLEN15hcmrn1PWGY4ECJLKEVv7C6oPTRqWvWnzCtr0a'
    'CQVg07GQ7UbyXls2vuqJ+K3GZk8oIRNHishSxABIKK4AEQCsroSxjAQAAABdYZDiEI8G0GC0R7YILIwAviumusT2S7rwhno0+R1r'
    'l5Li4IE31JPJnUYumLYxUw02V0pJ0gmBUA0CAACAgy+NmmyXxAarEzgkIhioMexoCyvWelTQWvt7VEHMaBXShgXuNm3TGGwZIwcm'
    'cYGvbipl8xRLRiRIGEvIwghBHLSNQi3a6QoKy1GODRFtxynnJC8ualWOSBYnAG1IAAZFe0ohuctU03Szy2QEV04xDChRKwi6XGDi'
    'dBzbiBnIJJ4edKagQowpgGw3IX8Ik6XORmJWACQcFckHPvcpP3yCBBGSb+RsiRANkZFlWZrI6spwkiFPeh/fFxogWw+gBKh/6LPr'
    'mmvCICQcB2MbSygqSQC+KxbaR7SDT7yVqQ1/xdr5aDv4wK1M7cjN2AWmz1ZVNWukCig6Wz60BQAAgLoIpI2RQ83S2ODgEMcr4qPJ'
    'UJ5pTKMiFpJvjaVYUUwjg7yKqixID3ZAoBgUxQEw4KqSygKcoTAlEkQgAIQFgggUZFAh9gCLCipjYRMAQMASohJy5d0vQDXFNBUy'
    'ABUHmK2ycvXJ7LojU8V4pg+VyxTjqYhcAaTAJRHQrLEGZy6KLBbEOZQZJgInEQgcZaIegJ5h6bbpWwagEgZUkWRLEqhPPLDLP2ma'
    'fEsAjEAsRlP8YluriY2NQxOEdI2MJTmU5CbQhiVFsZ8sorYAsDvdEAzwAADag2ADIXNDUgFjZMnyioxMT8izAYhxAL4rNtIni0m4'
    'XA7YD2GuWEqXTV2wOFB7cjOyn6CFbeQao1mJlQwzQSPAAABAQuXS7ICzNbFz1YGg2SSIJcGPzFjrkWlGvphaoftyFjIM7cJjd0XQ'
    'EMvu4FtpgRZaUXLhMQQqDAos2raErARBVGFYGAQglGEIMkIgiAAWbEKTmHJ0AIAkSMCAMk3B2gTzeeNsiihwgNtYFO2dtsIwIBjF'
    'A9zYc2S1SxYWKIYQEoKIhgDDMOWZEc5lyFEEVE8Q/VI+H5s+SBh4LCQkZBdSId3XjYCJoMqnKwgsow7I2MgScmwCyVh9L7KK3DdY'
    'FwCAhAAE+N1CYAGCpmei3sBYhAiMzYptC15rsewVACg+LE4+JvOJl+oH6vkwOOydT9YuLp0n1NPIzRgJJsdWdI3mHIlJPHMkOhoE'
    'AQAgmEaKNbnB7miqdzCijFTUUx/PoVaviy2SMhxjrd0YliDi1REeGbEUBrGQbSGMG7SiQMZaypDwp12KlEopfTdgUJQskMmAjAVg'
    'ajKggI7BAldVyQCiSEJehsz4TRNGUKcNK2huf+jaN6k53Tds+yVEtlVBx6sSSF7ibgGFpoGop9Rq2v5p6gvR4cYFPq/kmrKoXkKm'
    'EMbQaXzEJRMZ1ZZAG1AhUkAD9usnMAaWECxZGzLuWhCEgCUj2V6MDfjIPqh1LXojAFihkIwWAAAAANwFAAELBlkECEPXDkCADABP'
    'Z2dTAADAegEAAAAAAK02kyQDAAAAT+/bsVL/CP7/D/8X/w3+/wb/Gf8H/xv/DP8B/xP/C/8X/xj/Cvf3/xD8/wv/A/8F/xX/F/8c'
    '/xH/Cv8O/yP/If8a/wz/Bv7/EO3+/wf89/Hy/xD/A/8DXjvGosTGJD/wA/ZjOCuGLEXWEj9VXyUh+1HyiUDNlCjkJEAq4toMWcnU'
    'Vy52zkpF0BlhEjAIAADHGqX/vXrezbeUvZTPOvB2PM+syFIkexEJROBml1krqpDURiwEkXBISRZGFAhlhCnP7gJwoELGCE/OBmaP'
    't81g0gYpBBgLwBgQJiLIXC7EMb1gaAAhgBlout7aKp0nz1WNIp/bYsShTrsFlovDfW4toGVMJ5mVSogqVppRgheUwkBHNOQKMgBi'
    'AA0uLhyaMhSUDWpCkG1B6PBHD5MItNsFMNhGENxEFUgIkG0LYRtEeGNkhwgbkBYwK8cy00WGeRuqZTyQjeTz9X+1WvqBDAg+TI4m'
    'JomJC39gD4bFY+9jUkys+IF6HtnXypVyJbYCFcTUxAAAAJCoKWqXAxl5YmTLtmWeh6jqbja6g45pz7o6Vd+usdtKsinLYVeLuAUV'
    'KkhZBABSuLTsciCXwQLbOMY0ChkgIwqzFgEQ9eCIUTKmkQwsAVgYWuCYhnAkBY4bx4LhI0khVXaCKdEOKeFtcCR0AdQ2nG7ZlFec'
    'NsXQNmhJbsBrGRZEY9zcu9kQqIE4VzAog5pJYJKuqQwaQ4BDSyxYJjDYzHsrIaxOf017Z9sC74wCyQxRr6nqv7Hpar/YXa9HlC4V'
    'MIBtjLWvGDg0JggcRi0LIQQYSersZCzuAx489jJG1sSH7I2gHg6Dx9642HbwoXojVDvct1GV+jybKRB0RhSFAQAAwFARyY4tM8PM'
    'z5alnaKC5nKaobbXrsnb2G24QVhYNBZWs3cBDWmpQR1JsjYbQlMoIb5sAUUyEY5QOGIBCcBu7FBO1i6t2E4IhTAlCy0WAMhkEWY4'
    'ZgiMjafQIYnoImCGGXZb2OTa76iZybu9dbDH445lmArXtBeZTmZ6wF6AelpRgYNtOjipLlBDL0jP5CC6kMiLGToCabsqAILFSI6g'
    '3GtcXCn6QCigFGYjZ6ZiBUGOL/nqxQJQpFAGMCg04I4dAs2t+0ZcQJZlOY5lAJBxAA6wuGmxRCDMXuXllQxCtmx/yz5OAD4rZsLH'
    '+qT7ZfFGUE+Ht2JmfGwc6i+dW5nakXdCTahSSQm2x0y50l5VKQRqtlRxFQAAAHxFTWOzRtLoYDA114pFhqqEJleNNJ7R2P2gWLEc'
    'tXuHdMCBvbBxiA0KtERrhIgrIYcKSRlklCIIm7YsAGFLXQshB8hje0hAKSCFAFhQ0IFNzVohBakMGlYeAKTMSv7oPEvDxxPdZ4TE'
    'tqQRgVevIeE/c+9+M0oqAjUkgVYqNcqgzLrOAnigFUwtCMCeqIxzgYehPAzIxjjUrAglsCgNUpLQJCYalcxIkI2fK43rr0UK34Ab'
    '0UiARSOwAcuKY8FN4Ma6WMAHSDIABpECCAD7jWUkBxYWlpFtydK7GCwLhVIILQAAXix2JeayLuAP6qmkOOySy7Yu4Au1khtreqAv'
    '7M2c08yV6NI5o35iAAAA0GBidcBmNaxOpjarihmENIjNoF6pihVVcwyxmoZDm6iKiBrrpGiiBplVeNkiGkIKDS0zkQoS2i5HxgUA'
    'NsbaKaS71ItsQhsN07ZBNAAQURALZBEgABUEQIGtYOEIRTQQE7Tm3AipbonBQgpTzMm2pyDbAJWghm5YAIlGHRgje8VLgwHUspeW'
    'BSBnmffatASy6DPbeZ4rRds5v9o2moVPahvaXmgByKCOACRdAasDYODGlo2aDxCmMUhxA62QMQCEsYijCoB8EwAAAJpTZfesIQAA'
    'ki12wXPEobtg4cBgKbDFAb4bhqbFzAOCfxZBPQ57w8zVmHawCv4s1NPhjQwDu9hGVcozMSnIiwKhGkQAAAAYYkMcMlZNssemi1f1'
    '2mA1krPVsFoM08RCbI8Qz4VZUWJomIEh3MNyTw/T82IDhYCjsrBQQNtl7MIgcGQlcgmQ1JKCUM4EwJ2AIssFCABmgnWlSSbopiE9'
    'SIbBXjVMM2Ena2lWsKmgGUXsGQKbfWbJEgmLgCuB7Ggux6BiImhXFvckK+WNDrAyl1zA62imLNydVLsMMYRTECThlC+ZLHIV2C48'
    'S/+EptVAJmg/AaAVYwf4d1s6Y8NxQHybAhBrdJcp8xIBwCIMsIjcCAsAAAAC/kvWyWdTE/Afao+9ZOl9hjYB/6E2cjNpgbUaAblW'
    'J4YdxaRA8myRTPEXAAAADBHTEuKJhmatORTVmDc9cR85aGOjocFABXUjA1HMVvsJgghBEJlIoxAD2JSgKi6gcuQyIAySgNAYQw0I'
    'QzuQhwyAABN2IgYp6QTRxiagAo8ko+wEAC6OPvkbU1u6ox1xhikNl3riOSzNKjKBFN5UJAQUYQMU0PG4GLA8OG57CGRdYQULvABB'
    'kUbhdntckw9SIvmEcxKawmrdarl1MolWyQaFQhEEwpICSdZzILHH7rEtCUUwV7qyiAMYwCh2gAGQs8ZAqKhkcECDAKPNAiAO3smy'
    '7OgSEjYA3kvWPmXwxUPnB+rx8ZesfUq2lvrS9/+Uc1b7QbyZzE2ww1Y1KufEFH/5eB2RPFsAAABQVcObdQNDa1NTJqD9enYYkqn4'
    'Np6ba1jIqBGjJGdaYEIQwxLSSmnYAiEYLZJTSBZIAJJrgQCxyEsKjLxgI2wwacFYdhwvJ2WIE8skRs5U3MQO+3aqexIAALgzaQYi'
    'skbksnaYmLahYD0/+ckrXvrZ1NELk5pHPo13CJaJq4OYklcWg60oxKbAKLGzMk5JIImtyRBZVRVUUDaxhqKxbQWyLS+SELYwkjOE'
    'zC8QO+yuQEakRq0wQV40RWiDLeIhtsPsX88FXPMZAARAEyjgSVj7+7KNkWTZMu52A1mSQxlACG6JPBkBAP4bZi5l6AfwhXoa+Q1T'
    'VzP0A3haU4+HF5MizWZVyrkSxwodrubZIAAAAJgqiD1Lk6XujGtihifq+3OyJ7t5Vsm3Xs2KFazsA8XEEgq0JK+lkNKuNtlhmB53'
    'B+OLd58ExDYU5coISAQDDiQUzopkEKCCBWFDASkCLWLARghPmHYKAAioMaiTEMK+iOGZUrV2EOIEcLqFwFopFo9YEnh1VWHKloBe'
    'hBN3xzCQkYBmSQNFRaTS5JCKJa7dK+HQFSoIFMHooq+Tug8AAACbGIiEJNsoAOrsu10eaecfDHuIWybUjXk8QMaYAPUDgA1gIokO'
    'tm0JAOnJsiRLxrIAyeyj0A4AAOEoDgHe+xXVl9u4WEU/Wjf1rGT3S2NK3h5W0duCPWByMRvtvosEqQbX8iwmh5ArzJWrAAAAYC3g'
    'OmEmNlkSHRuHo2DLqeGT7AYONpt42BgWe5atuc26bHqthbSUKqw/omiDApnYgdOeCY2EByVPdLQsQWKcUyZTkQyt6gUGSxACIEVC'
    'RqQKg1iozuDrTk+WWwCwB9HVteBr3TIiGfrTO9Qlj8VUQV4W/Y3jR/U1mOVqpdWBG9rcGOgEACtPZBTRxvgAAUrWFSsZAIAhLkpj'
    '7sJyVGpNSK8pYKABy/7Tmy+v3yUsySFywK2nwAQgS4FlYAkEAgy2iA0SIQjYKeCTAoBxRwbhawBxg6VAAGCIsiugosr+bBTayA5l'
    'glgG4DIePNauJPVJuGQ/1iJ7UPIrZq7HnolVXp5WqSeTG2H6QKaZcqU8qugy8M2IWjEAAACABdNRrTEHe5JNjGBkjQxTG2tehnOi'
    'ICAIg2is6aOb+0AekOLWQCzjCQiwHADGLFYQeBgHqMMxBEgAkHQWAYhgeoxkoI0CCcqaGDA2oQUQpFIMVZhE74GcsOA4bOIgDmdN'
    'TILFwuOwquhSxVDWkntdJpdBTfYEc6bDXjF4NLKYXgq6RbPkyVEMnqpcRQFeJRYDMERX8rn2+pvrKrKSgSFlIP8F/0KbxETIUFgd'
    'Axg5sBwKUKg4lgF0AwAhGEARAGALGY4BD7ACI2PvLKGiqqCmDKgmNqsMAGBhoAG+K9bJZ/BHeOFmqufSX7H2PrYu6cIb6lnJzYZp'
    'Y3w1tuaIYTJbzAiBO6AoxVUAAABI1lrF1G3z2RIeFmxC62Yfjl1/8DEfnL+crUmucwk5Q+cxMhCSiEOnRYtlIVeHjiEwALgRaXye'
    'cg0GkLoAluTVWDQSkIAVpIJAgfw1l/v8QTpmiDidQVQAUlCUYsAVE+MapKrxii8L35MHobdDrTJYQpYACy/QikTXgnrKYFcZkQRr'
    'Y8sMVy/MhuxZmCn5nsGTtdpIGCzsCtPg3m0NydxACBqG11Pjt0CrQTLI8tmZ0uxffZnhABDGIhIoAKwGRcaKRF6/KlsAthEOw6dg'
    'TBIBPiz2NSbrh/ip+lGhHkuGx66mZO2QP/Cjmno2ebBhACIiq0nYqvhSVW5m5bWB6rtAAAAAWNRQ042bNouI3UGQbHzDLvZvZTuq'
    'plgbVlfs88nl416BQu/GoSzoQ0xQAYkhdA5kpQ0eO0BgoA0EgAMwmDKOCBAsB9ViUATMQiTuuEi6KSyCsUsjT1m302MvZK9aYwKv'
    'oWLiYgkcodVYAk2TBA0KsVYTgIKAVSoCGUS3opvCqWBN9S1ynCUza0jKkLpCLdKeIk6ap8hZaXk5KoEVCtBtkLATzTB4THq3oNdK'
    'AcOvUu8BsDMCeBYqzCDMAvRDDYYYAF+lFqQIoQwAAGDYKYKiIxDNvBZD7PM4FlGFWwoAHL4rxqKEfgkPvJ2QuB6P7IoxSxHzkh6i'
    'HxXqyeRimTCZGuwclVIkjwRqNggAAACYFqvWLVi9q1bTIpUOiYiZL/vGZDlWsZCKGababWdiheoJDPbeViskCO1QiEQ3z+RdvZS5'
    'OQFSC2Rr8dgKADCA1cIGvBOhHHRNLwCjQSCZvAs9wDQ2rIColYDdOl4ZhEI5kcA5Vg54PGwRhw0dNG0LNlGtceAaiAJsNK5AIZMz'
    '7QiXymqk0hiB97C2EOARlJUmCZWyqdAGEQBYIFAsI0T48T+ZzGSmSOYfbtFAzeioeG9jl3htRMMEAPIAAmAFkuw40GkC7NB2aOF3'
    'etsWsb87gfwBb1iW+Q+7DwUAfjvGOiXvEwRvi2TtcXdMfUreDwjeFmpPXkk6JaqFgL1rxVQeVU0JmZ0xGwQAAIAsZDNtf1f00rwE'
    'SXXmZezNjlHZsmJFEizTrFZTq0YnYmFUgwgmgigKYw5GDWoheYiiakLG1OsOEBgIBYWNJZglxKal6WmbkQUB5uypJct2bFPGUKAc'
    'k2BHAMA0q9RtkqCcirQNi2jIrB7GIQxakSzBhpC2hBo0QIi1BmDboQ3Q4UC8mqZEZWM6AgBIjyEhBEYIug7kwCsfGW4ArnM+lZBT'
    'fGY3gNUV+GaYdFZxCXAMSxBIBu2xInHJ6mAACIKIAAChUAAA4LgAAABihWAbDEK9b1Nv23KIA1sQo7Pp4b3eg7QL5c1IAgD+K2au'
    'hDnJH2L9qt71eKRXzJyLWY/8oatvJ9m10ZvdmYURbCPFVK7EjkD4pnm2AAAAYHXFlKCJmmRZS0w0LaKlgv4yqb6YkK3FFLcZwmJH'
    '0hymqSlhmIREluhkyBZITJd4ghcYEq2AwUaWQYozllWV4Oqm7ryZCRaQpi1kx3UEXloNHQYOSIBkACUjRQWMAUZAThykVjwk2swY'
    'EqNAyK6MQ2loWBgNrinROIgSa2H19EzLkNM4IlInEouEobkAIJxlSdZOwAq1GCWSCYzR2ypI1rqU7C7uh57UpjLoJAqxbMAK+ICb'
    'DoCMaABZvl1uEUbiZqQP4wAAvQYAACGJsI8DEhYIAABFHgawkYkH7ggArOdH4EBtAwAePKa+xq4D+IPasFcMXY+cS1jxhXoaebBi'
    'AqTMmC5DiG1U1axiWUVnmwkGAAAAtbjEBuz2EQ1JSVE8S+VoUvPnmWAiKaHXgVQl81qAtWG7soN2XXZSspjNzwpXPRewxIxsWIUN'
    'mA5teZKwAFCI3Amx4kIUATY2dhMAkEYAIEACo05FqJaR6W5TBWBsxFqwow9XqZpOEyI5bQEikDxKAAhZgRgYyp5M3RTkUKaDHAW9'
    'asLRWJQFY0Lu6qVJCqoMBUIjnlZsJhUbAHCoUHFU1dnV9c3O/PZtl3lVtlhZAAHY3IXc/0jWk8STtdmbQwRgrPBZAsA/OAAAODIA'
    'ANpJBpAsLDALe1hpt/Iy3jsWxsXUwafov5OmVvI7dk4n6cELf1ArPthcAZgrTlIIa641scWyrPKNFkkCAAAAYFGzlsVHNQdnNYRS'
    'jdgd7uMGbzGCZtiPlhGDWJGcvWEZYKNRKgLLQYxCIivAMj0AIAO3itaMQhkvgEAYYAGQcVSCituLk2CsTWJHQ6Fp5ATL4IgwLaMQ'
    'ZIINmcD2LNFVAyxI9AgPRdh2FAM9yGJFCGRpXNhQukGuyLRrAANg5aUSFSDUlBngKKFbISiwAANaJx2tmLdiqFpdi6tHDpF8XQCI'
    'QHLoTschXQcOLLMJB5aNVm5hMEYh3gjjAm94sQBYAKAbABqtKR5MliZlaBPwH+ppGDyWOmVoB/AP6mnkZjMBMmzNGs1cxSYDtyoG'
    'AAAAct0nO4xTiz3XkiObhroUez9Zs2WU5CYv2QCxZWCIpdGmgemVzUJoYzN7A89tbQirYVsO8E1RSPmcMKiYoSnIdgioSGxbi4xh'
    't4XbAOG4tQAlgBlNOjFsccwgClOlLOc6MasQlIuwrMHVtmTDDirA4Wp1Ag4LMsJVtSIQIDKSiEBMgTqDbJYBApt8UUKgbTKhGTw5'
    '6zR0UAVIRMiwTxIkL51NvfJ+nOJaq8SlB8xX1gwKJIQwi6RIW6aKZPxexfhjM8BvwPqLwfgeNcRUbwBeKwYyJcUl/iLfiqgn01gx'
    'SUuSX/InNtRTyaclyBmURSIlmVZUnRqBkarJ5MmwrFRkxEcaBAQAAIzxmxZfxbQIRjBabUfC7vd1YuvdtQW7naOEUZkw4lwIBpmQ'
    'MGwDsKxBa7FIBRtv9gnjBQWRSiVoBmAFBxIKSYfB5tB7dl3cw/Iy4gMh/DZ6ZbQrtCztV/X6UEheZKwZimgwW7AXLCMhJC2BZOVT'
    'LWrfa1mla7EyhU9dyQqKWFXjCDFYKe4RIYCh5ySMXMcD3GSGUQgGACmkbOKmICHyyOoCCmwbI+MAATbhqt+xr/YjLUlH99cbYAQA'
    'yCsZgDvCgK3A7kXgPSAeE5HjW/XGhndkRYjuLAkA/jtmpiXvB9Q6LNgPkd+x1il2HTx03cYKYF+O3GxqA5vMqqpciaFD+IKKtoAA'
    'AICMWSJLCJYqJpa5Jumj4ppWw2g05qeLJiQ3K7Zjo0428bhkCEMCDHjXDVhhvGhZVQSJW4YFSSUURxgwkq0xalBimAkBG0ChRggI'
    'EIBdDQ0Ega0FyVNCVgHpCACTPVSJiAbj9Ma2UzD0/azB3W6vwyCBaRKvtKEs7FxdSOAYF8MTLmvZTKeUgYGABJ1jdaOh3O3pQt76'
    '3A+AT0GSmfAGWbIIsMxz7Engu7wOo8tW1W9iavkRujyAT6mOqD2JBQMBCGkRDg2AtG/JlkSMORQAPiyWviTVAdGAejryO2a+JGsX'
    'RAPq6cmDzdBLgKKmVobcmmyxcw5maicY+gkAAAAmJvQW4+tJ8eGR5mYjYOmU9OrpuN1oSUIuwTStycBUdmtrLbB7kW3g2CFBtaFI'
    'dkE+09EtCMp40gnARgARhiSSZGkAJEIQyBnghsx6bJ8EPmGEVKUQEAgjkHDgTuAwHmkCk2BkR/DkWq3NLFWTkzIGR0Fug4lTBsCs'
    'EgQ24KbBGp6gkC2Gl0NoGBIsbYI4aJVYsuMSQYArydKXWoLpXln++FezVhcLy8gIcqKP4ssSOdG3X3Qf/E4RVgoHxK79BgAQgImH'
    'GIKo2qsIOop8wTjae68wciiBAbAiUQsePJaxZKwJ+II9KAkem5JyURN0nlDPwwebuyCJNKPQTkazKs1KbDMEHjHwaxAAAABMUsXm'
    'pMXZ2RobdHQsxWnraVTvtD6FlooojCpWWiCCIAixlWmWAMIn4o6XpoGWRYAr+nR6gVqKRCAAgQEPWgwiWDEhxrZStmhDAAgcpLHL'
    'YSq7ixdCj9HQ4CIDLeeZdcuKjDKkCSiGhjaLGCIFGAgTOU2sUkg/koxs42awovxUI6LMqYzx5depJj2LVAgsA1SO0TRdAIXJRZKZ'
    'eK8GBt9KBgMzmLo/z9cZT79xj2mqJNPjEIMYnWORFbkZOAGYalsbALjGUAVVAVEQwUGo2xxIIGPeK6a+xbZDeOAL9lDprpiamhST'
    '9MJRTT0+XmjrhY2pqpojpSDhJvyiFhAAAKAmpkHURGOTW/dNkVbkRkrmkWNkufJDw7AfZZAxUhk9AmtAms0mVBhgqY9Y2q5IKVOD'
    'zrEtZ53YEIEBCcYuQ4iNkQnCwAgXRrjAswYkkALEKsAZCCgDGc0AAABJiQUEOCCADrVEahg2oenGTeVyrUKUgOXq9t0Ork024HnC'
    'niZXvGIMeLpiGTMgJyvDbMKDJ4AjAgCAixeQyVg1R4CagkcINx4f3VsN1xUMB0N+kCghQg6MsWQ5m1TiJ7NEZoc5QVQUAL2VEwAA'
    'AIBX6IuXkUChebrNtgInAB4MlqJG9kNa1fqEei4Oi40sMTVJl+rHTD0VlyDDFlOVqqpKamqc1iAAAACID4rVMOsxNynJrnYNFfuV'
    'bFsZbWGmdteQR2qOMnJihiOdh8ajIgzMKIKDwCFIboxgAWzFix5baYkULhqTTgIjHMUwcgACASIwDAJ7KUBYEypgtWzg6sSt6wiw'
    'egYe3gxphwHMnYuj9Iy5F41YtVTcWSplkSiuy2KC6lWTg62sSkNdtrLAUE5MbKY7k/YAII9QDCjGGooqBtqCkRxCaKMkGtnPxCC0'
    '3/i5BxpM6yAEI1txh8Y4HkW2LCMgIEsklrXU1Uf2EfcA4pUwCFDdPbsQxGLJOKJGBAaHCoCRoZDTrHkdkBHi+59kAd4bFsZH+yN+'
    'Sn6gxuRXrJ0Pdam/8AP1pPRGhgWbjFyjOUdVKd8mLTcIAAAAahjipsGw2+eaJNnHQyl1Q61GTjbdKDITvFV3C4OwDczeLVQYUBAQ'
    'WlhaxgShykayBQAZARASxmGFBgEGYTALBEzijZ1hR3XHS2wMgREAoCSQRQcMeIH0Ep3Sci4kZe5WpmhrgkCE0EW3fRgqb+53qenX'
    '8QCTWdANFx0kAcYxBmGwFqhGKSWmPAhGqtiyIWTkmQIBCOihARy6QAsKFBpCyU4VG6Q+fobB/NspHd9U/AwBQjJ+QjIGVXQQjBzs'
    'yC0bGezbnl+AiTHsK4ABuDkCNVUzcqIgkhEAALoECPsePHYOTRhGuFETBAYM/juWOoV28KHm2xKQa6O/ZOZSiEN8Sb4WaiM3k6sP'
    'ZJojp2YelRJBeXtLzQYBAAAg5kWNqMvOtpjVcJZa1qLemmCKfSjuYKWVHEQjbU80igMrgmdFjG1ggR1BzoXDAGBkC4vQZsGyWWBS'
    'tEEsO24YeYByqLIJMJTlSZJSbnvFxDAvGMNUbC/5xHoOCd3Ya8UdaMKO4o3sFrGfC5rZN61ZlBKSagGsBugECTvukd0IgZnIINCK'
    'QW1WlaYh94LSgIAcFpYixer3ESnyjGpBSSCAbPhvGyQZWB3QR9StqigaVVkayg1buh23Iqq7KllEVxQrko+I5JNhGQDAQTR0FCAC'
    'mKCDEILeIrh3diCMbcsgUNMQhPtqJQG+RRgAAF48jj7G+sQHnmbq4cgxOUYf6wcvwdOa2uPFsIzijMpVxYrOPvN1uAoAAAAidQmm'
    '3WxIysnWBF8ZhImRWNHsx1oM63Q86n6L2lYURxwRWHZsBVlGMk5hHAZCuCUQWKwEqUV+ICcWI8UOAISRZIwdoYOGRkYQAjIQARLp'
    'cAGmBUmRYIRXAIDQZPg4UmUYJRR9ydF+JxaPZgBgwEUuGDvLaovVIK9qitAIADIkIQJVAxBJAQANGNwTpLT8uGpektA0JrQNIvRP'
    'gIrhbAzYssOQCEkgbIS4kXHsDpJt6Gz0ABatOjbgdTBFVQSFJXoKRQIAEKE7CAAAAPgFgGRj+YGkbk+wi99YFrL2IkzH+0907GcB'
    'fjuGLiXNgw/Rj4V6MtaOoUlJ7eBT9LVQT0o+RKifWWaYVgqkoCazxFZoVHnkyjwJkcbXIAAAAGCSMjrRE/kpkhSMhB5TkBJrxYbE'
    'KjZIxogwRA2CnZHA4yBELC2FgNJCgAuAEAIxLd70IBQE4AoDALAkKpSxcCa2JwNACIhmRWgAg4UMtFVVVY/0dMIVo9t16IDAG7ZM'
    'pwAeFE0A+Fl2FNodmIZgBF7rbufQEjR92jvAQAc2kBMCArzizrJJXXRsWGW6UgIWsOISWJK17SwYCw4gW3V8g8pTu8XxnX/gn5jZ'
    'vO5uQJr2oaLP2sMAhlirqawyUREBAPj82KEQQiJqLPx4QRAPhOUAA74LlsbFxCP/0rmNqI3sgqUxsXqJHzq3SVwruZmlD+TYqkKa'
    'lZmSzL7t2CAAAgCAmAVHJ4zEyjCNEecSN1BsthJLHkzSKsEuWfLBraSmhZrkEqsSgE0EqCY0LpDDIAAFgBGAIEAZiADLBbQFQBjE'
    'sR1hQvCqwBPX+qE9JSMIw267mSwB1EcPgz0Ue7ZnkHbPLNegboVmklCiYCBLoVBgA12zZNttwBIqL2u4posw4apQ2EW518b9skm0'
    'W1a2Bk2bmgCIBYwEdohgXbfACa4W1CSHJsSixSCknTAyJirZxl0IN3WEI9xqUE51fVRBDUAVAYrHDgQyzgAAOwAAyJcMcybDtHIv'
    'RORA7mIQAOAA/jvWJib1Q3yR30ouasXesXApaR7iS/S2pZ5KHoiRAHpMy8jcqqoZr1FZ86zZYwAAAHB2o2xN6CWULsk8MbUmaVmF'
    '+m+WevYMMltYG0EutWxFCUITzziioWkHgYyCYDXCbgDa2QRWaJwCVYVDkUlZ0ASFbRDIq0dLKOwKLaAbY+h2FBZMhBUuCTHnSsIZ'
    'gIRikjxM5uVqSe2zhI4nJQGuk5EpMsiqZCIEJi5kI6Rm2E8I0hCnMjDG6aiILcUgl00mKUhwVIoBiB0VUAkUVAcyScfCmNC1qQvw'
    '5erRVItBRSAJltVg2ZYshJ6wAyNue8L0PD/xZGQsAMDmhW0hLEurYDUAAAAAdG0AACCUwM+2kBC2hRH2i30hIIZhLyBClhGmeQC+'
    'S5Y+JffFpfe2SOvRZJesXUruiwe+UE/DR9iYSULIkdSKkHPUqFkjlR1e26KzCwAAABhxq2hi2lSkdTL1TKXq1rb7kt5sP+2uCoMg'
    '7MPgvjeSiokjUS8BtFDaNA3EdAyFSDao0AJktxNFQgtr9gBYIoGQrJsoRC1QcoPjAIEFihMhMPICQ1vyaCgMVGmAhmgKWJoAzejJ'
    '027qkj5pLAVyeeuEgV+3a6IpZSXECdltwq7jmxUvj1zBG1XNlCMSXJmoMy1qVkpQvVveHVWDPUis1ALl6CKWJAx4EBKCxygWiI4s'
    'AAan8wPaOzsTuGJVIccGELLC3mxnqqqMAADQTkgG5gH0OkIGcYEAAGHhrjGyNtrG4Hjk42C/cmcR0cWKCgBeOwYuZlwTdP5ZqI3U'
    'jpGuyfsE1Y+Feio+k6m2AhVFJgDA7FpszVyjApk9oagGAQAAwPTUVFwrqMudBUBW4OkWKqhqbOIL9AkDoWhKGUtyuAMHQUgAQeDs'
    'piVvYmr2gaRAq4qSkxMqRWgKC7VAsACEUZYVGBmXrlvwCeNCKwBiDVkyHHA1gEKDAYCBrMxlll6EFSiQoSLdZJoFa7w57F4QaXAs'
    '9UshhZcXtbbnAOWK47WNMai9SmBTIIduuk4qDGFrJwKaQkkrm1ZOQA0IJQYydAA2hEAoBkYxW0iO2Ds5jREYgZHYEchmw9LTowUD'
    'T/0zFohNisDwJUVE9bzIOgY5QwAgANg7I0u2FQKTG1sYbBviUqwgMFgYAN47pqKFPkmX4M9MPQ53x1SmmHYIq+BrpnZ4sWFGn6uY'
    'WSmlQGYOSCZcBQAAgHhkhb7VnmDQRY5qauKdDNlkskOzdubM2ZIVLjakeIzWW/URQxRFrA1XoVGHoYlI2wiXQSwvZCIYg7GdcTfI'
    '6zASDR5kdSIDChSkwgCvQUBXl0PAeVSkSDi2kB07hxdXQpIZsiqDYaLt5uUuXW0hoT1hkE2YsBgGo0lEgCBrGDBqamHkdXIbpVAg'
    '0NCSSHuVmppZH0f6BAMAwit+a5PwQZYb+0JwSw7Y73ZUyxK1QYFwaLAs3YKBMC4AiAwGyQq5VcGtgdQYZMCywC/LAA5sQKCorP91'
    'ax0Z36+qE1syDb47ZqbE1uKBtxH2g+SXLF2NrcUDTxP19HizoQ1YOpMtph8sywYSMzE6MQAAADTkOjo/sTdkIx5ivjAbUkMaJ1Ni'
    'zU3ZMSK2QlZIENOdihC3W+6cKIGXFME2YECLAoXFjk6ZIbrSO1qGgQSE24AtEFEQNBiEhAgVB3JJRlyZhvBB1AgBgBgccaOwMswE'
    'rbTZ7ZnKqqNum5cH0FKkxSg0HQA2oQoJoumqBBjjchghBZ66gS4ecKBsBIxCg3VFIDfhggCQYxN7SORUMXR8QZ+sOZeA4JJtoyAA'
    'zUwfhwagAwYkIsIOrc2AYOCx5QuwYguMVoGFbdl2GBLEkuzQoQjkD2LH3NlPBP4r1jIGPbjwhno0Bo+1TpF6sOIJ9WhysWLT1mFn'
    'mjWYyNy2IU8AAAAAVE2r2GwmxWKxiqYYgFWbLFayWJtWjbQysGo3uJoirmJEghATOgSDDI4RkdULCBwkITlh9yRZyMGNVwgwq5YO'
    'wVhyYDlqiAgvM8ASAHYgYPEqgB4IOFqAgLVDYYgiQZbBmBANAKmATDXK7LVhAADUDcGkizZBmLYXOqdijyjMkXCBDKxuYscCU27S'
    'sZI+W15DlMPYIIxkR7YBUDciBYACKcQ7IxuF7WyMjH2XBd4Z6JNZCuC7BQDk8BYCDBJYCv3cAwgc2dvxswPtCH0bgWG3J6pnBbAB'
    'vvul0sfOEavO1yq10l0w1ilmPTx03lapp5GbYPtgsHHXqDliKknNftImAAAAAKZFHNVEY/FkB2+KqmGKpDHbcFaLsylqlTGQyM+c'
    'nyc2ObU0KUIABkdhXx2ZIg3CEAaWsK1QZkTCWIjAhGJR2yuSwIwUKmqIAIxBBqDkiWVNscAILENsN5QIDaxxUHG0ObYJJWc/CNmU'
    'gk6sHIPSAHgBCQDUosDEApuq+iYu27JlmY4AAIAYRqhoiVlIcAyQFDKZga+Y+MmZbFGcIMByN9QWGEDG2Bg9bRIAgPzUI2MBfn4Y'
    'njahorlbNzWnAII+GQQAyPITAAAAwLsAsg9E8wZRFTCydpFoYJDsfofl3jI2AB48dtIHP3jgH9Szye9Yyxj8kF74p0Q9Fy8GbBUz'
    'UuVi+LTTCRTGAAAAkLGk4hPU0RCr3WZYVFFRw1JH2SVrSSYxLDWrPUNSpqqGKTGxgYw6EgBaQUGFahBCmLIQxuuCBcQtC0AL2684'
    'yu4RGXjZhFJUCEQgIGRFtqxFLQyAvBuAxzI0dpONCWhCphJw2xmXLVkMK45tWJA9AMFaXdE0ECkei4CUptUEpmMkhUjDA8hKknpg'
    'hENKtYsrjABGYpCQrsyGIkdOirQKBXYcBw4Fiv6ilXujECFbpvtsTbZTJHt14JEACCDaEMCwFwBOAF5LhiYmbwdrcajn4i5ZGBdb'
    'B1dJqOfiJ3bwTJZHZmYCMjJnNkLkVlWVq1IOJEZpLQYAAIA+JO8dNQPdvgRWtVq7/+10jHTHfjG0haGjh04kNcWwMw4mbA20RJhA'
    'I6UDFcAIp9spYCkoFBcghTCDDcJBCA4cgTB4CDEywrJU0EROIGPFFgAAiw00BCqDC9TDAtONm9CeBGdfUWmhoxVA7WynGyIQAAJX'
    'ARQYgjVSYGMDkwDIDEqsEACMMD4XA4JxmEQWi0BCEkKO9xZRgCfcYBz56PlkggIEkkIi2QFTvZvYgTAqE8rKcx25KCAZ1qKCGmKp'
    '9qoAgO1AIYppn5ABPlsmWYtZk6gQ7MFh7JiXJWkeIvyDelbyQTT1KGVkURIgjKmiKLEVW+ysqjKGBPlaAAAAAKPG/rimuukyLNML'
    'n5pNbl7WdI1p52zMfO2KPKVMgZB2T1e0ETbaCeRwNcyEjhJ7bQMBDKEGkLFIj8E2i9ouAmFshxgrBpwQYSSBGxeJSBgGpjzQDItm'
    'MwLNdLFsrzCeoioFtuSVABl7kAoxGBjaAb2MwwW5mwBPQc5qUJtBYlp2RUuVZ2hYh8qpEk0EmJkUi0jbI0hL4JAQBmGwfJnDEgCv'
    'gAEYw3tutrexKMJcTWa/VjPdMX3/Gl9gARCTGN/bJRK9MdgOFIYg2ah7ufD95DAuAB4sFqaGOrjIX7AHJcFhbWJkO7hkf0bYg+LN'
    '0Aem17JVysys3CwlMYFqAQAAAJIxilk52MSx0dBseMMTxBCr8yR6ite95EkpqpLFCq4qBHEpUNt70YSqMFsSCgEUJQ2OAgAQtgFV'
    'YnBkIMlAegYByF0lUtTsbCRTIBEWvXkSCjzS9f3CAJIaryIbtdHOUuTaskLJ23JGa+yqQqgAKAixcQQBA3IpCeOqYs0iEBYI4qhT'
    'ZgH2olbGA4WLTHhJYKEKPVFUlLVKATIE0nD6RbjIk/2w7usep8r4vEb5Y8fIYKQAfAxJCu6EzDjQ9VoLJgtuJBFthZCFEHLHcQVG'
    'AJ4Mrk0ni4dP1RfsoZJjcComWTzSh84b6lnpBblpq9Gs3CymAuGLCAkAAAAAom7dJklpzUKiN4PIFHkj7d28vUbusTtzFqtk7ZLE'
    '0t4+RqJgRkIpVAbanGCDgpIlSpLb8oIALADYO6MGCwzJGEEozEIPAJKDqLCwERIjk0AVkOogW25WLGISQSWgNAAQriB3GrZwr9bq'
    'rWUIAtR3mhAZgDOZ9zJdAITWqCybeKhse3EuJkzZKhJ0FgQ1KQ/IAAVTq81MaYyFCAMD7L9l8oMJ6dqTZJkvPu1HXw8GhCOyZAGy'
    'hCMsMMvMdxacKZ6Qaj4g3hX2DgDk4wDeK8YmhXbxUjytUjvSK8a6RsTBh+Rtn3oqPpjMFkDK2iyCXFPVYKvolPJFEYUBAAAA4hji'
    'bLWogxHqqlhRzdkYa5sptZjGwsgy+EhLw1ALhSAMA0grDAkkCJ3BAtiBwbCpopRLApAFpdZkGxIIkUwQ0FAsEI5Q2yFiBAhBtzBS'
    'amdLSkgAABocepEYYmLkAMdGgQwZzVK2wJ1tgBobARhCyDYhxjFA2gYlIQYjCrhzCBwcgCqQWhirIAEQKIT7XvuWtra3q3R2F00+'
    'CilkQMDzE7DrqgdsSwt6hcynTdtVyAZEYNsett5IAUIJkBs72AdovhtmJsW2gwf5B+rZuBtmJsXWxQP/wB4SudMwkbDCyjWWOxod'
    'tlg0EF6YAwAAAMABiyFiFxGTukOjqYZX6pEMJxVLXRtMFUyrZG9ZnVNMC2TJQSzWDN1hMP7kzEnGpyDzguQLm7QELZWwhbWEaN3P'
    'M2YIQNNCCLEaYDFgEl1TAQYhk0M6wiLsBPfQCrG7NpgU2FxSCJNVUkqJkAKWxBDFhpgIEFi47cAFAADNkGJZLV0RBYBlgSCVtLqN'
    'wJEAsJKBUGR8e1bPqgpyBoF07OiYKDZy5NKNuSoAgIIwiBME7oiOhQWyvX/dD28AAAAIRAwAAAA+PDYuhjp46f2YqA2Lx8bHiLp4'
    'EX+UqZlcjMCcNVKuSqzU3NpJAQAAADSIqFHUcKxHTQ5202JqoioZI8Vum1G2LXImYdAJ5chOwRaKkCDeyr1xALYMYYsjACZOKxIE'
    'CBSVwNbSC+sCDQBhqoxSAJnQtHF34h2RGFwASKEoWRAZgTF9pCT3EgEMWB6v7mFTN3aP94BagcPWqAo3spcqg0A0aGFdp92riEBm'
    'HSHAyhk3LOo2IQIGkGI/Eb4kYfmogVwDTIglcPpqfpQPIBiBBQSCaG9bXYWGQKEIbAcyMdghoXxVS7tHDqgKAiNCxUBY+Cm0Acnq'
    'IsCWMACAtVduwlsDWygAY4ngRi0KUxQAAAAAHjvG3uXCJy7CPxzX48gsmfmYi1is+vyPoFjPxR8AQAopSjWVIKxjjObMVVnbNmQA'
    'AAAASChICTkmNbv/fOlYuNaSFMJVmwGGtUarawhCawzUWrBUERFjIAQFCo2yXRYiNsjGJhAWtiNAEZC2wDEQYDCBhABrMeu2k7Ad'
    'eICelgRASxrWshoIo2HGEkIEIYgLL1oArBmiW/bdcpNaAAPLUnXTEEpacc7aFZClgpQSkBo0y8Rs8hIDwgW2JxCAjACQiDHAuGmD'
    'G8AdAvEKOxYIIGBdVAIRxvms/fF09wShJbWtnwyq7/dSGEcMwgIhae8zd9dCCBkAy0J+jCw3CLDdvhkBXjtGOia1CbL/FnHtMHdM'
    'nUveJqj+QW3kkyHMnCWUtUWkCCmoRJkROdfiWrMyy0SBxzcHDwNgAADINtt5huATjGM9n4603DNNrbEqjJ0B5cgut9DdKBqEEaEF'
    'amW0iIiqBaoqaejYJBVgEAqANoASwWIPOC0Q1DtjDDz4JCcQLsFyF+ilLDaiyAyjWtnKLhMwgZZIkNghBuJ0hdiAY8ZtomCwVK1W'
    'daASrwQpB1QA1AoQuqPrLwjlIdanMB0qgB6QsMgFAYy2ZNUGPuYCuEZzD10Z9zEzGGQpcHxPoEASAHgnQoGAkHgndGwFMR1LQkLG'
    '0KKnRQAAAMCEAsB95ncHWgMAT2dnUwAAwDYCAAAAAACtNpMkBAAAAD63pNNO+vn5/xX/Gv8M9/H/Bf8m/wv/B/8Q/xH/F/b/FP8M'
    '/wL+/v8O/wT/GP8u/wj/A/8M/fr68ff6+/7/Fv8H/wb/B/8X/xL/BP8E/xP/AP8TfjvGosb6kh/4g3oy5o6pLLE1yRd+oJ5KbiZI'
    'iAlmsWyxlZusop3Ar0EAAAAAUcPbdaaEhrhYElRrVg117zgzZV8AW0yUcrMLY4eOGZQcBG0AQCeJpRaBwghkAVgUlgMAvDiQR6c7'
    'iIbgpmWQDBLhfcZyjMGQipzGxmA7FE4jCxyAy7HHSuGjpJSGAJxpjWTA4MUz4ShcqnA4plwyw1BhI6KcThBUKRkCdkkxFj3Gyi5m'
    '5f7oPWJTJ1koGYFFSoGFkc3WUPJxtZDW0jaao3aw3QiFAAoQWpFBoQErYK+wxZxYphXL+ADmBwBITUTyZITeEhVAtkO7VcSbAX4b'
    'hqLEtkNY8Qf2kMmtGLAW0w4WwY8Fe6DkQvRnzcmpVFUpB3k8TLUAAAAAiq2YRqJWziINiXUD9cpLsM92plFWDFNGhYpMsOXCexTT'
    'oqlA7kIqkENF1YYDApA6YAqwhVBXpCSgHIw4YKARyjZlITEBFpYssMEjhEMEClhlkHDgEUt0+qyBAiVAqADHoDVTJGlBYDIeDdhR'
    'aRgTG4kWyGpNqCgkFJEIQohNjUCqIJglsWTL4YLMABQGrHEAimwvaQUQxwGSDXkAIMCmOpG+yB+ky9OVe0fnDo4+IglVLfSDYYEm'
    '3dbv9niPbzXPtpGFZX0UEqP33QcjAP4KJlhNrge95oZ6LrkNY1lj9WDR3FDPJS8R0kwpZ8ZmFNdGW8xEWa5SQczX8xcAAACiLTXB'
    'rSzjf0kNLHQZNXLvmEd1kv2BMruPK2QqUBhmxQgxMVqcQSDcEI4lQE6wbRGIxkJgtQ1OLD1uqjmAxxEjbGutAwxNAhLI7ElkRVvb'
    '4olkA4AdK6WAmdYiRIMDKQWPkvC70wufaESl2Qh34E0sYwMIA8rcKTLF4QbBBABka44DjoImMQpsIQPztALTwUIAhuCZIMRx6f3b'
    'IPWy9araJtPAMCMYiPorTii6svWsbt9xIxuQ5AfWh1gBEFMEK+tKRAUAFvYqDP4rdjrG1sHF8iYH13PJr9jpFBsTF+uTJF3PxhtB'
    'Dyy2XLXmSsW2UScmDKpBAAAAwGoR0x6sBtaQZJn26opGRtYka6MRqzln8RAbe7G0VsnQMrCtXCXibMMOUlqTEBwoBAC6GFOZLdhm'
    'QbIAkLsRyHIIqFOEqywaCa2yBYbRqIecIqoH5HIqpsEAEWSSBhIAAEMUTxQrdgud+LVNFrcsM0UJZwQAIINsBFUBKBUCQYhCIJEo'
    'i2fWiqwQWmFjAEyASAAAX6mxQlVxiJFDh5GQLGN5HyThgwYgY2wRRoprBUjEAcuWzC7f2IpEgC2zWJjBvYGBAFgOACAIgmfHkJEI'
    'pegOFFoSvhP4Cw1gyci3IAAALOiGAL4rptHHzEtaBU+ktZHdMYsmsj3ShTdyreRmIzZA2DgTAk2+tK55pAqE12ln3xUAAABUXOLe'
    'S5RQNxyTBbLpUzPBEp/kWGiOIh9iaUIoNR8vAwJiFDiogBhkQGAkWAhCE5GkyHHTIM4VTEKGLiCKEAGiQVYYNCvGUiZIZVTcTsM2'
    'KrnBwlAsiIgAMwBAt4AjQxujUIoSskqYJGSxbFqWFpckegmAobZoF0IcFB61gkgAFtiFyk4yFZo0AFgpMAmmoYwgcLaRAkKkAMOy'
    'HQIvQEa/clw+p3Ldnd8ZVFy2t4VMEMQShBGCnr+gADDEBSDJ2AAgg0KrDenKNl0bYkSwA3cAAACQ81EVxMgfRoxJRwqCKgCgpmEt'
    'YQQAfisGeoqcS3iI3W3rwR4CyR1D3SPnxIPuaU09A3kHZE2R1VQmEMOsQuaYlVIOvBi+sJMOAAAAuFkQzZhnbLaoEoTKkjxpdGwy'
    'TEK47RyE7EkzQcmxvXATB0XABCImkIcUtjAAMEihHWDQABNpBVCVZYG1IP4vKh17BddFyKiQjBTKoAkwAAANQ2GW0SpJjsRpS/tr'
    '6ZwyAgtwZoTLMhkaNYwFEbFDuRrZAnqSvJBL2A5HMhgDLMaCxM2ggAV7MLhLKQCwAaxZ/QU0SFh93ayvGCAWCwEyCqVXk+pcmtW+'
    'q0IjgtggJAyzAvKIAICs2m+K2J9jrwBZQRCVRHUlhwUwhcBQAAAAhPGQpgMA3vvVIgU/pAfeUE8mvV/NYoQe0gNfqGciS2hZW6WU'
    'MlsphyIETwUAAADDJHuqyNG0J9qHtViY1pqzralVC2tbmS0sRZGshlh6G4IKZtC1KsRRMKETBKHtBSm0bbAKBKy2HYBCyRIto5/+'
    'hudHupBlr7FULWWFRARREUkKhQROIGkoRGZWADtJYwd42zsFaEITakohf6GQJ3M1pCEKMElgt4ZZkxwKTAgOIQhInMs0DW5ySRgZ'
    'QrbB4SI8AtYuKgwWIa48yBTgMwAAEK4AiyyQJGFgqPrvebyQwLYYE3qnfsWHVBZWTGlnCEL3YbBvABACRYGBAwBPAV4rptpH1sEv'
    '/IE9eFIrptLH1MEnfqCeR14QWSsLNZK1ZUfKnKoKVOAhUUSDAAAAYBBjjVd15ZluA4aKYqM21uYwhsVowxQRATMve4PKi9EYa5Uw'
    'QIfdCpAMyBKB2W7fkT6LZwm3hQ0OE4qOwsD0gWQRKMCULaQgcjAjNSLAqpJJMFDYbBAYU9urg0y8bwL1MwsKe6zr6pxFMFkGaizi'
    '0yAgBAEIEQB2zLRxaIPLMhiDAAAoiBCAcJXFki4UAEZSIIW7R2anLTXTMmBB1EaAxYiJ+ircWByrz1e+ZtJ0gHdPmjeyr+QWdfm4'
    '/5ZAzf4FGwD+O47ax8qJB36gnobB46pdMjlx6b2R1tPIxeQIW1E1auRmBfmIFFJdAAAAgK9XhjQ5gbWhyUalKiHaksne0k6xEcPS'
    'EEFMC5MxaYioKAGiiVhhdUeWcwSywLZjEJEQOBVnZC1a+QzehLYR7ne9e1mDdrAyHowbmWooAxGWRdBxBwpIAIMcIQMyOM3Egtcy'
    'VYqAhAKmgNBYRLgFmpIdAgjSRQwLoQQsQUAOTZC5uVM4jGj6ShsBDQDEQZKQk1akxk6PHFlIYBMC9QHXhLA8KvVhMgbfN0gGnqTA'
    'AvD1R7rbl7WMaZCwpaM/npow7IDkyEZsoQIAqAi6/0D5I1Rkk/WshSIqAH48drEkawfwZ01tJHgsU8/QFvBjoZ6MD2QMAeg5FRFp'
    'jlQpV43c8s0+UJmrAAAAICoxN/EkVmPGCbbExKkkVmBFu+4/zlaZfUNOG8vSEExgBY5EJBN0wBAlWj2g1moHUBkcACEAVrpxhYVJ'
    'yeRxfHlA7aACNDaCULEBgFxEAEi1mMjqMi5J5dSkq8tQDVEHGa8grDKt27aEWsjEYyxFjronq4I443gEFdGRdcdg18AoBtkVs1YJ'
    '2jmyyf3NuR0YkrLvkxxoVRbigHDdsaea2I1CFDehbneodwlsZACa4gCICwZwAHFDxGYXhMaKgoUQwv7IIhC2reBd3D9EMoIbpuyY'
    'l3pDvrAAlf4YwLICyoAbYsoyhNxmAQAA2PEtCbDEmwS4LUsAPhvGNEVjEn7DG+xBSW0Y4pqIpfyGpwr2k+Rm0gAbaVYeKedKuZXw'
    'EXsMAAAA9tRqlqfiBu/WLVab3VOJuDXB6b2kOaMexVoEu9GE8bGlCN1+Cwcr7MO+lxsZN6FJhACcBQ6xhCToCcHQgywGQgM7b0bq'
    'ysmyVGIlSNUCgBWLVg62RwG9sOq5h8FygI0SdQddgrVsRYczC6sSj6ZUJHHhhdE07tHaybhNHAGYSO4IaHU8VILNcNKdEzXAlUWh'
    '5gmAaCC6upNhohIEJkSwL5AQYFkNg10XNUOzpT+/vV8tXsxQqHOWMxI0ctxgC+O6BRq1A+QRUYrOSJBsG+sbtf9/oIKIigA3d1XO'
    'Kw3+K5YmxvohvHTeFmntyK9YupQsJuFS/VjE9XjkZjJnQUSYHF6qXJlJUp09mgQDAAAAJiJWZ1PizknuoKlBKgFN+6ZPHnIo8cZ2'
    'PICga1thNGocRORxsMJwN9JXAnIEYBIIiW3OnojRXPoyp8W2wAAjRSKEAHJAYRxiHFCAiQHKAAAgjI1oglAd28R2qzBMyhHy4FaC'
    'MjQ1jgPjdowEtMGOcRwLKw4slxM2VqEtGpVU6ExeVgMUQAKZQcKx4EFm2WRP2sgqTFvLAVjCsp61Y68k2wCCRuZfThAzX243VFUF'
    'lLwvJCIGuzdUUVgFAAAABgCwo+wHChxKjrXJsvqOQAJYAVXVVgAA/iv2OkW9K6DOn4V6GvkdO+0i2ikg+7FKbXgxDFvOo+bITG5J'
    '3sIUAwIAACymCOIYmbZEr4lqgGJkFrHPlhXLMWOISc4YZWIYqCiWIhDCoDDYRQAkGcmwgGExUSEZAXKCAWgTNNBgDI4jaxVDNgTY'
    'BbEDAyBAjoSRQUFCZRcRUeaA3QAMNC7srTrUaoMhwzVbtLMpEfZiNVUZXRvjQGSpwg5DBDBmGQeW1x6cAYPQVrt+wSzG0uJGlh0h'
    'aQQBAjSFsoOVQdvZuCsDsk0XhAAwALMK5EmyyS5LAAoJjRXvGwwEJtooKgWMZCGiP+Q0CLSxoq1EIwsQEwoYBwAgIhYWWHS3zaZH'
    'smzgYeAPMwoQAH4rFtIl94ML/6A2zBVLrTP4xYV/StRG3pCVSBQ1EaDdY8bEjOZIFZXU3PkmDQMAAICxRmS0RqOi1goF7IZDsVgT'
    'bU3Fg7dYEzuaURIp4p2t1iArIJDLMgaFmBhHgPIRihCBvApLqKM8cdiVYedAkjaIAQCgwKEytHJXfbgl4HaRSSYWsIHXiiwjA0qh'
    'NZa8gmFkQmx1k6EikvNRopEECwVdmPGg8hgUYpjVg4dwDBBPAyMVdmgsVq9gADBaRyyskyahNXbIkgVYYCNjICJLQqEMCCmmQgtY'
    'YKF7DRW53aqC5f71TUNVMAQADDiMGgAAAAA7dhAFADC3RIDwJtz5/xeWBU+CoKKr0bVmvtyU/HwD/hsWMUXPxYeab2vhWskw2EUX'
    '1iO+VMcsUTN9MAhAyNqQKc5YGFVp5pyKUHlOgmIAAAAw67XUL3gU7PWadZTk5KYcvKqUbabv4XdrM5R+8aOYRpSpxUgRbknEhIkM'
    'dgwChGxZRoIG6HEsTDtAWlgB1qCwEJZAyGSoaEWZJlIDAACGMFrUoacIg8EycAV4CZRCNyQR7aVPNXErflESnRmrRSDAKtVAAcSX'
    'msqRQ4AOR5JlGVM5O1MLKoGqARmWBbUSaJCqBRAXKrdhIjtNKGNwmNcMhgkFFEKZ6JO0A2unkIAAADBmBXAUCSQsS3tk0W7Ihk0y'
    'QWxkCVtYwkgAoE6oKGAAAOC6IT9N8/v8YnwcA8igVbINCwC+O47Sx5gtgK8i6nnYK07SRMrZBvBWRD2N3AwC7KQ52hqFskWXlK0x'
    'FFcBAQAA1JJNmWm0SlwSRhIin4uYhIHZ5FEckrJpVajYxHJM5AXhLioatbaXAAtbOGLJEQRgAEnCGUpELbdKjJHvow1ZprWggLUV'
    'SpTHEYDDSIGiOI0wGAURAAUgMBBJCXQIZXoahaLddpbFbBhMPEpAg2R18xwqgEBCJIoCRVBdNcoWjGIYbAOgnFE7uST9UiOt/2Aj'
    'AROLEdqhALPDAcReueRNenNBOGpjMDiu3sl+adU6CgCyogvb4Ir03L0kbtoEAIcN7rtBlwH0gQCeO2YuJm+X/MAX6nE0dyy1ThaH'
    '/IEfqBU/oKJaMFGWAcjIE0Ra8xyDm60Ul+pnmJmrAAAAYK2qxOxUk+s5NokJOUI3J85OS+IWam05WhJLERV7IRAQ4jWUC7SC22ZM'
    'ELIUAuGCmCuABuIhQBYIIQw1E0d0AMeMgOW4QCKQQE7AwCiKFAoHRqA4kAEDAII84R8jIsAIgXxyA2DjVkjKGKSgVsygwjONAGoQ'
    'cpqeBQeAAxmV0Aa8XgRWk0DDGMJRDIOaYKIIii4Mtv4PmNwBDEBctgQYIhEB7OMgUBEFxUhlzYquAHLnFgsDlhGCOFgIrByAJgMA'
    '7U0bF9oHQ9cOjdRVxPYuAAAAgEgA4K67Dtq4C8h4C94b1jrFxiQ9RF+oZ5PesNY+pi7hgT+wByZvUMiIqASwm2yFzNysMQYbipsQ'
    '0jcIGAAA1KoBEZNNEysCqOmgDslqGXBLQzwXbSWbVNF2Q0ha6tjRKJJCpSw7QtA2K0JQFCMHg8xeerhaIkUXOSCII0lNBEYdCYAU'
    '2NNmvJi2IbAXwKAeXbUSCDTkJOmAVlm1xOyJopmgr6Eje0sARI8wYGJ7NEDQxbQNUMooJUEANBAV4BpDhQYAIBzMWgxeWJvqfOEK'
    'RlqNbWFjaJVuwAEGALwAyAIIwFrs6Si2dYDWAAuFAbJqHy2bN/8Mk9ILDABUlm9FEtXfTwAAAKC1oII9liIbEQUAAN8qdwS0A74r'
    'FtrHxqH9JvlBUI8lu2IpfKQf2m+SP0T1OHIxQpjcNYqtnCpQPCKSqS4AAQAAplUMrRVRoXGUmk0xc1ibZjoiG7UfLToy3Q0UE8Kd'
    'OqGibLKJKvCsxkEIuzO8Jy3kAin0LIUIAAsXuCERYIeWCtF2y5ISCUMxpGEsrxjbDmzbM1LJxSoJwIZczkn4G6QYXq1cVzREmllY'
    '1k4AhDAkEBpCABvGplkYaqUA0SnQJhRVo6axAMS4/ZfbB4YEgEJrRWYFGRAQ/ZGIAnNXA2xb3NjCcjMypXfQKx3sthGu+8Kk0jgm'
    'AZC3QEiKhoJNYKCIwcRDHPR7HrIAUFXLnVGqCg4AnjvGuiSrxSL7by3Xw+PtGLAaGwuFFrkuD98pqBGBiIBoYRsod6pioyjw8Sg8'
    'qQUGAABARVUNlf279PQUI6faZNZzk3NjxoTMpqXWaEtUFcSSIx2yQ1YcGm5pbSpoCqs1kkESC6G8EOKWD4zDQAEmEtilAKTQlQVN'
    'gSEBSR1KCIcqy4uHRIgRyEUlAiOPCaZlWcSSYmNobACQlhrVonYNUgpAhhVMS0JFuBjJiPZgrC7AIVUUGEM/1TXLr9LIPoCQzAIk'
    'YwlhR+05cOb6ZZP0mLWY/C5bAIgohpbGACi2BACA1EYwxjEdRfsmNSAEkE0oy1EBRe3JyJLtTALAARh+SwYuJpuHsAr+OQ614u0Y'
    '+JShT5D8s1AbeUPWKSJlqQDawTaamWVHseXIsyUYAAAAQAWNKbshtNHk38VHOKdpbSUew2prwPd0jdXKi9xqARi6BApiBmGATCPS'
    'ceJg6OCBhLFBAAqsoGMcYsBUIktBImokESBwGiDqQggDrOuLBNHqFgIAWCwV0mKFm+MlVFvlBoEVejqSRY4TUIVtycRWJFmmQYHB'
    'ZQgaowHKcBg+lwqQMiOt3abpQrIWUyAAJmBkwBZSggMVBwgUWm7jxqDQCCTFFtYiLBQi2YbYMrFsFGIZjOUuoSEUDoXAkh10kKMg'
    'DFgSCGQWwVUMey/QAF77xSzG1iOsgieStZJbL6Ypsl/KKnTHWrJ25CJlK81RzeaoXCU1+YXJVQAAAICI7BtlpinZrRqmgs+Bkcio'
    'QfPGOvoAS9VRBM1IrqCJRYW7bsCmDhEcRg2iawGJJKmQZJuWQDgcG2IAQBElJKMiiQEFxiYSgBe4yI1PeGEs7YG9HWBmUBbWzF1g'
    'YNkrtyas20p5pcsJkawgEoTrEIEcSgWoTc2KRgrMYJvuxl6BLQTBEjtAAcAMRRdOAMSIkQkMGAaG7pAkNYSSQrDFVZRwGCY8CA3G'
    'xjjqEEkgBOxVeyMUwTEbIeB5TG82X2RVA0MxxVDTwiTL3Rp43RUAaBQXAADs3Wxshb0NVxPj9aot/isWLEXUYTxkX+tbT8VesaAp'
    'og7lkr0t1GPJxY5hchfXalQxU8JT7r5BAAAAwM24hjFgS9RI7ZqKqlq2aWE92LmSjh7tCPfbRqwgYIWMgq63MFDAHhTiuN3oTgSQ'
    'BAKDRGy8BMIhLmzaJQuBHTq6dnqQWHK1RW5GgUzViigosXTRCTlhDy68AOK5XIpJjwCkGUoAS5BhZKZcEEklBTK4AZCr7ZgyyjCR'
    'ERjGZoRIda7Sktdbb5eG5ykMq8c840EWsgyOzPmFJbIkDHVGGeb0vCMjMc/MZzRjZC7BK54WQ7ABrgMALDtSbAkAxC2Su4F+HJMA'
    'EwARI88QSyv7sAHAz5sCAV4rpsY3gzhaeOANtZJdsXY+g7haeOAJ9Tj6DtKpCDIigBlmyp2UK6VyzK1Bqm8QAAAArNRotkowRbC2'
    'MHs+NdN644yj61Nf7+4SRYl31SxHDVK0ti6bBgUWLWQMxiH2Hh+4qbJUgBwLMIxtmABKEzcAOIwb2oEMPIQJgJQoIEBYdVCorYsG'
    'HLuqhCCZlMpr3b4WhE0RnEAphcRV2dCNqXgcpyIJYqh1yJe2xAAGNF1UxTdFFjxYXmI0CBeYKSBKgYDQBhkqlxs4DJIM2gRPtkG2'
    'bBzLSLIkGT/3FrIBLL0I6QhBUclHcvsUkCTBEwIwgHgBABg3G7C1IXjGABCYvcSfYlpIz7sgGBybsJPLihoAkPdv64SNAV4rxsIl'
    'bwfwh7j2eBumwsW2i1XyA/VQ8hbJKY6hKGODCeZo1phjVAW+ufMXybMLAAAAMCnSA20Iwc06qOokDsnOtamheF3cKLyh8U3sBpXl'
    'IR7I6hDVM9DPZjY/b6E22xIWIhExoVACgnhqpvAqdZaG6iZdcGRaWgNibASdEHUCITTQ2ivoOu6qZVQpBCCIL2CjkD04shGG60pl'
    'BYt5Aman6qMCtgaWiqrKhirIjr2muTZ2J80aWFWCAscgZTKR+VHQAIwhq0OqRwVCrGSaiqLs1gQAhggcXFkwqR6aAKSqNQYRIAuz'
    'V5IAAjDuoheY3ujxjEwUUUWxMPbJsFd3TG6KosMNvamqqOq2LAOADLYMWIRiZwAAABE8C2PsJuzcggIlsndHZRglcsdxVQW+O6al'
    '5iImaP6gHo/sjnHtuZoLWvziwR4U36C2zDKyVhWEaJtV1cxss7J2ppNqEAAAAFSsYDDRsRuRivzAYC5JucoWfFKRoA3UCu0gCFoi'
    'gWTRB0VvOSpHRpjAshEARoUQHRiHAF0jYHC44IwxGAGUUZ6JgwyFCK2JAShUIEJnG9JpLcwtCwFSkVmQVd261kAklYp4sSxbKROG'
    'EwBFm7WjckHEoTOpBfKAWDDR0dwxBYZx1MKxDEw6+47iUSmpGFPKEo0nDoYABA6+GPClULLzDcofLFkSRnpCbcQLYKtjWdqxk3os'
    'QFg8A/7xGFgAoIgAADBGEhgZ7wRMMsiIrcf4pgEAg26EBf471q7G+OIS/ViV69n4O9YuxerEJfqxlevJ5GITtlFpxLm5KxPCHUMm'
    'CgAAAICpWnMOjoav7Na4PTINArEztbAzc64kS6okoVmyJCSiMWbyk4ihK6+d2Qz0sAuRMFGKQAhCzNIIYwMS9IolGxsElhZbMkE7'
    'wATY+AQlXJyBCKff364GxiYwGACAUZI2ZRO6cnlGpy2DCLpPDMjGCQQgtIAx3SFUSCwEFBgpBBx5SGxgeDDgcDWUshgsA10OCxHt'
    'Ei2MsEGKa4UADK8Ngy+gN+GFYp9qZggMVmBjO1iNsW4FANidCJcUStl9DQAAIpC1x/uyN9l+ArpBKOmW0AesAAAAAJ47ZiZF1sQH'
    '/kE9G3PHTLvQDl74BzXFB5uhLQlJEbVRYK8aKVdVSbi3dmsQAAAAwMiJEek8dQfiNqdJNuRbjPLbDKm0LzzJaksTGRmY5JsMvlbB'
    'aEwEE5OKcCCVqTDGABZ4AijiBWxhghEgBHixEEaEWGpbAHs3KwgN2EOBUFoYCIihFYo4eJ7QUjwT4bJhFjWrqcnG6t0xhNk2qwmQ'
    'ZyjICAE0CYRRMAJYABwGYKhFArSEZDolAwxgAjUIkAEgoc1AwJrdKyDbSDPqi70oRgjcJGNMxXmbSASAHCgWkUCA9NEERUG1L9/S'
    'XkAGDGDLADdBKIADVc0YW1NFElPVCp4jljbcywo6AAAAAB5LJkCJ7Ut6FFmo55FYMoFL8r5YiizU8/BNCnVDiFSAdrJVZlOxg+VI'
    'uDtkCgAAAKCIWqy1Yg3GVq0ZA181rQ0tumZpREaoITlxS2FgtKldQSgLZ4RAMcCghUZIRgKbBJUDABZGAYFHHlhCwpiQ6CJ54WUv'
    'QaABbMBjihCTkmMA8OCTVGYyHUWREH46LhEFC8pkEYLAF+zttDFU3JBgNdJ0kVIOsV0VqFF3o7jS0ntzFF4CMRIIwyREiimFXFwj'
    'WRFJCmUNXTV8fOi1PpkMZ/isIhyMETg2ALaloAsGFMQd6fEDKK6l+E47ygQGeL4F7XahmocbMPEwGkgGzgC+O9YsxvrEQ+fPqmwP'
    'THbHWsRksbh0/ltjdxAvJhOzaqRZuUoSw3MCAAAAgKmCOMbVIWZzHe3WKB0aV9NCsmWzxtxBQsKAyN7Q6k6wgj4SAipEI7SBiRUS'
    'EgsJWbZxAIaAwg0DKk2zNthhk8LSCFlWug8DRyTAaBUABlYNBC5QA6DJfN6ZPNKaNULvOc5reNKuK3LcgFiKbDqlFyjGUxklHTS1'
    'mi40FRZBtZCEInKW5UogQiWcJmEAEoGg7ZrQLts2xFGKooKSQBYCQqf1XEfOMOi0yasm0CFLGC9YCLZCEzPZAKD7XQaYIJMeXwlZ'
    'NsLuvhAE8j4ADo0EnjsGJiWtQ37ga0tteCtGJibvh7wKfqxFtZEPSVGliPpkACkqmZlsVWzKo1kloWYrAAAAAGCli3eU0HvqKyEi'
    'PbtNm/FSRlMwRpkmhuSr5hmiUIKoFMh0jTEGiAQyGOwEjAI5KGRkyWBLUE5rRYRI0ue5W5CuExkgGqs9GVZFZDdQIgkduFISekE0'
    'BQqCKWeoXDi02cFaawPiu5nVypZMoFgZzowEC5GtZgcVjBHkgQ+uW8RAUwZ5wCUZ2ZgkQKzCOEACr6EmlgABxoRtDDg8Glxtz6f3'
    'J3YShTK2HQEhE1NIRiHR3hKY0B2HZmfQhsNIIABslEIEC4xFKZ47piIltUm58Af1bNwdU12S5iRc+Af2sHgzaUBvMCtVyimzJYk6'
    'gQ8AAAAA0IaaOFlIlHiZilWVYYqP3CRnmm2OqYUqVIhCtNcdS4oQYuIyHUk9CEKlkIxW2QIkQQxMy2AiRmNMYeftPBBVUAVhJBOG'
    '2KC0sAAcG4hUHcYJgGqBF6lKMQjHBpRGsWtRfQOxacIwGtOosW3AC+3zXNEdlatCEtEObZbiBk9bpeREqG8AIkIKBCpINwCm4oJY'
    'UwoVxoCFw0xOtQ3BcOvwI1OTtgKBTLAKPDS2p5IihMICLBw6kxx2LOJjA+RLASAbQDiIIwP+O9Y6xcYkrPgH9TzsFWvmI/0QLvxA'
    'PZncTCYgWz1bpUo5DSZGHo8QqgUAAABI1qiW7anhbK1ZQgpuiYqfGTKnpo6OD5NDhFqSTw82ZI7BJJGsThMAqSBGYEplpikIIsUU'
    'IAwSOEhaKCSFsBJsXl0wKYcUwCohBGlaUgjGLgRhQZXw1RMRV4INM1ImoY1DWO7uuRxyJ9zWiARyFSjKOg68vPPTAix3kACJsrtF'
    'fJTGWB8+JyGHFyJBCCAiATBhaia+SnFJp+WXnkNAHO6c+bDzo3peTCRMKhgTnk4xc2TyKTggYhr1A2wENmGn0W0GsG2Jmyg9bagA'
    'XkyOPiaLiVX0H+ppODz2JsXqxIp/UE/Di0nDNqrJtZxGk8Pj5uMFSgwCAICYkUiTYVFxbJB6CpK65lvaW8mWFc2MYYm2jVVrMS1Q'
    'VUEUxJEYOrAg6OC4hQihhUSAUOBoXcFCGEAKgsRAYRnsCSiSeIfY0MgYAyEf8UkzZvhElqeEvwACViQbL6QkUEoRmZEZGyZMo9bR'
    'K5af7O2IGhcuqHaLR8VMI4rOxhC1hBIAKEthk2z6oqgDSB4IJMVty5COZwLgzwBkkNeUbMuGSAD+YjZ9eQvZSCBCRwnJMdmzVc44'
    'ogCj4ediOAPh7oawdSAUGsET5wOAbMhkAN5LZrEn742H2H2VZns43B1TU5vU1/DAn5KwPTxyMQkrXWilXCll3iA8KQIAAAAgVhHL'
    'KE4mm2BJSkhKMEnUgFyeHWNELnsxBiNxu20gH1MNxVIxYWjbBMJhiDj6JFw7XEtUj+0YQIotwEgBjkOwIEEkRgA2ChZj2sZ2OGaV'
    'iQYIF2WyQTRA2yHh1m41CnXX0tpHLscJcREnVOwmp2iRiA5roowg7oziKubey8gxGExV0jTpCPCJ212SfMeZbS3vIEFbq/sREAYS'
    'bAE2CUyQvYO6NggjwGAZs1gGQ+nanjPicxxDlgjilcSYUHdUDBw7Diwk5MB+kyTQDgAAHkzWvmUTzaR6gv0cKR672DL6MuCA/Rxe'
    'TGZ7bFUzjWYeSXOQUFwFAAAANHh/y1RDsjo43dDUhBFpZ0hlIc1OxtS5NcsMuyvfJcVEQ1IJwrjGSJQdRAMHVqgVAUEIMLbx4IDG'
    'GgwGQA5YMRgKRBg43gonyAZQVHiqKbKgxVOLAY3CgITlC3iQgFjyOBJSkCULaKhVDgNXYkyY3YUJbuLerUQjMsR0sgI4NxLS2WEV'
    'Y3XASyDj0nQBk9BEbiOsOChwwk0ieR/4z3AsPKTiWpC4x40ajCHGMgQSSGHEYif81GqHwk+xlSbUBeA3qfnsX7V5ircBQA79bAKF'
    'Gqa/HgM+O0YyZWwH8Af1ZLwdQ52S94NF8uesJerJ+CHF7KkkKyUBoiDrRxFpG2xu5lzNaok8+fouAAAAQG3jOtI90l0LBhI2WZFH'
    'mi2Qtqhht2Jv4Qn29kkA9BJBMMNu12W0dvQYbMogjGwpkKTPZI4vFyguECATYJCE1hSootkPCADRdwNBl7UcrkWR3sTaHGOrKkoq'
    'EDnDhC0tQVS4TRopSVtRWggD0Mpl4f3DF4o31dVxWFDRAGCDWdEUkuICqUlAABEBqF2tigSBUqtFx4CFsSQARYxt2QCPzZSa8pfY'
    'umj5KzKCL76cqqHJJJYAZh0AX426cMy4kRzTNmBuaV7IV4UW4qUCoBnks3bv+GcCIKCy8sh2lJgA3isWxifVwSr50cTURnrFUptk'
    '8QgL4SmY2ujNtA2wbWZVNKqKKR0zyhF/AQAAwFRT1Go42tQQRzFFAFWr1TH7JJsRV1ltZDX0EbopQqIoiBIKLEKFMkYoFpTAYBkH'
    'woUd0BYYG8wEK4AwIFbjtpAXRBi6zGBrTSCXwxUFSAJ7aGG3Qc4CAwgIrZIU2kEZ6CZKAwBEQKISaU8MLlREsTFIMi6IITFmQD60'
    'tmpJJNDJEkUnil1Y7pF7GCxAEHBXcSi5nl6tIs0UdoDcVWjr2caBITC2vIg1VGwsuqEwgQHZCtl1HRpbUrgaAKzAGQCQXwAAQJ0Q'
    'Aj+pNwCAwAK02H68PxkAgOsWAJ5Lhj4lWweL6J8nqQ1zydjVpLZYRD+epB6Ln4SiNjIVCZAiapWBNbMpjcoVtVTYWiS2GAAAAIxV'
    'aTmrdamYVYyi3o0+jrNZI2qIkq8ZYVtMUxVzIpkQsMIJxCgYZAlZIASAwXTctjKXiayY41ZIU5IAAilAyGCFbgK8QHtAXoJQIDMp'
    'wSCRMGYGGXK3Fg4ILGmhtIpBDiQRURCKhLHHRbxUvJQF0kBUIgrFUmjsTkeVVoQRVK3EAKoEmBR4VZpUZg80UVxpRy8j2+5gbGML'
    'GYIeAJiOMTbZV416/J6dfZM9MkLlpoqAAB/tzNa1NofGGFl7JQAAyhnoTVa9LAAAAHDEhzI5AL5LZq4kj4kL/6Eeh71kZnqsF/GB'
    'f8rU88jNpGyBXjJrcG1w2Eqp5XV40uINAgAAQIOYwlx2tPuafbewBMVjNAbb4deztbEqDrdINDuOieS1OVo2Dhf2EAhnlNgQgBVH'
    'NrYABF6priwADGAkHIq21kW4Ui9zdg1gQQZGvQjDLlgGEG0Y1wqSkHpqKAtPHxJIiL4j040WA8iklU5rjWKVGghG4yYBmi4Sq+KG'
    'BgCPl6rEUjnQwZB5wYJGAESBTcWLlERHwkYgARjUiQiZLd0UjQyBiAiwwJZg9O5x+rYorKynu3HCrM8BBlAyg6qKkI2FKNjGtkFe'
    'JQooZMJQOdBOPmEYtyULAADeOxbSJ7WLS/W1UCsJHmuXksUkraK3tbgehzfTtyAi2QabEicXW852a2kTAwAAACoWSmwh0x2qqcWh'
    'AsQ7OsY6Bh0sDiDSaUalZDUMUxFSYYfdNMiAFCTEsFFAyBIuq7CEjRRIIdh4j+wmXAtJroQUQkyoROEagBKAInAGUlwAgYhLYWMP'
    'soikcJESE87GbBvS1o0nG1URAADK0eqF+tD0nS0KJSEQFxkPguk1VmGCeAASZIdugAQDBNFgYIA0NgUIRxYhJAmADYABo4gxKGAn'
    'hbFDFIQhdEBGtvs9lur+vJL9yqAwQlRv7Mi2N8iwoxfYPKQXAGB2YBNHi2EgyO4LRFRNAEC2wr0KhAWEAPQyna5CRSxGfX4rxqxE'
    '+sQLT6jnklkxhDFSD+GBN9TT4VsIdSKDaqQEw5x5MH2uYpUQkvsWAAAA1PZfJxsbvGMliIovqeEmWx0sCzs6gnaOTdcKKuIJvWei'
    'FkRASBEtYRobCIIg7ADkAAZH1RisSBTyFBhbMgTGMZEUjxOiqCXMAgOmbDAEEonvLinl/FYpYjFDtXbH5MrBe/TQhoMI1dt0LS2S'
    'jgGN1/S5loskcMVuK4oUKAo9AhVOAxVbHvAkQAUyalaCsRGVCLUuBYQM9l0GQ0iALUZ6y/ZpnmtLY2Y7tY10bxCdqNHZs2+m/ZF7'
    'R3oPevIBAAASoBtFAIAIu3reEMZGYOiGwhpQyNmjqEkWkR4AhEMHu51ZK/47lrEmxSQ/RG8nSz2O9IqlK7ExsYq+1tQTk5uJ7SXY'
    'HRtT1cyj2AryAt74MAAAAIiomti1ipW8l9Zr4gP2bA0Sctebx03VR44564g8i0DVNA0Ja0UIoUOkE0gpsiN+TU3uA58liAoFDmHw'
    'EEGBITAgJIGRbOLQwwgDgGPAgQHFI5JyMVhACJ+JiJHibQUjAnaB2dBAY3eonGF6ZQALPNBdXW8T5USlUTQgcDYld4wtA0mkxxj6'
    'NHyHGGgMGiYRZIQDIpq2aAcCY0LsC6q6neBIz/ArOuJ3HPk19YRkEntmtoHQUj2rgeABsFZERMCEGJbuALJAnRAAUsJStLEMwhta'
    'zAPeO6ayxtYSLvxToZ5GfslUtpg2CRd+VFNPhxcTIU2ucdcYNZgKMbwgv8lVAAAAMCzUcNLJWEMS5CQRXJA8t7DDsHOsWa1aMWr6'
    'FQO6TYVhiIIYBYS0OHQbmtNCanrgXq9i57kvAxkxY8AwCjRVaEIFGRBiI0SIkTAEBZAQJbQBQIAMLjvEGtJUjYSiiOyO29ISoCQ0'
    'ci5NjwRiRiBFCgtJHYVmWyECDAjD6mKhbQR5311Xbornh+7EdWgDbc8IKJcEIEKvJgYapTXwBMA2AKw2cXhmJm8wUoc3vSfjT1Yy'
    'rSDtGLJ6koqQ88ePPESxFwHyRolhAAAAwo5jodAQGi6IJhEAXksWOmbUxUv1tlBPJbFkIWNGscSXzm2hnkc+gixmFDJK0NOIMrL+'
    'lUi2qpSrimWDSk2+LgAAAGAp5aM1PsRJXtn/J1eOYbz+SZfa3P4cnmHRptqb5Fsgxw4YJ4osiB0IQxRngmspocJCJIvVjlaTbYQN'
    '4FU1DkYgG8wCBLhalC1SMlTZdhcQBESSgBpYIFgwz6YoRl0KF2CdodJ4MYQOR7FLlui4y4NLM92gBaZ4r1kzB2BwFGvAECFB4TLy'
    'NmuC9uKuYeSBHnF1FqgEIkIKAUDM+hdkzx/xxRlCEtmZ9f+mGNXZvCh8HlfPXx89GQSW8LfAFhIgvQMGhLlbxn4KAgBmjRCNLWS/'
    '+EhEFUR0r75AAL47liYl6cSKJ9jP4m5YmBQbFytxMNuXoxcZsI2qUZUYVnlEajYIAAAAYgRxsC5Iv6nYHRsajTRBrIxIsskmUy6X'
    'MxO1OuV0dGqfCyKx1yGIbo2tdCpAXhjKRCThAiO7sIQQsSxiRAqD3ULYshRYCCxQEA0BglUCxIApBKvDmKYagkqg+imGIibQCIxL'
    'kDiKupNuKh0nsKgEtkusCQIVE6noLsZE4AXoAGK1ck0gGOBH25KhB51RpSDAt4gtR1QiZFu2zNhoZfB/62A3dGpq7qI6Fu/Ypj3n'
    'EBJuSffk/ysbFAAFBiQL98/Ytg22nvqHbIxDXY337hzYoRTiDyGUAd4rls7FxsEDb6iN9Ia1drF+CReeUA8jN9vTX7CYxTZTbjaZ'
    'GEKoKdU3CAAAACUHVxeuEqdy4qwlZreaIUfWsT3369mhF0UldsylYBfZa0W1YIWdnsw9Qc+O0BiCQMZKlC4zlAKJTFsWQlR8LYQU'
    'MMa4TDkLcNjBhQchaEAm5bABEyLbumIb2B9ilX2qRBHLt0I0WXaHR2qm1mLR3+S1CspanTpSK6WsCwtSLhCT0dBuXa0xDDXNAoSS'
    '4NmJnAAAXLBOhqR0c2+5RwDCSMtdUek+Ch6j30CPewcYngQAlvThpqc7IrSegednACti0Z8GWhkgJmCHFgB6lqRQtoxvbxcqCuvk'
    'Ibui8rbxbmFoNqEwtAFPZ2dTAADA8gIAAAAAAK02kyQFAAAAwwy63lb/Ff8e/w//Eur/BP8f/wr/Df8A/wb/C/8N/wv/AP8B/xv7'
    '/x3/BP8J/wb/AP8G/w//Fv8K/wf/EP8P/wH/DP3/CP8a/v8J+P8I/w//CvT/Dv8S/wj89J4rxr4kq0t94Qn1NHobxs4ltUv9ID+h'
    'VvIhqI2sylpKIGTUpiwiJzebU+XEVkRyPyfFXwAAAFBFtfW8VI21WTwI1cNMw3OnNbO0xQzCMHQ4WupU44SIZAfjJBiFTIEBg4wX'
    'xRJBPBzr5QYjJ2DGscJABEiIAEcxHQMYFTZUCROpYgiwACrLxtZgTE3FlHpKcBHhMIwqMj09vS6hnQ6RwRhD7QpMIIQUuPDgwE03'
    'uorgQXrkwmYgBLABxmgSsGHt7AkltEpIyDKLbQABKEdw3XqNa0CWggUJG+hIwhaSkUE46sAAiHERUNFE5CyS4H1bFoCEcRQAAAAA'
    'EKFF6zcQtiQLG8cOA7SoARNs/V45GsACABiDBZ4rljIm+cRDdCOtjeSKmU5JPnHJntbiGpMXqBIiA12rKuWqymFw7w3ufBgAAABU'
    'jVorVtRixaqK9GBFsmBrhBVDTdPeArWwhVqYlqK50vvuB42kALzaNhAivAoBKyGrsKFsBwILGwAT05KlBUDhssggKgSwDDSQKUMH'
    'YRhgiQQAcQKHaRNWxT25tjVrF/T2zHax1yIAwBIRgDXYauzOYHVZEW3DWG1XwpAOBwADlrwmFgJkopQBWxpSJAmIZZbDcdQWCMn2'
    'fpZAAQAAoGOMJWwbFtksW587CoUMDmUTCU3FbrVUEREhq4odGZboSs7KKCSLioT4gQBQBxsAOaiMX28Me71EVUYnapqMyLRGM4sa'
    'AO5bbaRAkm5upNgKAN4rlibFtCX/kv1APY7sioX0ke3gU/SDUM14sywwwTr5Yrg2x0hloG0NzokBAABATNMU07EmpulgOAgqKupL'
    'gzNNDnZTxXQyJVbFMgsJIqaGAsIVISSMgzBuGSAUQmCBISSCemJiCJZBEGkbIwBqFiMDQDJQ75xXQwFxAQuQhSNIhMiw9UihuqYP'
    'tVeBiWSfhQsTToedS4hACjUErQM3/a4JLKnWAsiNVdIgOkCEQABFRXwaYDJAIzPLgGhROLCQhWWWfpFRmmz4MtfhxseM/P0YgqAi'
    'iqGsETS507PowaayRkUZtyQJ36obAwZaAADcEYDVCewmCFFHxLHCwIJAsQQAAsDaORJYSCFCe2UaAJ47prLE9IlPwT8D6smYO6Y6'
    'xaxJ/GT5B/aweLMpWmCCmWq0M+fKLTpaafwwAAAAqKMaZQQLYvdJCcVUcQtxazTlRIiZMSEIQ9qIgohM4O4udK+00R6HO4LBBhki'
    'hDFxgc9yYYdLy1jMYrAhlIGGcYlaIiq1Fo1CQlCAEVKBR6qcbPZD1ADhEBRB0Jg79OxrSGYXJWhkzXTaTNQ0gwsiWkXj6vsFq6ch'
    '0BLSGJba0WNYrh7YJtCyPIM0GPwsqQKmMSpDMwCFlllnBbsEGO8sulgyRiAg1MXAoJnQAHgVCMARJAnJZhVIGAJsGWHh4IUkBNv9'
    '1P62Qk8BqjzAPMAUldQQw0QwAL6ypSIoIpgGaiY2Al5M9s5F6+CX5KsiqA2Lyc6keE38hq9a6sG4hGyFGYPSiXJVMTpng0hGAAAA'
    'ACigUtXn7E7a7S4WtzTdsNNOC0sTW1haSNBHgphBgB1ulrx1A8RmmBqFVkqzjmxLAmtFNbNKtbqF8GoFGTa05emNd/OhLQ0FlmEc'
    'AO762ocJAMCU226HCcGNRMszS5okS9LIALCYFmVjdYgkKQ4jWYAGcEwLsAMKY0wZAyEJIEMxKCE0iZwlPCKxHqG5phBaqSuWG57D'
    'oEvoiAFjCYSx2DmUsHaody+0IYxlMHuwhY2sbmgAhIAg6BoAYst4AJ4rFiyGOMQHfsTG1NPIrliwGOIQL/yJjajnkZvN0QMba1aN'
    '4lRVTCAjSPFhAAAAoDQgtVEtCY6pm+ScVdCcxda3NlgbXAerNYi49d6M7gj7MtYeh5ZxdBaNAQVhAOrOYmxASEhMzJBtC3A6cCIh'
    'A6uLsUgAK1AYEzBrawSAFAiwgcahKaoTDbUCgKB7HGLfXiL789tr3+6RMykLNa2YBYE7kBghpgRW2Ag0i6RwIMJFSqQZqlA7tggE'
    'QEBplEYASmRjWPEg1tmOrRzCAaYTkv2esQY97lgWdAKQQQESlo1lL3Duwtj4zt89k1cGDFFAN5IAIJB0RxKIEQHY9vPz88MA/wF+'
    'C6amZOMXRBNxNZLerzAuQ3tAPaw1Ig9aOUICFacKKWJrq4pTxXACmbnlt0cAAAAgpMb8bk+Do2E/OaaMBvqKPc47XqZbRAcLS0vD'
    'CmJ3ihC0AqJABhCEISjEJlQY92jkJxqdkAgABJSAUJgqU4gChUEQCmUaEAxCoFiKByDAoSzAhQEFJFCGslUcEDhgw7NkzYoxLMR2'
    'C81MZndaUeGOW3SU3SSt4X7GyqFZxDIrWtUQHTvRmoojHKyoebGdqg9n0jRbDpIlogLFN4sByITlZXIFkwLTwbaEJWERuwkB7zcG'
    'LEMsmVAAEjgkbFAH2ewjALAECjCtDIBpmKCJ2hYV1R10HStrViwvRVABBVRHmLub3KV+YRcBAIAih6IBXjvGpiZvi5X8Y8EeKJkd'
    'A52S2iRexK8t9VTyScGMlIVeFglSEK3pVhlpyyOqnIpliSEQ2sQAAAAQJZW52x64Z5RcakOkPH8c7yv50Dlz1WCYktWwm2hUioaE'
    'FgQ1QEUQEmJCr2MQIMMagg7sKARo1QzY3TYQ5EyLYgVh2QpAuk69LJAtEVAOV8QCgIACmLZqKEfunrjCEJrnY62mCXh1eoTCpkVg'
    'cPNeMRTy0E4vmCmsSsdlMAmDkMQLZcmni1YaiJTdUEg34vq1VJgQSQKqDAoBuYLnDbv1lXDF6FksO29mTsum6GwTowAQX0R2w+e/'
    'ai5nLyKIFdYXQHoWAO4NAQIABLx2PoUqBZ47Zr5l40t8yDbU82PvWMaSbUw8RDfU0+EHzCyiTBkpwRZRT5Skkauac1RVoIhmWoMA'
    'AACgXiSfr961aqyNWQltYqf9UqcRM1oT6YSbIhiFe00PgezQIsBIgWxATQyAgQbGRJGCMjJUGgNRRQCDqJgAEYrYEJDGEQxAQzNG'
    'g4n0slcSsMiDbAAAIGhzItgTMTG8W6weAiXVqHY4kDEE2ArKloSnGwjbhmaM2ioGANOBQWAWM6PO0IAFwDBLt82SpJdq2SuFskEB'
    '2BbdgYY+n+w1QgEylgTSHuHe3/k20ISRYTyu9zZCfZ5FACcA2FaEZCSFoZAUD3BHAfCHAiKsNlX1MXt2N3ZCCgPZNgA+PGapR/SD'
    'S/N1ulLPJsNiFntEn1g1T6eXeiq5GJatUkqVBlOBBIInjb8AAAAQpRYxnTRsNkyLNKiqhDPkRtu2GGFazR4LCxOsB0QsIpefHyZr'
    'ZwcmdIDVIiEU2LZwjGgkjAltK7CnBCIQKDl5ci9aMjkGh4RlY90qQqGUKzFBLqEF4C5SUJRhAAGSvGAXaHXYT+zsGKchkIAVRMlu'
    'kiKSMwp40mB5aEuRDJTjERQi4pMI60SGlylTRkBJIAgRSxsbEQhb/NC1YaXN5Rs25NdrU5Pf56lybuRX5WVFcXzVFTwEkKAjopII'
    'UIvsuG1JxBR4E0FAVXWQF6rILQxgLAN+O2bax9bBJ36gnou1Y8pcTFziB74CUE9PPgQ1BaVSJBDSSZFB9p0a7MiVWHlyy0drEAAA'
    'ALwZpayVJMZKGKMoVW6INmGeGhQEihEqMwSmwcIOA9U2wARFQEFA2yLRdkADqP8KsA1DIbCUIQQuBwuOAQdJPG0CehuyAaVsHDVz'
    'H6wbhKQFGQCwMKiAcACzU9A47FwmrFIGe9sWLIMTZAYIQDvAsEAy9jQlGQgbkMES9gqs1bRWA/UsDQZRyKGc5RgVMqDAOJvtZ0Qp'
    'EEzhCIJ3dG6MunVJhE7cROGMbSIwYBnZyhE9hTK9HntvawGm62gQCpyoIGqq7hoWaoGNYgdNa0THgQGeKyZkj1gTl+LHmno8Uivm'
    'ZA/zkC/F10I9jtxM7Cbs7pgVUzVGVdaoJaRvEAAAALw45+rEQXS0eHNzDNMko0wPj5eOseQhN+xQ0DwyEqQjgcLYdmB7W44WUI0k'
    'pQkEYBI7kBIMAFJoSQyAoUJWkQSEhAkkLaxOhDHqtJDkCIuCRAjwxNAUkDCAHKpCiJSDtDWiwsoidNMugWfbgVgNBRXiFSwji2L1'
    'AIAAQ8XDYhsDnukoyowZBmIbpikAoLAKN0QMmdEUCrFtae1zMjAr3NicsQm2jS0kEMuyF51jeU8ANgjBe82jQWacz8JqV12VmXYi'
    '8ED6lsH//1gUFWSUYWIOavWAfTD4DQsFAD4rJnVKOger4s9MPZvMjkmTMpyDRfHPQj0ffiKCoj5Z5IlMBCkqVYR1somtPKokMcpH'
    'axAAAABwbCgEG+saKuWUcpIS6wz2w6AjDdw6+9TSlowpP1AgcCBE2MIybLhlBw6FAVJgAdoryzQWuWsNZg0gwAYgBLwo7SGwi0D6'
    'o/dZyt0aSaAuYDEMlgS1jwZCX1bmknQvxmQLxgvhph/K1LoByxDFs9oV9l6wtFNjAXIitQJQnEGRRrHXMA0R5OAOZQgxWABNqtqk'
    'WRWRbRkvgUBDJsJeAOcNZMmtDyEbAUYmYprBY7u91O/fuGhzNEkAGEKPdtrJEAYWAo2bVg9EAUFQI3OGtewbAKBtAAAePDbGJbVD'
    'ufADtZLgsTExqR/GSv0H9WS8ECvNqk6zqhiOFJUbnDQMAAAAYuBNyY2GzbRYxGZIak9GFixHj1LDSmar6ebwlsjqhCKISiEYBTGC'
    'jWVGjTCh07YzCmTZRpJEFQ6ZVWA8oEZCAUNioQCzTAQDUDZBJsoMiQg2hzgkBQ4CpTGThwfA7MYR9ooVJhAlFuqScC2YbGitFDRY'
    '67ouVSVJilUoZuiWRhB2ZwBU8SCJCSAyEEqy6KeCxMRtIzCgEJ7wVhfgjATC6tqWCfK/2h8BgAH5eU8XAC8YWdJitOvvsmWBBBZ+'
    'AgAIACB2ECILcBCNEdpy5NbQDi0DwwKA6mrGFyujVIV6Al47RrIk6wdE/6xSz8XaMZA+eT8g+2+VWvGlINVIVDEHi8zEySOxonNO'
    'JHfFgAEAAIxxrQrWYKyxiCBqY7faaadVGSUWYbCHGDKRiCJgZCs6CgjKgYJQgeVADlgoirFsAW4IDAQBSgZBYSkIACyo9Ie0TNYm'
    'EoSLNUaAGgAiwSEhieMGVdFQoUUEucRCogc5lBmERVWZbQQTpzVEZQINGGwBDjsbq4UEsTpJ0wkUBQBpK/IFXhcIJWzL4TtkTUEg'
    'rgcIBZYUSDHQEYCFbwEIBGBjxK3IsuGmBbHPjW6MsQGAVrRubwAAYF8CAAAA9rGQsG2HKAAAAOuf0HdWFScADf5bpq7F9MWq+Jqp'
    'p8fgMjU9rMUq+LOmHg9vREuC7TOKu1I/Rip5hCfF1yBgAACgZsFsmLJNGrLOmCmVerRqqJi53Wa3WmuNHIhozApHzj4aBC4rgAzk'
    'EBtJhIuxS0gyMvaMyg6rgXSvEMkGbIglJCwFSG6MTbcRjUNADgwhpK0gIIEcOnkAJKAxcFOGqagCIiLWiiJ9LpOrlIuFini6JagO'
    'g6iazAXBMAYZhQaSFpnVQ9CEiAQnFkUoDwFEGtwIGxKGAEJsMNGnyaO6Bj4S0JmTmSNGs53ISb+Gkp9JnRp7Zp1v0wOIAWT5zVJr'
    'O6AhCvKzbIQCwMI7s0fuWAYMAAKeO8axJq9JeMi+npTr4TBXjGPK0A9plX09KddG3oQiawTVLCVyki1VM+VRiS4s39bS4l0ABgAA'
    'a6z0hFjBABGsQQwHuzilptZwRjLIxsIsQaotVQNFA2haO2xwi2UbDDg2uEJmXsi1hhIYI4zDBkkIm9AgAwRxWmM0/onPCuaCxyEC'
    'BBV0IhOgSAwQNmQ6gaBvw1AZ9NM46qhyG6AFEkMCrCNna1nnJqDjZG0hmtBpQACuxqGzbcWmAaor7NW607ZjhY0ipwLin6uafO9H'
    '1Nd7Nvo3LPM2IAgQKDbKjCkiiNxZVcahowY3BNwibOCNuAUAIMiDjvRXAqiZiMIaVTVNASEAEPjJqiqCgaCGaJ4wqMhy9epE9VEE'
    'gDreOxY6Ja8F1dsitR9HesfSpGxqguqA/Ti8ESS0Bv1MzTSrUg4SIiENAgAAgKY2pHEOB2dHe0xMVY1Amvo41UCs0VJjRYJSEIEo'
    '4x4LGaF4bgSCqWMoAgU9u5RzAEAOjSQMcZE2AGIFnaSM+JvcKqlR3HIgBH5hSKDFCC3D9Bj0pji8txJjPEXrNiaZ2+6SK8hsQgdM'
    'YUlrlWNJFUiBQ5zEgtaKFDpEVCwcBV1WrBQggAS8KAWop6YA8iSVxzCUlYQoU2LZJi5L8pedjAvIafv4x/zt+7zuqgoaRn71+3eQ'
    'Hs1bnQ5ULQHENx43bihIWOQvj9qJjZ6xbW0CBD47RizFzAuyY5/a0V2ykCmiHVw6T6viehh5JzJOi5RxEsBETz9yc8xiU0nmiOFV'
    'gwAAANDUyHZ/v1v1uiR7L+K1yTTTBRMbEnMC22q2eCRoYgWsoCALMYAOYIgq3nb0vcfTu4uNkAN6hBBCBJ3lNAghQBEctYkgdiYQ'
    'LYRBCAQZQAq6BpXdURauyrZZBTQYsKCpuKvt4zBcO+HZnBUwq7MKEw5kyfLMpIQsRshNryO1/5SKfXmiK12QlN+pHhYMrYwhC5WO'
    'Rr4kQBlo0F01TM4KskML9FKZoqwVUkv7NcRjKEs7QSAQYMD0gV7YFiAkhX4GWQiZdZUQi0HIYAAg8MplAIBX/0QqYX4lsSKMAJCE'
    'AIFssUqWAJDA7w0AvkumrmSYEwQ/CNfT4+0Ym5KsT+qKL0L2YHgjIjMgg1lRSjOPNOTxJBTVIAAAAIDF2TFh2FuJOV+YTUUpfV8a'
    'ammDs80SEx/GQ+iD/UjYwUhxUKm2MKN7HUh4Va4tMMIEAnAVsgO1gAAZGkBngshqCLEHApTlIqUQgsCycYCwZzyZQgLIVmP6ACLp'
    'rju5dU1e9q6L1AoCVGRbColm1UhkQ8crlqUkir1GDQGDscKMBlmoqImJykYNmYPwcDMv4XEIeHLipqJ2GNgCI6cfN49qE2PzJRNe'
    '+Eq6ep04M2BMTGKuVmKXCg4FzXs7GqsqhMGB4TaJfwP/umNAQj0SfIN5IWQBCJ5LhqYltSW9VF9baT0+1o6RrkntEF46T2u5Ho++'
    'KWRtpSSjBGyPEzMQVao5R5W2PMJHcRUAAAAsDnGHmGoIyUsZpGrWXVvjUN8pDWrNbiwHaMgNIsEkhoPAkqy4UVCCdkqyCDEJvjd3'
    'KAzIhpEtyRDQEtRga1aD3a0JJzAbn1AUTKLFUAB4ZRgAkswEeVPKXQon/QodkhKiYnQJmZIZEWHwVs0QlRsUwOZcaghAoRQ1tALE'
    'DAGwwjKV6kAQJAvNSoohNQxphBsAQYBLNiYEG/kndz0OmttmU9lNx4EDDDJdG016fcqrus1cPTcBqCSd047WnSMSI4ylnUyw9avT'
    'vQAywhjZ7vCeDl48lrHEzoMHfpSpGYvHOpbYdnDhDfU8XMJOmpU6lSslNoTZUzOGqwAAAICKpmq00mwkGRim6KhQu2ZrpJGztGUa'
    'DWEQCR0QM0ThDNGgjBSqsZ0ZQiiPwCssppNEYOQoA8CWESYAxZTZ6UwADgMcK8SA9ScwDAFKA8YNYBCeAJiihQWFNZBx3Lh/dLWJ'
    'jYAQ0gMQopUaph2t4IQYQtEIYUv2RIinx8sK9jI4lDAACYnUA0YgYr0PVIkBBaFACfzS5G4xALpzY05jZKDvhkIYAUL4CffwtANh'
    'w5MNACK8YFfY3QFhF80KADLAbdiA4VkAACD9tREQWN7rRQCAEMipzCrdgO6RAT4cNq7E1kGPJ9TzyHBY+hJZF6tiW1OPRy6WYeaK'
    'SWOwqUIwiMb5CwAAAGJaNEptaJNptxuomGKqZxI77LS0rKVEiGI0SRtLq+00dA0iYhzI7ih0VY8aHA0AgC1Qry7BCAihgFiUIYqA'
    'OB4KQEEwgAoH4DGwXDMBYIzBgQiDOQ4Icc+wgGq9m57M8ilwGKKxt2jOi4zP6u4MXhPA8RKCUm46jhwlYiYHocYGF2D1ShWQELnI'
    'Lsdgih6vC+Ra1KxDCBDZAFuhO+TzKAlE832cb/2X3pDS/CuOzrREPoWDSgh8vkuSEQChMDiU0YIAACTAsSIgqCCi+yw2XkRo27It'
    'AB4sNqVkiIlLdSzYj5LgsSkpmR88cIP9ILnZjAEm11Y1Uo1i6ITA64jmBgEAAMCwqmvBIgmu4ww+ZolCVOJeTXe6Yew2BltnVG60'
    'BetepWI1DKWDjQwmlHFIYBOOoAQCE8gYjy1b0ysNAGu7ZzrAIIwHxUOyIQlM3IiARAADLggGyYCzEsBVXpqtKpHcSbgyFS2VPb02'
    'stKFusMIsKuHTQDIdEVDCS1a6dYKkuQmNCYkR2msTN3OlQNIIah7Gb++Z4kdkfzskKgH+qXgaXPNz4tz8jDUMyG9BhyCRcydEBaT'
    '844RcLh1TkbLG4gIhEBaJIMNQgAAy9bbgI13eK+8a7AsSbYCAR4sFqZE1iVe2PaplQ6LhemRMbEqtiepp5GbTYBNZo1KVQybjEFn'
    'g5ObvwAAACCGmkY6Y3UQNbA6GGlBDdFG8qyDKTQxkTBSQTSicSgCh72iBcAKe1vgVQQeBNY0gGy02AgM3Q0FFAIExkwZvMoAkjDE'
    'IXKoEAAwRaDQQyAGRLIKseiMnBkage0gcRNZsDj0qEwpqQFH4AjZgRg1VKZCTRwq9eM+1Wzvg2aS3RwhzCkUyROSGCJRSlgHCsoG'
    'ZZhBzUjkzCirhukQYwAbGxOS2ahna6kKK0gYLEDGhLIlUKBnf3jXj8KnHiNsZAAA4AUG4y7CVhh86yI5dB9pwULRNWneAQA2BATx'
    'JQkAsF9bAH5LpixF+iR+6vw4NdJ6LtaOmXTJ/OBl9bamno68BaE2ZVEZJXBi9vU5j8ojVdmGyDwbBAAAgNSCDsz2s7Pu7RPkKCFi'
    '5KvbeuNXVnKeoI/RiQZtD4nptoGpWRNRMgRLC2IQgR0IxrTNjEfKRROHmFlzXJgpEGkUoIiQBwdiwFuK6fZsK5gBaGDVOloYDCA8'
    'WCwCkRSuNEMLVi8WKZwkBIYoBgWFG0GcdhXjHCOGoMSqrJTkmEQJiVB4fQSibANlwGOApCSTUmRAACkWUAzIBhtjehukuvzuAMAY'
    'DOpKQYaQyma6SkqzISQSAmRbX/ycnBl2n5UBIsLFskHPtgVYxn62AAAAcPSFAcl6ocBP3nsPAUDcCAEePNbORbaDh+qt8VI70jsW'
    '0oc4eOAphHo8cjOZA8wwR82UR0ol4e5k7okBAABAHUp24x22KA0xTIPU0JS4Y8KhpVjx6iC6x+rE3A/C1j0QDVkODFEgElYUNyIx'
    'ahM3UGTUMhWFRglG0ysAjenFkoQxZXRrnBBmSgRRkAGXWTaOi1AILEOmon1eeXUJaNorMAQjtgU9maNuj+nL2qHJZJisAVgBBGWD'
    'FGQDYEkPbUqGWRI6WZeVNRQnS+BzATQIJUAEmSBkOTSm1tuLM1gPmRzkmGTgY2LslllfZBvBCohNAj89CUj9gkTSigEswEAXYwsh'
    '4Ms5nBAYhFdkZAEAAJioBEaysEV3aR4f/iuWxke2S3rghtrIr1joGFGX9MCB2ujNpAmgJ2axzVFspVIqd7gp/gIAAACGiKEOkuyT'
    'm5oaTWriopE3DHtqq1kcFYJFhGAXRAmQwhhjEwXPLBfpUJEDWoxXBAAmRApoU0Xm0xOwWGVCAMjorjeBMuntXuBN18VzX/Ciz5zl'
    'YQjKMUUyMgQARohp5SIEKDSUvCaWMuPZuRoIOrIBL9S6AMrMRTANiRo7NQSCErmQmsWU6Z4nowQgC6EVBJPdAIQ2FsBQGyVL3mvm'
    '8aUT212lsiRiBCALaEDElrCwLQVSN97FgAFMcCsGAIBn3DkfFAwA2AZ7QaEDC2DJItgIZPmFIWSxbDkQBv465nAN7YDoWFM7Eksm'
    'cAp1QXZbqB15CxFnIOYOMyMCdkI/2MpVxdAlGaPDTTUIAAAAKnSNdD372OT2XAS1YsRqjtoZqUoiVsTEJqYJgqgobmVUiRaaukLj'
    'ihIGYaBgGUmRUhCGEAJ4IW7uvegoBCKFKVBGKmFXKNekABCAvdICghCpG6mL6jsGAWBSgFABYGUYQLQEk2sZi8Y2xloEwOTNDHE1'
    'nREIPxAxOQg6ymyWyAaJGaV8vHNdI4bOdOpTZC/xi/nw9Db5eyG9Nc6tsVneNYON3LWFMbZQKEkExA4AgSwUWHEAY7BlMKskKZYB'
    'BOD5iN31H10AADZSFAAA8MRGVm9ZNkg3kYDLjdCmnQCeTC4pxrSJT4sfa+rpcHjsvUuKg4fF20xt5GbECphkFnc188xsMswORUaD'
    'AAAAgLgx6wKGJphp8rA5EoqR20yYDw1OEp+v2Vu5gr3VxOxXAEETxY3TBKGwMRibwFFIGIQyjRB4xQITzJTpx6izRAiWFQsg1GqE'
    'q1mREeQYKFgrIQJIJqWyuImwGJG4ZtZMMXT7ENi21kQ2nAyDCkDudlLJlt66myAru8c2TLFgbJCCED0NFt2jmuTzG6c0Iz80xSya'
    'BFvTK0KCQZbJzNUQ9VodIB8kcvNEwC0KJUuSZEkAFh3MjeAJwNIHQJvoiCSFLRkgAGQZ0Wk+IIbTGwwgAeJhvFeWQZcxksxOAm3C'
    'wgDeO5asJGJilf1IRz2P/JKFqHGfeOCtTD2N3IwFTCv0xYxmrkpFDDyKmhgAAAAwGtFaoms2zsTdhnrd0JKd1RuaG+YdxaIO4iaS'
    'jgTdvnaBc6aRIoKEvYraZl0NIFMGpyUFOFixMzRunvBLGaFKUog0CONIMqCFwxiABrCRZMGOxQRCML1PEnhLmUDOUu7UAMquvO2w'
    'QGFKlZAgwNieSrxgG1mmkrWBIRzEOhCns6YJZYkGaEOBfbgiuTapKcMQT5FJjQkxwgbjmDCmIUZduM6nrOR0zR7k0urcQtvA5BfJ'
    'ZSODAICobUFfaq0IGUy/e7o4lMCwM8bedDWAQYD9ETEH3jsWsiS1CYov1NNhL5maHtqC5g319HgzYQcmsQ+22cyjqtoQxHk2CBgA'
    'AOKl0Uexvi3Has0ypCJiZFMEn5SdpbUbhqgg5rllQklSFc/IZNiDUutlmqYYzCyZTgBgkgYHoY0JLUiuQPhLC4MB1jK0hCI7CGjk'
    'JynT14u0F+l2TygDHLgyDZ6yDGCK7rC91tpEhL7QKOOLmZ5MdiWhrGxGM0AvxiDkGIZ7bQigyIZl8FQzjLQCaZKKbFkW5AESWMio'
    'AJrrIRssBIBEBwKMwMCrhFEuV5rsPW+kwbxhP3477eyETyW+RTeTfoPWBwxgI0sPo0BdEEDXQpYUhoQYgCf/2NaPngBAsvhIAJAB'
    'fktGuifrC6qnferpMZcMZE/Wl0R2rGI/hm8ZFDNlKpHQS+bkHilXMWUwyB1hwAAAYMtiryWm5S8+71RrQZo67haeqSekDmIUid3G'
    'ya7djqQgCExkpxBHS5J7dREICcOSiABYDlAsqhOCbWwhJBFZACEdYyeEAgDaAoyxydBhYgwpiVSGBJYwAQui5bLoyo928FyDxzZV'
    'Mc6JGIycpQaQpju+IjrAAjfkFAQukk5VYKGUD9kZ7DwIRh9hYQIhE5bAi2R5kYWwXpts1bIzygnxuMPezuATHl/q1ScG0dmZdTSl'
    'hWuZdR2cLUpss8oQ2qHBCIGJEFKQLhZmjYkAKP47Fr4kq4lV9M9MPT/2jqUryXRixRfq8fBGzAZstNNaaU25ikmBRJonBgwAAGIa'
    'lnrMbVBr3W1S3EDo0qgb9FA5N2Yx1V69s0qlmV27CBW3gngVllWgsDoBWSOQLMARGAAHGEUGCXTykpykaJysIpIZAVPAAisCbCEr'
    'lDRaIBE2I8sCsAzggMwJ1WFWsrcNGIGstuVaYLIULkRhk+pR1Tha41ieBUjyrcIajCAVjYx9o6ek0tWnsXzn7daIFhK0wonrcHOB'
    'zIhnghLKjtUyFSZ96rxxLGxbYCkc932is3nZvXIl0zecAADECCOEZRzKgWTQ05MBALiR4aMgALBR/2xi+ntsygEN/gpGMDayXayS'
    'N9RMWr0crmWqA5ob6pHJe4TMlJ3pMjNZE2EbTDE1BlNSs8WdiQEAAODdDJJFxqC3Y6Lx2RzvHHJbnTRaNzLQd9dxt6QyMkYO+TmK'
    'XGAm2qiJ31cN2A1tvGnKLEBSYVsCrYSJmx6JRPLZIZFKACUCh7KpFdkAQBK2RhQLs4SrtPJwKQiLnlwgYAhZQempIrCCiFLhbfXx'
    'XilC0siEFQiTbaQKd4yyE+bgRWwTpopl7anIDxc8+vpdaxDA4GmAAlZKxiG2Qgl58N0mpwST2XYBWxKE2ukaw3cZCynEehaiu/uw'
    'txCyfu4fWbIAnu9SMSzDj7ADwC7etcCC7fZR0UgdhKROqH2rQeAnhLkFfbjsHwaebG4tZfSifMj+QT0+JpdLqxm0cOEL9uDJjbRg'
    'R9h6umLGrJzYQHEbBapBAAAAEFfMRkMdHBu10d6INdB2RIfDmqYOjpWfcikVIbNF2UJM0S0qZMuaxtBOdJUJBUKACkiOIazAaOBo'
    'yNr4ciH4n7dxITBBIAINoJkAEUXbZjBpMLMADbgBoNhAvTd35aVjR79CwQwGLaDyyG6ngEkaRAeWG81k1bjUxNaUcBwUAsLMDIst'
    'QNHFCwjrhdFSmW6bDMEgMMzmnwZUDnovFgCOWxaBMg5/GC0IVwUgINA6jet0EYMQrwAAEG7IAubdmW+TvADHXhtLFpeAEBBYNnSM'
    'Db5Lxr4mq0l5qZ7Wcj2N5JKhr8nbJD1UxyKu58ePOVGppcyyHWRCyJosI9mqmmlWFRtIy7NDRQAAAPC3F50x9z2Ym0gkIVjMMkua'
    'mETFTTXs7UgwUAsiNgG2x0aE6aqgwDIEFibAaSGwJQeosGCwwRUaIRB0CF4WG1iKCinayCTmCCNbAmZVECAYDBVADsIVD1rZKOq8'
    'bmGWGztQGQdZdGwIQY7pYh0iRSwLSpCACkhDxwWFLNLDNJOhaTAiBphEKlFVsTQbFANgQYBN2JNBAKHyb76W5Hv5FryB4laAJdcX'
    'Ed5HF1iVk59TnhCOEwA2qyvsndxvbdf1C1xXFijcBUK9EAAAWhWCAr47liYlj0m4cIP9ONwda+OT18FFvcF+ijyYfkhAKLMmkZM7'
    'c6ec2MRKeEGUWgAAAIBNTdRqOthFHR1MIyNWbKhgbtuMIEHIihkpdm242Q6iK2RpJy0P4N7n7RpAKYSAsWNDyCABJNg2YWJJjgjh'
    'l4l+HAOoIGpQy1Ik2lHSxojc3ywP0mUgG+IWCIcd2eFaW7RTY8eGQk4UdAvhW8lNyMD7FY56VaRmgDGsMrmsWOCmjQRM5KKkl1Zu'
    'GtY6jUMhI9ynD1mt1oz90KCagj002iy4yIgWnGE63yPBT3cG6JuaJWSEhbxY4C6ywLEMhMKCiAoKYqwVsMkAvjumqWSoSbzwhno6'
    '/B3LGJPFwYUn1OPwwWRPShDHOHUk2aq4U+VqViA8QtC+QQAAADAarZmDhWmaipoWRKymgs/fpuHaXV00Kmsus72uzhCRVKwagAkx'
    'oIoVOMbYAgKEgJJtABEUIsQUJLYlJBsyNBBi7d8EMVGCAYDQhZEQYADW005AjsAGYRG6WGxQFUncClhYFXigomrQarEmMw1xLbBS'
    'A5CLM1dhUkw0a6eGlNNih7w8kJDScdOUGSIiBkC4rMGWbUxgaUIEcNXCIMaEALEwUxnEdSp7xq3/7f6cQohAE6C6rg4OIPBigw0A'
    '+MYSxkhSaG3kS07Mkflq5pGRxUDSbSIQtg0ePPYpJotJvERvpPVwZHicYkzSiYfqjVwPhxeDtQ0mnqpyKlEiQWeDAAAAgM1MGcUx'
    'xM3GqGnGcYIOURl2WtGsLEdnGoe8JBF7y5EHmJkFsDJsJATWBhHFICIQQngj1AQgkIwtyxeyLgFCyigCqhaQQFoIFWq0AAACADNr'
    'EsRa1Oqg9fw4ZAlxzsmBgJEsqRVlz6wzVhwN7SAnSeqUcjy2x17xFOQ1hDVJiohaHOChujPNWiUCpUQ2vcDYQJKlQrn87Q7dyVCh'
    'CmcTh5RtAwZc/nM43EsVdWywAbHYRIT/uernZFVZVHL7R8cjw/Rxy6oagVUCLMWxMJKwCcBI+1joEX2CwFL81lusHa1kGwO+WkY0'
    'hWjqb6o/M/aj2FoGsAZv4m94K6KeH38AAMBsRjgtMvJMLImb06xciSmSVarFAAAAkFAA8MZOJJkUkpsuc3mLVKM0ctuh70symeSS'
    '0SS035j2wi7JqcVAxvTQ71jdYtt6DdsEQ7eNDQi8gHJBN8/TcZMx9CARhybdqsUQbxGqSrsiFCRcsQuroMhKcLEgWRJQYmqMFfYO'
    'eDwtmsVmpppgiSBQMGpk0mnZmBTRRJCiAZOUJzLhnKGCvNgQPr3sIpMKE0vpDGVc2VFFgEkG28KAY7FOD0QCBmPFBhvAYAkAxxV0'
    'mZ//21Cp6HZVI0pumY8vA+mMLD2BQVgIbU/PCCMLK3l/xjsAfjuGosS2iUv2Y009K96OoUxJ7eJSfa2pJyVvyBpRFsoMYJc1huFm'
    '82ATRXiBRNTEAAAAYFGiDxpsFjWpMkqwJpniNZGkuJnJMHMZdg+UpRqCYdaKZEkEgDSSIcBITTiMK6Mb3CRvIvnOY5ZXcUQbXuSA'
    'MTawyAky7F3cwSq5PC7A0EATAHIrhSC01WYL7jSNNcQFgQDiyNAomDEElSEOPuRCUxjAiEULNG0cCoystz5LV6XLimGwUMeYEBNQ'
    'hWNDDvwiYmHiqw3SeJz2k3ZMGS5rMi0WCwOI0C5Q7t0Xse29e+0gQMgBAAAA0p69FmAskEUAAP4r1jKFNvFQvc3Uk8nv2AgX0S7p'
    'ofMDNZOLAZPHVqoaVcSR+bYWAwAAAIYVUy3FwUxtVc1ixRikdEz73ZYndmNhOFY87O4hm2gkvmVsEx0RiqCWQgW+sjx5LQSMjscL'
    'fCYoMqxyMzBQgshCzliyQhkCjzBWCLSbjkVoGlwVLUvclIxoEUCgEe5cQjGOKZMuL15EMPM2udyie6CAmAHjPhy0CxBda40tBk0P'
    '0thCJhdCys1ILJg24E0n1LhLAxLRCm1ABoFdaSgL0Ck6rY16aW8DBJaRZcdBIcAlJFkOjIwglgXIMiDpqhtCo4TrvfsGBAAAiuhK'
    'eiLXrBEMTePClq0QyQ5sAABAfFimJnAAPksmZYs9k/yw+LGmng9nyZxokWeSH3o/ttTz4QfUE6SsSBBCWdSQTO5q1hxjlDzC7eTj'
    'LwAAAIhYo9Zaq8ZgEFGVLm6Mu8Xs2pATI7pn7e5BNE4TygrouA0AI+E7+EiNG7BAUPRqHARdWAbAklbHIATYSBhFAtlgxAZARZoV'
    'M0hgEAAuYEUYiYEJlhUP0n2Bay+NdhUyRMMtWC0xZgqXAAECCCOzkMwU7tUNNNo7QQ7JuFNWLEcMXoXcJtssaKxcCgBWSHJZHBqW'
    'wSxZJQGSwR9LaZc2lSPkJxgSssat0l7P+CH6lghNBCvCtgFb34E+BwDIFmHQsRvLoQFJQTTAAECGgQ087xzEg6YJJACwV7ECHjxm'
    'rSc/E2Rva+pxZHgsx5bNOiB7W1NPSi8mGGNwopRHpQohROa+QQAAADBEhdRu2m2WBFuSIFlZY2bYOmOzvhXNrZjEktqO4p1oJHcl'
    'ScaE4eIMIbDVjXTbRki2J0wJOSQJsAKviERSNyeOHFCmoAixXAYrzCHD3oeePUtbBpwSCA8jXRmhIiIlrbYnihSfmNM2mraIoomm'
    'wVigMg3DYoyypqlFGKzCsQkEQGIIyYoFlqEh4pVfriSNzNDYISEQA0YIBDFOnpj1YzeBHpiesMRf0kpeygGLZUOIDW61LMExdVKD'
    '39gyhhikGPW3qCMkCQAAAACgIwKQU1OUDNNu+1iBMAplCwDeS4ZmStaXsmi+Tod6HvklM9cyVFN6xZ8Ze1ByM2HBbDArMzVrFBWI'
    'UnxUgwAAAGAYRcz6XM2MnMfxyi6uFiGu9gQnnLCKMwahFYmYACJ7zeZIiBxiB60DCQKEBZpaLCyDaZrAuCIsWIxAhEgLFoaCiSmF'
    'eyCVXAmBlWEJYK8ChKgS2DJLD1gghkyvIMSdoQJKrFZoFMtSagGBCZGViMGAKrJsKdkJhxRTo1qBBsoihjVJY4wBnIzIEAtQw+3Z'
    'SRixAEJbEx+DyBikJBdk6veg/tTK17U/Xu/5zLSaWCsAWMYSOxsvvzz2LQYhrLBFAoIAhB0oYgWOEGABAABeO0asxLSJC39Qj09m'
    'x4jGmDiEB/5BPT2+JaImUJYS9JItkYqqWWxMIJQSvgYBAwCAN4j16kRjRp9HKQZogg5FDoMOMTVjeQqdGbHJkEwZKjUugi7UymAT'
    'Ld0BFQgRLtj2GQoJZEpZk6e3cvECaOwKgEgYA4CwgnFsBDIeJDus7cxYAnAYBOEagLIRLBhCnM4IIAotxNxUK7xrbBAIpVkmrKZw'
    'QNFEEjTEPBlQhQCQBjBVUJhmLTRh7z0j7keR0EhYr0LATddlxmfKSxtAAqDLNt4W2lxfrDkDFdp81xBsX4j/DwBcSAChd46GxAqt'
    'JzCAAYBTT2dnUwAAwK4DAAAAAACtNpMkBgAAAALjBpRX/xz/F/8W/wT/Fv8N/wT/JP8S/xH/Ivv+/wT9/xn/Afb/Av8I/wz/D/8P'
    '/xL/DP8J/wr/BPn/Cf8N/f8B/w7/Bf8P/wT/Af8b/wr/Cv8A/wr9/wX/C/8I/huWOsXEJD0UfybqqSQ47LQJfgkvqX4V7FrxgYht'
    'A8hKhgxbZlNzpszSCYOaLTW7AAAAgHoDYpp1KluVzjWFKEhUjUZzHCXloIxgZGEZ2cZESAnCFWkVhdAraAllQwBZBgooOg4wEKvF'
    'SEhLegIIQQxO0sICFIVmvMjTia8SiBrsAOPAyJ2olXU2KwV0w013qBXpOFeqr4UdUfVCGMPahkKpK9izisuyolUMkCM8sMmbuoQa'
    'N/sb6TuVxLgZxxsSq62StoyI9DTpXQjY7I3VyRK2BQj7CRBBjCXAjJiXFQJsC2ilD8QHQiDbujGyOg0SVis1HTAAAPhWC8ASIB7H'
    'toWMAQAAAD89G2D3/OFebPt3JhVTVVVlzUMKAJ4Lxi4mrYdLcCNUK+0FY52SnQeSY6am5A15ojymOAI5GzGbVWmOlDJXbWdLoV0A'
    'AACAsUGz7ZcaTlck+3441EQ/FLjlUA51855R3z/dtrff08UOl8CI1ZQUh7aNx9u2aQAL3CTyPKIkgONl0UADoAhZKoyigXTSsgIM'
    '6gTTOQbFNSHEktNQAOx8oXY8+h5QJEzW/Zh+tnVDE+AmtGZTqY8TaEeacBVt4oaMnwDNErlzES7JYqBYxnCU/joQpDKhWRIQ3uAF'
    'jZ2uTK+NAToGGRkhmjFp8drF7OALSDvANsL2z0/JL21h+0ISHduB7UBtpCsJAiHkEAAAomFXACZA+mPZDiRJDGcOjF4FSJYU5qmZ'
    'DzaqeSgCfkvGomdszUB9Qz0+5o6pK9nWpMATakc+CdUyyCIzEmTImGoHtio0VbGpQifPlqIaBAAAACMG/RJSNAl1PZpXF82OtVZN'
    'VMDCgpZsBluzamiI2yBY9FE7FVOstoMKVxBlO41lC4uQwuAQBMIDg/HMCvagmJwkJgIxNOm4ZgppSKUDKACSOWEnStDjZTtIr1Ix'
    'QgHV2IvsAGykKkMBNHYUEtGjV/3maGSKrGTiyiL2gjsboD3IRtBlRs8xogqASQQjZIMDgJ0k54mQzmBk+Q7Egddd3dNTsWQshC3L'
    'gBXLtiThWxFGWHHty2J/fx9juLkRNmADgAN3VAGIA2hjNRJqpaCBvY2xbidAWyjric34SfTiui/LBr5LxqZn6EuCL9STyS6ZupKh'
    'TRp8oR6PvCShtpCKMti42aoalZqSKEhRXQAAAABGQE0lWf1bX2OoMqyMZ+yezj47urEnJ5I1hNTIpI26rjZGmjaMhBGrsQjeAhFK'
    'FcSSCytIp66USQxpgEKkQhlAplCvyGCZahpgImciHGQIsQUAAAyrxiyNIBawgNEqvCoOjAAjzK5ZNlYOs3phBrPWQsYLk1oNGiOG'
    'iSMAsl+LRoxFL2jGamgE3WIsAMBEAUoBvVTSy0Rmph24NC95u1+j/HJxhA0CCXCK+mU7uHt++tuzdYwoAZofZHdlHEIXxbTAGdsd'
    'hyFyXM/NiYiKPJ8vXKzWcQDeO5a6JPnBhSfU40ivWGufzA9W1RNpreRCGubkVBVbVTze3CLabBAAAADEaojFqEeGA3VrQyOWHuE5'
    'u1jJbJmzPaKRaYIgBlHtZGMHOzsqFhqwsIgzoQlEVpoUgwRFnNUJBRLEFRIyAHIUeqyp0CFBrwASiQAoxxBTFg4tUgBAgTHEpheA'
    'RIowsCpoA0q0pnH56pYPQU8AFIE9RhKAgADCpKNxD8BU2G5HYC3QUEM3U+qV0tBkQxtYAcQ6kBgFZgWEghwjACvhg+FRr2Ag475t'
    'gURsA9jSPkbxwEYgEew5J0NJBCEViX2MIHBrW2BFAOBA2EBbAFV9jCUKNxTJV0XCILClj2IrAIeShOPa7fwRWHYo4RABnhuWxkTW'
    'o/6GNzTJDUttItoj/4431JTeTJrAaEkbd6Xi1GBjDNTs0GIaBAAAANQQCWI2quGkY4Na6yLQhK2+lxBPrmJIoaZVC7HDzDAxRVtA'
    '6UIORBCdII4TPMaTeDUmFLKMXEXIyBggNg4xluXFXYaAwCGei4v3YM8YV0RClGRRVALMMuYatzMIPMI0agsUtNHWDnpJkZqkujBq'
    'FVGBQhxupuJLaGxBmALSDW4bV+LxZVIiCYxdGACKXGjbssdzo3iRhP/gDogN9NLV7KZWkj5HMTYWQdgxxtriMpYctYIIVmAZiRB8'
    'YReEAKAgJAQA+AEMi9syFBNENc3ICAEAQDjyMsGGDpExIEdtAP4rZr7E9INV9rRKPY38ioVLMf3goXrbCtVT8WKSMEdmiq1iS3lB'
    'KneBAQAAMC0k1w1vlXhjU2oYCNr2YpFdW1Z3sxFrPISbgxhhGBOTIXZ0WswKkACCIGIJbGxwqnCF2IIYAiSDocGIPgggbIyj25bn'
    'I5cpGY/AIwoKJw5tsCljAABW26YGgM5bqE0opqAJgkpFoZBsQJbjCeWYGKMK1oi8IPKQkApiHHR7TWyhtlRTSWYzDaIWMDZFFE0m'
    'NBV1QobCBsC2TUVSP4Db8fzbtnoTk02MyRW3KPIskFyldvcQfGeAakAIYWHZH8gCAAAgiltYDiW5NbHEQAVBR95Y9zUrSgCeS6ap'
    'ZLMWC+tXGur5yS4Zp5Z8NuGSvI0E9uDJM8TMMkWaLQAA6DNnn1tNlg2kE6RGgxgAAABtPuzRyquQfnsAWRNQ4cpk7VR3tWk71iuu'
    'BOljPVUTDx3G+4AEQ7Pak4EgZiJGIoQeWlAFlAxKUdXvRBfhUzsFpKIICMxO4RRFUAE2ViwdZDABFcC1k5yl2IDIxj2LqHLhAsPE'
    'DWugAQQKSjKszW5F+hACctsWbVskmTIDTGwYKd/UTV6FLq3eKldzZq2E/Y0699ellTKNU4aI3ScJlRWTMXfScVQqPg5K48I8Iwkh'
    'gJCEIRYTJAQ3O38XZYBuKARgT/Zzxo8zw2RciRRMFmIMUfwASMZGJvzeAAAAwL8tYSN8Y+EAGbuXn5BsmgG+O2YsRbaJRXSbxfX0'
    'JJdMRY2tJSx4Qj0fvqUwlVJmRCR2pVnNZnPOPFJEiITK/AUAAIAyYqndZjlLNBkJEIVo2KG11hMr18FMGG0ixBI2EwTg6BZXmIFo'
    'AgWyIWVbpJFL2DY4xGsWopLFeLQjDkMmyUIOe7xzWNMQW1pASGuLFyspbdYRVsV7YAFFJnRnYO7xn8OvbrwNMzcX3yPHtUbFMAJG'
    'yEvbbhrA2DNF2pnTS9YsuhcGVs1ixijImS5o9ZIYEFgVQkwakLqFFFisPJxcpAeDY4QB2AZl+ZlhRI88E036d4th8kuvb2CMVlUm'
    'eD2YbHeuCkCt8I0MACBJgMHr6g/aAFu+cyu37yQFgCwUAQi+K6YsBb+El+xrVVxPI8FiKWO0Dl6iH6uiejS510wAZtKMaY4xYnKq'
    'wENbzDcbBAAAAHMmINto2nHOUiVrsi/QSmKizXSybjq4Y+m7JRSPOyYsrzZsWRPQOAIQhLLsEAvAA8wMGZJRwsAzda8MhyLDq9iS'
    '10otOnEHLBVoEMmAaWcwhrapeLtCnE4gBjQ9U6YBQ9FSrIyTqFSQWqecvhA98QCyxKCj0KiF7DWEDnrItbJobYthe4YlljxRwWQX'
    'BSbdzgEMjoApZEYK0gYMQKj5cEZF6gpv4QIItK7MMRtYyELG8q1QxgF6kkDGQ1qhQQJ3CID0beQnGQBkAQaQI+FmA7EjT7L2O/GW'
    'nY03m02BBX4bRrSEdSgvrX9CrSRXDGSNmIf0oflBqJ4BrzXo2WK4c3OOVAxKVb+gkRYAAABoNF3TWBpxjz3uYMMUSK0zcuve2B4h'
    'VoZR2xG75yw86G0mrU4zM6tdHdTKQDyUwSaEQOMEF3O3vg5BS5o0EENiJtUxJWEwMn2kB8C1CVg93bKqlxjkapMkB5IAz6XWUw5t'
    '4KB4pFis82mpc75859aJx9tqydUDbXmCytCCtK3IVcqYFVUGdvwZvd6FTCqOEKQVpywihBMyjUVTqduCSbie34MFAADFCIBnr7SO'
    'sRAminQP0QrCXmVMIMlCoBUWI8lPfvJtPzK9N26KgMCuCgDALQAARA3QRr8R0SxZFQFBQYCPPH3SLyzk2xx5dvj44FZ7AAB+O8a6'
    'xPaDCxvqqWR3LFyJbQcvHKinI287mRmZIUPCRoat2BzVGJWIovKRBjEAAIAfRvKyxBKVoNYseCOX4cWpzsd9gpBhkkWzZDK7xfQk'
    'Qve2A5u9SnoAoxhJyVokgLGEghgKXiKv9AIjHAkik52lkgKFNggiTRhQBgrhJAQRAgLC85ExxBghbBZjrQkY1h5H0/QbW7kdqUAB'
    'jugxAIBx11ib3FtAUQRYAmeh7JsEg1UAEANkpQFRxgGj6QxXlkSSruwujRG4hAAvhN4H76Kdiw3/0nM3V54BkGIJwCuo+AAmVIwt'
    'ksIdWMKt9gg46Ho2XACw5BeOh1GBAH5LJsyU1CfxktxOV+wnyS4ZmCmmLy7B0+mK/RS+M4XTipBOIWBybVU12GKr5EU8eXwYAAAA'
    'mkuZ+upvNZJPsKZeSoMcMlc1abLNJE2tZM0fTFjRFGjCJiA6oDAAOUigEBbgSAJaskIIAyIGYJG7zCwVgBKQwEs7sMoObQvBNGCA'
    'UZpQU5GQlKrkxFTjRMbxDDZaCUFxtK0EJDssEzqutgyUqtsiShVuCgyKkcnAY5WcRMiiLAuEHCHozkRABRgLAgBkF5gQxpHAAGD7'
    'DY45tEGoLe2QxG8DtASWZAygSddAZMAUlD0B2MKWGBwwq6vY66nfOYDFYQPuWmAB8P4OPjyWvhemTVyi4+SL6+lp75j5ltSWfKmO'
    'k5XW8+O9BgMkg69SM+fElqE6JCZwFQAAAOKJhkSLiSHBMPZldRNRqyFSxGJ1KlEMG+q1Zy8xwzBagRO35AXCCQMHsCz5MyNhILTl'
    'MAIYMIQwBlPLGKg24FAGmggCJDkqYAFx2UE0livuPNpgO1MURhrasiopLVbgEcc0MOCymPjMomkNQAFxcrG14HUHRKqiSToq0cOT'
    'oYQ8GQSFua4KVgCAqFKScZSAQDbGiZCQCQgwcfMncuQHA7W0S6xQQKxVBsxigSwC4QBj6GJZgUHE4hcApkJG3WNAKxiMIMn8gqMY'
    '9W3vrpUYbXYyBZ48drUmq0mCA3aTNI9LTcljgs5BWg9P9tnhniMPJtElXzts+fgLAAAAOjKXM60PpNl7ktWqgYiqqIXaHtOYBqvh'
    '+flsUhAN1I3QG5uAQL127A2Xg8ATDcINacMEhMxADAODggQA21I4wBjJkrreJWhbBgBAJpIAxkTwQI8cy3IlAKAEI8lggaJAJslW'
    'zZYd2CGxD0IN0pKkWHGg1QBQr6r+cHMptJuFiKUCIdNhychpeS9YfmiS5LoOJ9M562gqux091JtECYBBsgQ7CQFPwgAo+Z5kLNsA'
    'eBfKCwaMAFlglbDOArGzAADmfT7jf0eOMRBAiOSdCWQA8CKHFgC+OxY6hZqkh8XXLK0n4+5YahfTLi6LpyamVnqviVgw7RZbjaq5'
    'Z7Yk1DY6GQMAAICiWCPD4miKkyRjFVRUNclQJw3TEMkXadJzZTlIURNQInQDCznsCYiwgpARFjYAwCoBLKEhCsIGyQiskgPJLQgx'
    'KBFasXrsQAIPYmwwMphOWCEh7KgL6MGJQlCL6YTYK9q5qAG1rcBt35UVwL7BABAl1VDW0IG9KSI8HVBZJnXNlpUZRPFIi9Wgx7wd'
    'J23bABTDQqSppDXx6k5waInAICKMagZYMfGh6PP21aoRt9iWGsmNQExZJfbICroGUnyLHEi2BGCIAwCCjoIYAAAAAFBXeP92A3VC'
    '63sNYJCxvDhiAClA+Kk3VEoBfkvGuiX3RY+vNfX0mDumuiSLiUXwZ409GL6VZDlTiQT0g1loSnkUy5LAi3HyugAAAID2lfaOuSTU'
    'T4JqXYum1jQ3maZpVHtFzAAHMR2NLotQQQg7sDYCKoBUiJq2hRokCCwL5Jc5kXVjCANjAEVNJMG4HQpTAbormShsZMCDdbbHXPhS'
    'CAQDyCFiQeKpIQNCaUraaYyRQxALQHiZztJgkElrMSQjGQuwBY7IJcODycIRoqAAM6Za6QykXGRkBDKbGg/5CdY5nwZM276j+bY7'
    'jObyaiAMsBeBLeujq8R6EAwAKGgFyMaRILQ7IBzq1kf4KQB4uc7OWSUgICCaaW0WAd5LhmaKaZPUKYZV7MtILxm7KbYWvWZYFdiP'
    'IzcbAljMmFzFVqUiEiVRCwgAABCrYlpEbZgOjlZBqqpevMXRNpq9YLMFoRhBEDOwitC2vRMRLAWDEFgKGNMgnESY18gQSAxQQgZj'
    'o0jjtZYCKAMGmEpjwJBIqUAQiHZjG3viaUCBBKQlQ6LJbAQEigAgJ0qnklkzEaYbqFCWRCJRYxBaIqmJ8eB0aGxrIQCBQwHeRtAy'
    'LokZcMvFhBCw2iAhDJZbHFkmfgPdaqxyPe2phBowQe/W2R3p/EvMC81SiGovLST2VzIIxTYKsCVjP2Ox1cuwhUEQUwiHAD5MFqVl'
    'mBM0t8bGbsNgMos9WV8Sxa2RsS/Dmw0TYPrMgVbmFMuUvM6M5MYAAABQ7JVZt3YkmKaTdcVUjwfTwXBaEq2OFlNxMhrdVhMN7LBx'
    'Rw4ccSQagKICCUkdAdWQCAOWVhGkVnHehgEIFRp1UmusFiKNjSawAIBpjBAQphsRQblrIYBmaYEnh85694ahgIU2VWqpGt1L7N6+'
    'nEyRjOXAPTRbdFImpdGSaRaVbRWhVUQMuwVcCYZSE5VNIwiFZ0UBWAbMkq2LTAVFBSt0AFUSBIBlY/S08K0z7wEQoBcgkBEycBsC'
    'G0sYAFhl6i5DzIW+Eb9cVgZEdwnQGxgkCVAAPlzWuse2shH8s1DPI8VkZ1ohY02r6MdCPR+5NwEwrIMtth+pGEnQeIe/AAAAQKPT'
    'abCLJdEWs1v0WENwpVikbrfZmxPjWrC3lDTCTMAzEskaRxkaoE0gQne36Xds1gZYZmhwGBmIYgKCsEi+AogNQQ4g0IqxIoMDDGDU'
    'AA5AEBeBxCpMDCBgYBDGARp62O1LLA00bSLN0YPz2uRqb47qbNQzFUZwJhV67KU6oFYqEFRRhYge4+skrk4m0ysAA5iAtAFjWnKE'
    'LEhPVMp9Eolv9NEPC+Ucv7HvHZVKKYLHu8fqSyrPtm1CSZUMGUUBrUIAAEjefgEQUfJUAYNlWZjdG4DtiwEAAAA+LHa+JouJVfAD'
    '9tBkWOxcSeoHK90Psz00uREW6PXYCh3FGYPhtBQfoeaOEQAAADgaaaWOkhyXcZMhyVZUMExzlOTaqCGe0ugwuu1tDWqCISZhVBOU'
    'IQQcFoCkQJKCNhpbcohkpF3rwUApYECBaCgToB0Il4AGcIRaBhvCJBQN2LFkSgLISgRoaTMPvlHZ1LgB0fTNapSBe3Xb6QhosHOZ'
    'cTPerb5nQGUWhhUmPYpsPCaZJAogtw0IuYHHcgtrFnuRwcYGKRogsBBwawdPEcAysizttRTdr+rBWAqlODjAwvgAPU6AR1LCRrJB'
    'sI/3DbYAABCyxBaEMWWjgIiqpqoYO1nXqAAAACgCNABeTDalZaglEb2R2oPhMdmUlqGWBm+op8MDIFKlUgTWwY6qPNimloTiaxAA'
    'AACMDypmNOWbulGyjO78/DGyxahl9vZjzai83uK2V4+XJaGFShAQhksQaYToMBBtNATNhIFskEOGwa4MOpJJhccLGWeEScaY0Z6i'
    'jEEpIgAYwTCLFpPdONuLoAutSYKBGgADyVJecRBWZka2Zcwayb1kFPdaqmEWKBpYwcI5bN6yxx0ZhDPRkjbA0gWUD4bGulOYElSy'
    'gE3B6qnFJN6tHDrlXkrx8MiQ2s6b0zF79dkujBxZBGDMYoWhkDGWRb+aLxnhBGyo3tpJBJAd2H6SbpPEZAwzHwSAbat/6koAAICe'
    'egEeXBZ1zFALuK1SjyO/ZJF6xioQvW2pxyNviWqRQZGA7I05UqWaOTUjCRnU7AIwAAAkvGhyc0xV2dJFcYOxcvHlOLT7s+p7worR'
    'jXTd9SBVjBACg3qMjL13CAIMGkGIJAkFQgwZiAFHZQDneR7IPFDCIRGRAEE2JQBkCGQqpAaVwCxZO+MySQAQpBx6oanpFBN7jJhs'
    'QdKuih3Ya4tiN/QM3uiRyCYuXDAAmkm1ndY1jRN0Abg8FLJaitPVNbvUhkLARTPzXpACibCJJQADciXMPLMV/R163zluWfkkxPQ1'
    'f9kiPwMAYAMAohsZAAyWRRYBuyduy9wdItnfNpJRSG8AcEQOHYaECgAoPAeikAG+OxY+ZYiLh2BD7WjumPlYjnXwwBNqh4+1ciSQ'
    'mWfcQVhzVZpViTXM2VIxGAAAAOotVk1o1Eazv5BZ5pJbeW9M9k12f75jYW91RDoyS2IzIhgwLKlUAIIFIzMkCiWHgQEAQEshONLC'
    'yIAVBpETywbLLAzGSJbdtQ4VC4mMAMoCYgmGajIBJ5mW8BaEjJPVhFEUhijEokOzPFq1VFgFQ84qUBgtRUiNipXAWsIRRlhU5zQa'
    'EZgulF4wgZGnwSTjuYugkyII1QIagUCCwB8KUD0gfRwvQ+omFNu4a2yHli2w9hJLmyQkByCJzi2SBHtAjg0GJCt0RwEAAkLfKrV0'
    'KwB1AiA00j7CLMY2lsFAj+K3UQFePNa+xfRDWnE7rtTzSLFYpxbbJy7B7SjYg5GLZdiqiq0aTI4CL6AU1SAgAAAAK6YaRoJpEXVQ'
    'C7S9GIO9WttO7a2qJXm+J4va57wkzWIKEtrYIyJ4gqCfDhqVKATWgtwBoY2NydACMQgjGaEMGINROGDCFdmMAQnHLlwOBLmQmEPu'
    'g6YkulxjYSQ4pMRTOVHAEa9jklLo1loahRXI9gQ4nCwQmwCCDCgpjaCm4imqEagXMrtVtRRE9aESIHABCgkFBCYKTAESgR3cIq9I'
    'MjYCwGi2Pnraw14T+rofa4HYa7WlygM3GNt2YC0QkYQsQKNVVcMyMYxsRA/gMcCAAoWCoKM3sLHQPgQIBwCeK2YyxtbBiifUw+Gu'
    'WMgUWQcXbqjHkYtF2IodaYxm0aVEO7NBAAAA0CbJUo8Gqvhh3cmmYIplDtUsR6vNbEaMFJs0Z9qr1RFZjYzahCWqcQcKmVKwhqAa'
    'QxCKkSMAZCFBQylMBUjKGd6oSlCB0CIAJiq1DYZsO0AWCJkBkoAQCJPJBmllEtdlChSqWpev1Y2nKs5osg1Fuaiu67LFR8rpR6ns'
    'QXGQ7mAK6BpQsIDqriXLrk2FmkDWeMxAEg0WA2ElAYNuHG1990eyql7W4g6XvFBLvciCnd3sxqAS0mdIWb1Zoo7XHZofC0ILMF3z'
    'W1Nk2qHkWOywwfuWASkMdnsUM7ABLFAHIQB+S6aiJKsmrHiC/SC5LWNZk7UVkL0t1NPhW4m6GSlFCGj16SsntKqYkkdpmA0CAACA'
    'BlRysNFbO1pTZgak79DQGZbGWo6R9FH2hnu1CZZELFFTRIRUeNzpCKcmgowdgWSANDKL8AJqFOB0kVOY9DSAtr2LgBWFiwDTKB2P'
    '0rq+mmfVUWMJN8AoIgUtEycLIGV7IStrHiBj8IrjYFgRRB2LNVpEBLNWraEMgEEo5WQS3k5lXPAUHzna2Acym1cAcAMoKrKoQSAF'
    'FsjvSljiDPzU2OR0mmSspBdQXICMEKF6zuUxy8+gH95iAdD7P3WUeoubbcu3IOlWQWwEKNZFt9iW6K2AB0i3EhoDXjx2PiX5pF7k'
    'm1dPI8Nj50qZxFTqA0+wh0puFsC0mKmqilMzG3iEtJmrAAAAQFKFpHYjajCabLaaSoE+ie58c0mwqInDoBvGDDs0YSiSQA6jLMsI'
    'iKawFlsYB03zLFWQEcjgMSCK2BigcFiBvXRLUeU6DhRGESAgRqVSjnsB4aANGqUBA0QBgwFaMAmq6Xty8OTi2KETOHeKoJjEBqQ1'
    'DYACYktlAxICCCvICUkGBBZZBe4KeO4zAQCAgicD3fRMalnppEuPUWBjwIsuJbKCnjTABB2mwqyVS2SzkWJt4qI2ReBB5rsFAAD8'
    'fCMAgE397RNgHFgOjGJZEIQY6UaybK7WAD4sNqYUto6WLtnXkVV7aDIsdjoWtq6RVtnXjD1kss+YNJrVLKaU6KRhAAAAUNuWYNu2'
    'hVVLw6qlqIkgFmJhJdt22qH2dmsSLhEEUaMoslBEDqxQoZogTgAIwGgFED46uRgC23bZgeWGZbxpBDipINzrMAyhTQxAm2EdoB0E'
    '7s2aSNGZ+ebcXkwhI0gcWBCEsMR1Y3CoLCasvRhCyLWieZakWIVaCFMaXIFJwNi7mhOo05WNAUmmOhxCw6R6YQhpHAVYDgktU905'
    'gfP1asaZ6ja3Iv0v5DMngr0VC7kW1SA9XwNJUQGAAdq4EBZIxkGz+g5VQEUFQOs+AP4rZqUkrwmiL2o9PekV01Rj42AV3cj1fOSx'
    'uWkBQtTNiBT7sKpyVYVoKvfECAwAAHgHzLYTsYsTYo2JGFGMI2G5aZBKShbTTcqwFwsBUWUktsVSwDTzgE2j2wQ93vq1bECr0Iom'
    'wAopvvdcmMQQBinXBBBgIQIBTjcAogMoeYkbAgMABgmFGOwisrrDTQYoQ9pRygrDiDjbWMI4LGPw9CniEDsihYA2hBTQAXY5ABln'
    '4QNM1FFBFUwSAwmGXEpIgQ2MIxSCkNFV8gA0xUIGRwYk26MRHwYhGdgRBDcgKQRhGimUVKrXJremJBkga0FfoDCUdDtAr8IAAAAA'
    'eN7JMsYhBnu3cCAAAl4s1rVnUxP0bk+q9WxyLHa95iIOWDytSu2h0ptNK7AyzZmKrVyzAo8nhc4GAQAAgAZHpLHWUDXhhKMmqfiY'
    'S05P7E912JIkb7iJJRSbEHDQ9yiMCkKFFW07BrFguQOEEh1oiGAIinEnKWmMYOWY8sCVAY4MIswgAMDQQhiPpIXkO0W6oJAFgMQR'
    'AgM0zMhErDl2e1qWcAbLkmSRvYZuS1MOlXWz7SQHmpIIqwI1Il4HNytavBKyiBlg4gZRVRE2AySJnbgD0yo3AApNOwDZ2CwfCGgw'
    '8HSTSgruurc7flGVV49TOUhtKJmboAAQ6gbGJhBVwCIDYFuWEQYbMEHEoQGIx7YMkgEA7SKOGgCeTE4xxfjBJXoj15OS47GJJakO'
    'CL5I63G4xEyyjkqjaqRSvkBRg6sAAACgJkHTYjcaZiUWS+uV2RKxalerQ94o2yNHQDDKGEYplhaCtuRCS5ZAoUBRy36cUCCraUKE'
    'ZdsESAyAZ/GAsIVsAYghwAZVNaFIOy1I+qYqRCowGV1ik2gDoa2FxqQNCeSCEeoodJMkTIr0UCsihRCAjcQKGIuIgC0wwhgmbRJR'
    'ELIYzKwqLAJYtC8XKDGg1WIFCOSI0JJtpAV3rRQhQGmsUk+/+37ZjSxAXQAAoyDNJ7R4JQBGOMSynxlUA1I0wCZAAMhBKEBg7e1K'
    'INYQGwQAebcC/juWoiXFEgnxLXi2hyW/Yy1qjE/A0wB7MHIhYRtsqqrEctpAJDHcDQIAAIAFO6HBaWvaVHeoIkMI986zqrasbeeP'
    'kNQwMiSxinV+GQqIVmO7a8+EIiSI9vFQZkID2cgEFhZWYJFVhiRJJgIchNkAlbjTyWIHoRgaoBxAlpQ2zC3VMG2g16WMSuOFWQUa'
    'QDBNGxMng6oyy1MpR8VlUwwSaxiES3cZsKWGGETcVG/X7pTY2yIn3yIa6AG3kAso+ZK7/E7ItsHClq0weALAEmC8wDtRsoDL/q6X'
    '5Bi1M6M/69j2FYzjCqhDQ2BkFsBgi1rwhhEAuCwErIC9ALbigQQSCF5LJnzvm77oNF9b6vlxlsyZnrFP9KanVexH8QcAgCApa7MU'
    'uVVUxVZVMhiDxEwtAAAAAKgSIIRlgNKX5+wuWr0wkefFd1RrotQZMjJnmKY5Wq2YGGqIqo1i0xQ2aRvJBJJaAQhkCzp2yyEYQts4'
    'FySSZ2hSiClnBDIQu0EsMmqrrCTAtNPpRAoLCwCXUvtTFj25GYEhDBMEqDUtDGI1cY3VQ80KKSJ3Vl+0GKiSgSmtZcMw6kYYKxAC'
    '2bKiIaJBEu5uIQAUeVUUkvAZ8jRMMzBO0apmp3y19fjmcDT7kS0EimMZTmMPQH7CieUVG7CxEQh4AlkBCk1dDCjoBvIeeZOfYWBe'
    '7RyzknV3gToAnjsGpmboByRPM/X4WDtGMmVoFwRPC/Zj5ANiOrMMWUCkIGoVIfWFcldVjaSESCj+AgAAAFZb1u746OiyqpCiGUtx'
    '1HXxsi2msydmEFUYAgoMQ1UxsTEk0y4E2Bq5RAOrgFBDlHK4BqZ/Zq9gGQVCrjDQTAYkJIoNNgZL2GkWR1mFgOySLLtWkBhwt3su'
    'St3Igbsr1UFomEijVom1wAA0aTUTAxqDoTIoj1ZglSoFSyPQZnbNloEnLW2lnmy0jAiaXotiJsheElLC5lmGK7p9tkzNtbbt1afC'
    'q4m57onteEVjzDApIidnU/FFsmx/3bPxb09IBeTAslpJ21N4sw8AjmJZMgC+O5bOx7aDF24Vaoe9Y+lLUpuUC08V6ql4o0+CHbYa'
    '1WRTVVa+ojoTAwAAQBrqUrPNx+Iy00SksZiZ2n1yLJhx01qrK9UWbWZJJbUwi3CDcBcgGfcIW1FsCJCSRJASESCxOqouwLIAAYbY'
    'gBkIaA94SHBGTmQZJQiGAEKASMmtACPDK5Tn4QXds2q92iPWmnISBS5cSgWLlfJ0A31vl/dDTYame1YuXInj0kQEcRwayIzlxXKY'
    'QGYMSqkxMYAbkCeLVAgi7hBZGEGXk5rDfOwWXRa++XMRZk4CTwYAvEWRjI2NrUUEEvaKrQVDqdf+kEHYgLpsO1sIDAAQTXQMkW2j'
    'Rvtd2bIBQAqwL28+sgW+TE61RPgSPzQ32A+RZHKKKa4TH4ob6uHIEiJZqyrlSgwTCImJQfm6AAAAADSLgTWaTheMW73NEEPFsGJX'
    'q5ZqYcscLSoZUbbSzNVtb1+RapS5iCVwlUvCvUq2ApAYA4SptCUbMEg2kkM1lgQMoCEOA80AHqkxqOIBA2hZGMcSlgBASlhZiioQ'
    '8SBZjZUhaSyBS8nqEqMnmrxrk1nTZJVsktACIwFcNsjEhvATyD2NZ8gVAc1LX5xcBC7jAlEBuKeCLmXsA1qq9Sv3nO0z418XAe6A'
    'ASKMBAAbiBkSGQQAJorEWAo7BSAU2ZYAQbIL9dBum+2/dhR0mzRfTVWVm8+tL4gAHjzWKWZbBxeeUA+Pv2MZYzZ1SJfsaaYeHh9j'
    '0kQGCKYiAhuPbSsXW0kSgmjuAgAAACQyiIVgL5mJ43yvflLyfgXR/zUomGJfw7lMzySZQQQTGsUKTEeBrQ4TasFfal5mgjll4iaq'
    'MgiQ14rVeraRABhtrdaGYrAAyQimkQURJoWDGptBCK+FsGssy4Vmr+O3IgSDsGgkh8AYGxEWvJ6PzQ7ktdVhmWwKTBqtyjKVAdPp'
    '0hQxheiixlRMruCsIhNZkh7xA/082QzO5MNuErinbamwbip/EpC5JBjvMzfSChuQtLySTWhMBAAAACC7J5RvtHv6SE826KCmpWFh'
    'Y7ErCL4rZr4lxZJWybRQz0+CxbrXjD7RS4419WRyM0mAU8uWmVFjDJaNiHxhji4AAACg3hibFacbrXiJNyUHKSWPo1iCrnzVrSSa'
    '47hbyc2QT/amiDvrhwqyFDHgtCWDCAjbEuAlwi6QCQuy8jCudAm5xYZclKkRBYrLWhUWYIjGTAqgAsNIMinUZNJu6WJtWIsEYNUc'
    '9bcijZbJhqifKMuw4rDgmkDcdlF2rSGj8qIWtctl5MYaEWFp5OGQ1yavnR9EOSRaKFIaXna4dv5n1qZkgUGSMVgOsFfsSMdIvPPh'
    'zCdGsvZq+E90QyKOsyEdGRyCBEgk0pPRd0nEYHw77wACDHSMjWUBAABS0FUDiDAylpBtqBh78uCm6LgqAJ5cjqnG+uIhuG2pp5Hl'
    'cikxSScu0W2hHo4sYVuMUZUqM2ySaES2BgEAAECFLPUorUxGEhK0YFgRGYttCyPDR2YvRpEbGdPxNlS4l9kmICTXABWy3YBwCD2r'
    '74SJpSrFY1sQOVGpOzGseIYl7FJlYAE0yrU7hJBSt4NGQKI02HJIpyUcZOilNtadh0xUAFkQGZglA+HFsCSOsPWkK2KgnFkrYVOV'
    '18pOyLZZ3ixPIh5cIm5PyCqvtY6hKUZpM8BAJ2GAxaYo8DJQ5y6nNJXrpxWvWLCPRa2mYRqKfROPUIZYGACsAP/A+B8BnqAMiJg8'
    'pyZqgWZYiLqLuTvaCaK2FIWQJ6v5sWI8ywBeXNaxhdbkD9FX40o9Hyku61hCn3iJvtbUk8nNpAUjmFWpas7ESCJjKFqDAAAAENkt'
    'kDrXTOeYm52JQ0nOuEk0FYu9wVlCaCORvbc97qEUq0MxUVYQYgkrbFlqK3BJGBpkWELEmoVUKNGqDowZ0wLCBcCp0CSjwGNkrkd4'
    'c8sj4TCFMMomRkClQQYgLhmh6epRNJUpRggQJlf2DEW3LRFSdt14sCrgDuoXcwzxtt2HBYtFE5pSIvHSBhqhOCETeXJJXgj1iEgJ'
    'bjCWLG2Q02Pc642J2/1vDAwIEbJYdssdu1IjlO4tPzIAAEBMip8dNQfCoYENfQAGOBNAZEV0hOaNRgUYfT/buhoAXjumLmXwg0t1'
    'Qz2V3I6ZjxliEi/ZG6F6evz0LdSUSZQJAamsrYkyw1pVKedRRHmBUDQMAAAA16BdK41B6iO2gobKYtCY8uVoApKsWrbzDFMMMwco'
    'cgYmcGGTCiGUbC22BRCChYNALABUIihECEaZQkgOHAICUAAURgYAazECQkCmLUMnXdBy0FDdpgI3YciWuwxbgWDGBZ2JZHfGEcs9'
    'chAxBgjCNelgjETRCWWgwCwTD9AotGSlQHTiygJWgUVyDEOQOzMJDF5GGBn2/lfydmV/g2dncmLfgPabNON2jekoW/h6x+W6AAiQ'
    'bQfual/AwD5PEEVF1D6TYdpcsfQBfkumooS2+CW7EdfDYy0ZixjZDvkDT6iHo59MTLXbgkwIIsuYjgzMqmbNkUYOPEpC+DAAAABg'
    'NMtY13ZCdfUlYtHkTXrZzDKWHdEwamJs1ov4tjUrgBATdOwQSgTOqEpZApEYkCAIZYMJMcSFZWx7jK8BhJulkiKSKNl4iRA+N8KL'
    '2pFE1AAEghK5+AFQCgAGX27uOf3mYg2e5dnrrYWd8liPDTIZrWuGaqERiwNoalhcQFgaJiED0e+0BH3ZYm0AJIAFRBgW1KFZJaDi'
    'eGxCEAE0A3eEQBzuvAdgOzjg780G4y6ANkl269rMf5OEbGgfk+7krwLmTemaAab33qIeCQtpu63v1r58Ch5c1qkmj8Uihtsa+zEM'
    'LpuSMuhioTyhHh9vJg3YSNbiVDMXW8WT8Ag1MQAAAIiRJDi71kQRnd6w5mKQNuPG+ulwiWyWyM2k7CXD151PkxodWSsEckAwWCbU'
    'pBAYkCCEBsARcl0lhAeV6Gotj9gEBkLbBoCxDCkGJFYmjmxK0jBevihEOCoBcDcwSeAhXDuLDdZ9oOnYILRElZ1iEVGxVKmgGB56'
    'WYJkdx1AMakCBQyASGERiKkk0xLAwHKwkpFQypQAAowQ2v4BIN4AwxuS2nZXwUo/YGIsL528NHl2AydSGbZCFHs+wM0OAwhZIBtC'
    'oVBGcQyAjRTL7oyP7VneW5YmxfrEC1+ox5LesjQxVide+II9UPIWSU1mUhAgpXVUTKriFCpKWmffIAAAAKiIsLz3ZCPGjVm0WIJh'
    'MSxtlBgXC1k7p1nSzKPz7DG0jKCRbLcUQpCtQV0jUCAYEGPJQDAEFgbkoNtYEgWEYINkSAJk0yrSNpc/aTQYh3Ir4FrcZAAYACNF'
    'jSzaCnECg+QWEgBxKW2LYEKwJ0zmcpqSly+PCoR62UxXXqrlERj3NBhRkqReUl20DquRAIQkyQocjx81tmRkxAJ5tpQYnVcugHkW'
    'm4RA/xfto8JUcAC4a6A1IEVDKS4FewEAJAAAiLBKVFTtcxgC+1IJY8Z090fyj4PQAH5bZsJFxiV+4g21ktyyYD7UxKfq64Coh+FL'
    'JnVIWUTKyYzUzKMSq4RyxhsEAAAAa0TkMriYbxEjmmDhKoOMGFM2FoaljCPtFo3giAMvNskO7CAMcDQpJDdrBWnufQJchGXIUiec'
    'TBBuKEFgFxJIYYPDZSGAJHxJKnArpqJaK1dSpegGAAAFQMcEWYSohURxgyrpKJHI5YSJK2Ik2xlgJyDwOMqIlpzgKBJhE2EyUFHZ'
    'Bkhw9ej0/Zb0voDSsQkeSbYkhW4KiNwXW/fe+93nvmJt0kzc96b90vAP2mQZAMf5iBUAwLudA+8BId0odoMUykiSAAAAINoZEAUV'
    'LI29y/TMrTFkcWvQNTYAflyOqSa1Jb+E/DZRjybJ5VpSMjHxgS/Us5KLCctabKUaxTARFTSeMQAAABjY0crRULuZ3E90sJGRplY2'
    'ZdjYtGGBmWdYrLa67hXBtCqtZGAiQSgrJSkMHQJYAV5DBHZEMiZeZbtSiohPjB2uIYwFoESGlZISByNWWQwMJmhrUcs1QoHQsayQ'
    'QOaQE1HN68GYXmI2RJ0w5FreIY3tMiF0dxnxKnmvQBYkCa7KgoHUYGKJh8tRlRGtAIskx3gZy77x2rleSnLEIgAQxrqqWGjKwiAZ'
    'A2+y4uQwQaR0xP9qscdTCvyW6pgaBgBkOYilRSrsjpSFiEoe9qvPLgAAAAAdwATI3nfIeR5PZ2dTAADAagQAAAAAAK02kyQHAAAA'
    'vbn4tlb/FP8N/xf/Af8L/w3/Cv8N/wv/DP8J/wT/Cv8B/wf/Df8X9f8I+P8D/xv/Ff8G/f8L/wf8+/8I/wz/A/8W/wz/E/8S/wn/'
    'Ev8K/v8T/P8K/wn/Bv7/CR48lr6Vqa3mQ3VbpR6e9I6Fi2XWLl56ty210ntM2ACGWcW1mjMlNoTctrMFAAAAkC5JQjQgkqvEJl/s'
    'qNtgmgnivbVNLTm5qJjd2PGou3FExgwxJqoCMmNgOR1ZAsA2gQ0gY5dEjAwU1fTilkJhIxs70YsY5AjpCpLyTDTQMU0zmQCeaSCa'
    'VJzRGRcApcqweJq24q5ceNXF3TbY1gps6PYBwZGdFSkQbLWeTGnZR+PJVaYRac1dK/NOLFe0JF0N98Td7Z9T6JTIzqssCjlARrje'
    'O2jc+Q7bDvD36aXDAAcGbANihRskZBsJ0cZBwFWA0GYAwAaw9YH2BozaSFi+CSxb+5IDw/b0kKUfgwH7Ydvu+BoAPkzWLoU2AU+o'
    'lfyOpffJ2wHcCNVGbiZiE3KCfaWrmDxGSppnZ7YAAAAArs3qSWpbp7J5knNcY0gkxIcZeWGERAy3cqkRWJr7LDxfO7+o2qsyashX'
    '0aEtwAGNPMKGfBCMDYHtDkDSI7pkp5gfgoG2Vo8HQwCYcJETQknUxdPDvCvSSHUqwiENIhdqqH7ii7NVkOthAWrajmtW37TkSYUq'
    'QBQYiK0MZ6VcfY9xJwlJmkXRzNurcDwRCFc+88EcFgQCJJKGbrcVuc/8FPdDsw+47uGrZ8cYbGODbJDA7PQkwRW1Dm6xbCRhA/IN'
    '9oZkgxyXJDp7bG8LAAAdSwAAYIS1ye+SQbLvxrDJzzLgAP5Lpq4n9cWquC3UjgyTWWnJ+sGqeFrEtZF7iNiEvpItc1Iao1LS2XWB'
    'TgwAAAAyqhrYxm5DZGmc0bGaAR1HMSeivd8iwY0sPKtmsWLVTM1BBMShJCmODVImGlkxBIUEGBsohqgdkIKwSCSkusZINImqCxyG'
    'uRiE7YRmXOuSJiZRRKEBNhxIvsJ1X6wVUC19d6PQEnrx2lHiOLsUbFkOtKSyAifxgDBtAJTMqnJAoYUxPRZR2G3FI42AFEASiJQv'
    'ukeOnQjV4I30SeK1VuEW5hBqFQm6KEuWaVtZ1u4jBw0GuTfsMeyXHUUEREVQmezvyVxUVSzRxaPCziCSp08VDsAhYNt3KAAAAAux'
    'b0AE+8a+udX+5QsAvksWOiXpxKU4FuzB4y6ZmRQTBy/FtqaeR26EVoLts6YZM5gqtuQFJbMLAAAASLCp66gOJobd6YW1qSJoMCqj'
    'PrAeGitvTV3zxTBtFEkxU0sDhwSLjRyqk0CEiHUsA+WlF97XAEchAGkz4GJ8syoBBC0QO4A4dIIAh2Rv5K3t4tDqWVmogAYbEYIH'
    'nydUyt0suWW9qK8MW9W9AGi1LMm2YJ0QACyohDRjVOuImsSIRSAShZGwBUnGSBkpgWQRKZQ2RoTI4ctwi1xUgaHBaeJcAz3OBWsv'
    'Jf82YkVTMtQT2niOfMWoAN17lASSw5CADe1LBp4cPhs5pBWIgojqvjwUAD4s9sbH1MULWyJqpcFiY1xkHXzgQK3kRhggcqw1RprN'
    'YpLOOW35CwAAADGjHtQemVqr2eM1MwhFs0eGElybJCUag6haHTlktkWCuCYJiyxboWUICocYMYQSSNZaoEbEGIMREQQGNCGkcGMq'
    'MhFNT4DYwAsBWEJFCDB2ljrFiqlS1nk3hSkA9fh91/bqKzvOvi7tToQaPa+lCuux6VIBSmRNOaSk3bbNMrYHASx4bCJjIcTcwiR1'
    'knzGCPQibA/cDVmQC1+OyvPVtOVrEirJko5tbAxCsCM2eAdIYSjACh2RQEIosEMLP4Wh3bH3EgAA9CHIGBsIuopiezBVK2CBBJZ1'
    'I2HungAAWBUC/juWJRapHVz4Qj0p/o5lTI2tY5QLb7AHTB5jA4BIs9WcSLbBtaoxKrEh5OCcXAUAAABvBp1faKGmuoM3pGlgGuNT'
    'MKmtrfKbYvi5ZYbQ7MkNJpKLoiZQGAJGihkJASPAiogYwQCgMIBn+vLFAeG97JUCqFZIKywABIIk3URgAkjksSuoAncAhgIAoMrZ'
    'P2oRdgucI4yWAAd4vNWijRHmso2LWRXJggJWAiZxCDSeGKwZgEbOUKVOrRKygWUJl4mVRGvK7KAjAGxkcH0VFmSADMrs135i/n1L'
    'UYBkECDAoisDgDTTXyEWWvvAqzxovZ0NAhASYDsIhVAnHkPxAAAAwNzEejLIRlzd2ADML9471q4kxeIDT7AHw9+xdiXJJx6UJ7I9'
    'MN5sS0bCtFirRrGpqiNfEOXRMAAAAEQGEXWroyXPmGm22LxSTGuJgtNO3IfaQFONNOyTUWkmLHXIV7VAim0LpAoCBMKswnJIAjAp'
    'YSlcbSO8Tg3IQBqcolvYi/oxvboKScO2AkoSwAVEgIkC4hE1o1qkmhqXO+EgS2IhHIaVeoEUxvNa1WZarSoaEzu72y52roJig4da'
    'DDZEDu02TuXKHUcZVKmABG4RU/SCBYzLj0zohMtOcUwH/diYw5sPKlcYINzFAffGRAfOmf3ryE+sd/G+2D+gCbBlJGxFTzcj0u+M'
    'mHVtxFJBANkZZ0/ePguxuDi+O2beZaiLC0+ojfaOWfEZ62LFE2olH4FahcgyAqQoTFeDYC26Uq5iiyEEnXNOAAAAgKap7JXKlA/R'
    'osqMLx0Z49QcslqaMZTdo8SqZeYSgZRQIArQohqQkMLQjRAgF7OmFhS0gG7C1fTPi8dBFrKhh5gUVFcSdDHDQoBw0UPRLZcgm1Wz'
    'gMZN7KCdSc5qZWqaQrIBlR2QWYh8xyxKCdtIXEW1yGYEtIdSbIBaMBQRNo4SAdYwTnza7So+rkiIJBIh/gkThPGPXdaJ78wIft+5'
    'SKDABgcANnsjxG3fahEIEeKdZekagroYAYAEgOV9CfcOAiEpKjAAAOoIFAQCACwDbdy+I0uA4YZesUIJXjumsiT5xCV4gz1QUjvG'
    'ssXG4sIb7EHxI6TaUlAlQUhRW6QQk49tVlUxmYdKkcmvQQAAALAWY1w1am1DRbVQaxDHexMKN2yjjRQjRjT3LO3kFEExARSOyN+k'
    '44zHKAAhtO168J5SEh6ZEWEiKGMjiIZsrmSponPIMpYcMbIEBg8wRG4URp6VwVSGXYop552xwhQy2B7HlqoEmCTKKyMgmY5psE0R'
    'ObEBQBQLVREanwudGcIjCmG2UBcaGhljo5YOJRGCDAJOEkCZFxi3uwgjxcIhQjib97y++VTxYp9RBwALwM2HOOrGWdiRAAmBTdxy'
    'sJOEu2HUSAA4VBHQNamxIW/sk4c0IgAAAABeO4apZWyLVfT2DLWeDmfHINWMMXHJfjytq2eTTwTq1mLNUAZIuXKqziDZQjVTHqmG'
    'qATNAwMAAIBqsrK9lp8XBjUV4l4H1ZdDI2dyu+22tCKZTS9VxIAw6sJSY4Ll7wpwwXdks4ogSOPVEkI2xlDYGILVAMqIRDlFUMXN'
    '8s6HBwiUZYFERIZCGx32atrNalPDKjtKO4FCevUhYdAtIO+e1Q0AQoaoQ1zCeA1AtMAq2T5KYFWNhIOI47ZA2eVmZTArADBYJaii'
    'rEjQhHEoeRUWC8RAc7edCrQIyxBaNh4xmbeFFpKi0Zw80WBSJ5YwRth2TAwWQsIgkFGI5bg6UggAAIDVsQWWQmkVUADeO9YyJvnE'
    'A39QT8VdsTAuuR9c+Ac1k5tNErSxZTYxczApy81vDz0KAAAAgA3EcMqa4A2zTbTHRTElJtHiAoa4GW+qGBlZRA0LSwRDKmyCli0E'
    '4RWXwDYKChsQsIFkVeAONpF6UtgkMCIytsE2SLZAY5YEV4SSFMv43GcSf4k3+yVMZXaHsde2HCjXODoEaBdo+rIj4LACLYMCxoNk'
    'sCUoZ2SlSPvYd0XgpSgJA4ipVViWQfiVpFlggVZrVdelUAjAdFoAhSU/UCkER8SAMYQb3ZMVQFUQE0GNs8rxmcypKnIOgqYixiOK'
    'KpoBpFwRAxgGTVIsEwcAQDFlrWpqDjoCUxV4vAAAAABeSwasRbbGKvqzFtfz4SyZpGNSX8DXlno+fAuUtUQoiwBtYWumZnOtSjkQ'
    'iTkGAAAAQKIPJgVItl9dqlIwDEvqYC3VpJIo1rfCSGO0ZZ6CqQKhnCYAGthPmoa2pSbsAE4XkbllpKxehTKDwSjkU8EnIYUiAQks'
    'RjgLBIZA7LyEZtwvNMNNW68Dkopq4GyyzjJhKkOGimwTRMyVriyPpQ4GAiSEcLaHCoUIy0R0XYFsBEi2Ta0mylGaBgaDKypGSqd7'
    'MaZiPG8D944sAxKKYQJJ7I3TiXhTJWS/s3Ou+1X3dmG50Ua9cBtSNhbcZJACYwLZkfeiCIBENwgskIXBMpF8AFAA3ktmPiargws/'
    'qLVhMFk6H9MnVsEfam3kQjuxVapqZiaxGJ2ddgoAAABAo2BhMqk1VFWTPaiDaZgZ6y1+m+3eSr6FpcUoDasj8lqMtFmKWIGWJumg'
    'EYVKcoCDkJEF0BYhoGQRwj10OgWEErmoCAUrKi2EyamIKodFTdPT4pipmHHhUFdl14aqiRhg68fqZs0yrCTqg7QJh1/8DRURe1PF'
    'hZTA6hOkJvIYxdiH8comhjdDDT00IcIBltwVEYLHaIQjx0ifFYAAAlngTdf0St2+DLASGtmyLbQva3NP+KMgHiA5REaWAz3JfAOG'
    'EN1DHmZk7Q0BAMAVAABhtbId98O2saPuENNhIIAPAB5LRrjGtCU9dH6sqvWsOEsmcUuaC7I/q3I9l7wEKnWDUGbaBhk1RlVr4MlV'
    'WhcAAAAAthBxfy6fsvljUDNnRotVS1v2O6aa+aquB+wbQU6VXMOezRmGUBHTen/f0NKhQbILSqqgBuWYMOoXGe0Neh17ImGICECY'
    'Ilw00DEASgZTVMbgGWmUCUlkgIE1DQaCFsUWTQdZKkixTotthVNXRCS+ErQKRrIWhNSBkhRACcYtszoi7SYiLYKi6CFRCNAzmOpa'
    'q9t4rSkQBBplq5KnKFvzR7sGmJJZTallZnZmfadWF6FY1PtCAO9hroLI+iqimrfIk0dGCLC9VFnKRuRtFQMeTHbGxcRV8m86P1BT'
    'Ekw2xhUyjpJ/qb5QK15MwkyVa46USpTfbPlFAAAAACIxjNDGTbuDNFlNBVALRlm1bbfVzFntTVpLjkaitkKbKLYCyCCMO5SQsAIw'
    'RQG4Ihwg0GIVE6cLAKSlCgskbCMNIYoQocO4EAPILQCUpEi2E4BIAgDoBoAlpOmZNsr0nSoYZTqRypHlEBMmgVa5A2qsWVjUNsEo'
    'JamTSpJdRhAXeDVCKGe6QQU84MC00rggFDjUGCQBgDGXc8OZZVrRKgGBHQprWwpNREFMBFFG5wwMKLC5LdwJBxDuAtkblr3HN1gW'
    'gAh2ChwAGwIgul9BVJ8a9qgKwItlAIwAniumpiTVxEu1ramV7I5ZjElxyC88VagNH0xqAynD9GQRRdiaVWlUMYxoOzGKLgAAAEAT'
    'bWI0GmZOjZprxEoJ2RhJsbVpT/CYmkrJmDJ0pGpiQksT2iUhUCQ+ArW0iYzo4X35JhO0jRA2AABujMWgEAUGh85IFMakGBwRIQYS'
    'EZRtgoL9kNdCLRDepB5WN5SWIhSg7hpQD6wSQBXTlmysyl4GOQJmWamRZWoWGmxEKzmae6dev/o02fj0orRRPhZBtySlEG6NlfAQ'
    'tkmxtADZAZjFknDv8BmQZEUxY+ydtbvIWMFTSGDTxQ6FcOAhxw8FAFhg4ziQFAaWhCAQji1UEdGlytnRB80yhlqUAB4rpizFsKQX'
    'CtSezIqZSUks7YEGtSNvEaKOkqyJjIDIdGIlRs1iiy2WBN6UzBUQAACQUiCVvxCbYgVqdWkOWCZD9ouwEZdS8mCX/dSgEBe8WiI7'
    'jI2xhYYBhRFkQegNI7BcILTY62KQaJAQLOQA9RJaoZggFNqzYexKxgIzkyseyCEWKBcQ9DBcLQFDgfXGHsfODTIXqwBqXNAro6Yj'
    'sLEHAAWiDfJrNcnHGKCgQzOoUNq2s0fFxABxZjMMQFkySN5MzIRGWEIisR4+6JhJQOb7H+etY8b+7cDUzBWjAqMwMN5tkozismUD'
    'gOMNJQJQAuT0dxlsoXggDL6RwGBb2jq3hvuJSpYzhgp6Vg7O22vpxwIAAFAA/kvWqSb3iQsb6nEkmGxKSu4TD9xQDyM3gwhjZ5jc'
    'aDNVca1YQnhEajYIAAAAmlpsqYPNMCQWS/P8UFazScRbQq0+sShKrFbdmBFCoqGxYxdgGW/LKMSEd+rtNhICSQosBgEHFpCZBksQ'
    'mGgQAoSknHQqkly2wnRACpkXEpLddAMEIkGeXHE4zZAoWziJJBIBxkE27TZtECUmUEZI4Kqs0wwmNmAPbsYjBiYEAPAhX0kEGEkS'
    'gfObCcchVOboaxAMpwmYmcwkxukTDJLRQtZTwAHV4Ey1AROVCaM2ADggRmiZBsc0xmBCi5g3L3QLDrAtXX54lgG+S8Z6jKzCS7Wt'
    'qvblyG4Z6l6YPvFQDauq3UbeBDURKRMwk2zR4E6z2DFEyVCqC8AAAIBRbPLWl5Vum2TXFCqSKtNmTa5rEHKMzssWVi0QLBFVK4EV'
    'RkITYAkjsPACkuOaJdw1OQYbBGiFcIxQH8L38VmABgFqAhNiALkN1YHpS+klvSFBoYI2WJ0hssZ4sXIBE2uApkOVXSwYUFIuAruL'
    'coMcgRqLdhW0g452uBLLVYsVsDBKqlKVDIBgtHYsSoGXFQSyDOLyQXWt6x5nhBAmloF15wkQ6OgA3OgGWZbACIEjWwZAmOxLOls/'
    'WrZ/dFlj3hjrPZA+Uqt3DN3uaE5Fc7fyBgFyA/5LNj4l1WLFE+rpsJesjU/eJqhuqD25mbBAO1gH26bBzlSS2ZKOGAAAAMSwuCQ6'
    'OjsoDnZHMQU1DDW0UUfRBgNETcmZ+WPk50zVMkCGQNghiqV4yTdtNUlDtZYLsEAiRDLZkEawWJC0AgJksQlvox1KGud/WdOAYypH'
    'VBihjQeajEBA+SmdAbtAsFICGXLXyl8qnUAULpIVoBWmYmeDdk2oSmq1XUkVSjBMLtg1wrkApJc3B0+EpGBJTAHEyTIA2BiYil1Q'
    'WEMYd8heSIRgdSTLEgYjQQg3FgLFjQVA7je0FAx+GXvGQAZ517FsBRCHPvsJoM+7f1MA3lvWIsWKxUv2z4Q9KNktCxHL5FPzEv2Z'
    'qefhgwkLEExHkck6qlKzuMfUjoQf1wOAAQAAQA1Dzca6uKYllhBz9ll815wwzQ1qRBY0IwFF6aEiZBVTXS2MDJESNa3YWIUFgQMh'
    'QDIEGXYFJGHRxBhCC7wANSBwFJBCaoGwZKoBpy2HihEBGOEqXCjAYqpIOYzJZaKZzuQCRDadZLBaEY+iQmhRNGNEWbIDLOIAhD2Y'
    'GDaJwVgKR95QGERgAFiZFnFRnWVsKIDQlNLEvXBuYQgmjsF1A+NgpshrO25fLHaAhbSBzVzsE7v3poQZ+AE3BSZbmFw1he7mbCQ3'
    'Um4iCABAfAMRfktGtETWxMv034mpHeaOsaiF8Un9tP04TdTD8GJ6pLU47KhiK0vNzbkBAAAAZJ3pgoOjLRsSTwxGokaiZp4ydvaG'
    'nemYRoYxMh1hKQY2FloNBkYVOQi7Q5tAWDIBTpBwJm6UkleFFpVah4CgJx4SOCG3tm+YJHwSnsTg8oAdV7UNDtqOEeCwVsZKgwGg'
    'BGIys7yUnY5R2gyDW6QMMQIASGeEW0kCwoaasmadOMImrEyABiYjUkSiKEBRNcA9EUCDET2QsQzN1bcayxYkAGtpOwuflQx0Ghlw'
    'qNY29pOEQyQjOUDo2RIObsggXAkjbwdQdrJk7A8NABZJHACg256MbQGE30IQCgyAiqF780Xkvr2x9zG3AMhGsi0A3ivGrkfopH5I'
    'bmvqaWRXTF2J9EP3Ibot1JPizfRIMMFMo1lspcEJnUDs9A0CAACAmJrVqSgRm0OOm2YkhoDUS9ypaYvW00AYtfY4Vtt2gyiGDoGg'
    'aRWGjUKrjB0aMEPdcGBF4EGdFRAOg5uZLSWTrpxqhdaCkndBD0iQMfAFaphCEThtSh2PBNa4oEEN5pAeQQfC2YlmVpuStBJmGkgx'
    'iACysFDcTmMUGpkIRGwnnS9hlxcLr2EHSREThy0YEGaTZBVzq2QDW6DOJkj4AOI0W1jqYglbnlGPz4hOD4rqTL9n15Hq8YBeCzQf'
    'X1UAsDl+O2BxEVGpUICwLbaQJ734wRxUxFhkf6WyVLGQp676SLeXHwIA3jsWrsXU4iHZZuwHMXjsYkquEysm1MOTCxHDWlU1qtik'
    'QWP4GgQAAABRL/HEmYQkPxylVb2hVCVfx9gz4vTD9glY2bEaI/Yl2e9JyQtVrLgDBTDIYIdAaAhHLrAV4IlBQJh0GI+IQMAMCcb2'
    'OlM9xgKhRdFg7BUDQNOsYmAsQsAeQq0wQJoGMLBmK8YJu6Akh1SEO+nsDGd61gZLNqJM5oRtkxQZliZ7BlYFuRTdkGgUOMmSJFRO'
    '59jOFmkwxgSISixnyAAjJTcFrl+tjkmNtJBb6I+vkk0b1OfiB3dZfSWmdxUl2D18APiRZIHcnn8hwODTEcuA2GnzrtkpbAg+NGE8'
    'bLAB3js2LmWQk7KiQT0e6R1rk5KJQ1oJDerhyQNhAIKyRqbYqkaz2MTEGKZ2+BoEAAAATMMwG1OVBsu0rSmqlfFYcYtufAnddipS'
    'hL1VtRAJsKIOA3oHQQ+lIBm5hezAlg0WAswaFjgYPAIxRhaJg9BYhdwiAtNpJbSACowGARXYZVGxWhYEgIhC7ECAQSCZOEnHUUwl'
    'QIItLmNlTSSTY0nTQ4ZZZWR3hZJBJdfCmiYBVnvSU6EAQ8i4AReQaicwaEbPyq9w3x/RFdnaRkZItoW7skKEd5IxkpAz511P6Vwv'
    'bnIPYBy3ZSlR8ekiFs30FoTlMGJ3LVvskKV3BzfIAD47hqxE1KR+CA7U08grGeESUZPuhSfSejz8pJBmlEElZAJJViJSzGJSylXF'
    'SgIh7ewCAAAAovqKmmL0UeWblpuG5E00djtq1FGg7sTY9qyyo0zIAnAgRUMivYvCMSCEtJBgy8Lp0ICLrMOIE3RJ3oR4UBiijA0e'
    'IBuEcRzGU1AK2joKkqgnbNuMKz3rhLmt5hJ/TGrWYgEiLhubpE2QZFBpo8SSyaUYgQwQzYBtu3C5wC7ABYYgUqSyDSQAmrknFrtp'
    'g5Bkh7vmr56t9kW2BEGTE4n9D+1uh1bRodoIMJ9z1hoCbIz3IgDZ2LE7rf0rSxzYbsHBH6m/rRsIZCR4C3BHd1EEyWJmTQUFfjsG'
    'rMT0Q4ZjoR6O3JIBS7F16WCDfSl5E2RNFhQFYJJ+pFSVm6OUalEzfwEAAECtBbFqA9ZaU8G0FENRi2lxtNtq9LIcRHpHjHtt7iWI'
    'jCEiWGBghTEBaJstRBY0IhKeoEMQhhUAYFWBzKxMUdwyBAESOEhSaIF7kjU0jFt2rAUQIAASRE+VmM7QAlMyJlW+xlnPgjVaK2EU'
    'FeMVKkQpK6ksts4CexPciKRQLkkVyCZEA47VTgertAoRYsTaJsTyAhgPSLEwIKs4CfgMV5+N9XppF/U3DNhWF2NAQRilMQiFVr9U'
    'gqesADAAfiQQ31Dd9A8jy8JLuDgIZQwCOjIWkgEZvIQCAH47Rq4X+ZroBW9buZ5LbsfItaQ1sUje1tSzkjeRWdbJkGqAGWPlZlOq'
    'SoOjvEAoCgMAAEBZa8z4XT9j+DRbEXAzbszbHBqbosFsUMkkdst6DEOkJMXYCoFGAemQ8KGhAduJRAUWKW0CeSXYDmnUkkCkrIXA'
    'QuAk08IrFlZWEQowg8bWg2t6m2hHIdNNICCH6oQs0dnrMneSi3q6os4O4hSSHIRIiAgBY6qMHZddEsKDbRRG2inWKqKQmFhVaxvc'
    'FS7J4y1gh7FAOFUM5JMlSHhzn2tdO+o/gMU2s7za4azq71gAIpLpd/el7y0IJAPELUuCNlaA9Y32oEBCAF47hiLGxMULN9Tjk9wx'
    'NTHWDx64oR6Hb8iyJiKzWhCIwYxhRqVKTCnpOCcGAAAAL5RpJL1NI3q1By9qHREZnp52EFcbO9a2xWMpppcmHAdiNasX5VCOxAAx'
    'lIRDcL4tja4rENKTglgfuCGBjYnRW0DgCQKJAbANYSxlFgrWOG5hG8ECUoOSzjYDKyUSY9LcXzHaVWBwKGSIQLTKBqoBxYAlQ5j0'
    '3bDySBZIYAUaAyKVQQEOCERoFiQsZGEHehG5jnT5mE6NvxayOFIbv7p62YQmAmA7Co6OgBkhmTeyrbjAoYGuEViSQRhhWXin2/wi'
    'YgPWM5YII3tjWVcBnjumPWVTBys22A+R3bFIMUM7uPCEenj8EPI4s5KZp0IEGYjuc+eL3JqcPIqT2CgQioepOH8BAAAANO0T3tge'
    'KWTrK1tLu22MY6J/XW4Z8z7Py66ZlGqnQRagMILABYU26GoL2YTSigqhQLpe4xEyYCwTRslGsgYcggoszCJaCzwOJMAiHgpaAJsG'
    'MMCaGgsnUkZtImCH8RpDZQnJlEAo4lXYBQpboJ1GyISALHaVbpalkNcmRTJxKTOUwzIuIYVdJQkziKe08gBABklKfnCWjubroE/V'
    'ygFIiAB1Qlp9fiHoR2IBYqD1JAYLAfaNLQkFcihhiyh2hopiz+5atVRdKCC0YAiJFAL+SiZwTGqP9sBQoXY0lkzQlDQf5RINC3aT'
    'fgLKM1RElGUEyAgxlbmkMwmKrcqDUx15vEFCaBAAAAASAnH14HNq1uYUcvLBW34iqZm5wWun4ppiYhZR4VbEsaKBYMoaG+NeIRzh'
    'ZoQRDqKRvqlkqtUxBgBlYCGFKByMERoCGmjDhMhBCyFhmAQJQEsKJRiNIytKiZHxtG1bbkO84jSNUnRaewCaYJE1FVbhiBo7L+pa'
    '1vSo2LQwavEkRqtAYwAEQlKAVBTGXpidDB6tCRnwjj1uThieJRPuzHiLmF6SDcBvmNn7tkxcyLKlHlbbGGGQlB3dYYzEqOn2oH7/'
    '7fr9d8MdxCjBNxwAAPgpxBZ+SwagJPokfGBAPT22jnm+pfohXNhgD0xfAu0zCdGUYVZltqoqRnlBasMAAACAnSpu+7LFfcMOaYmn'
    'I8qwake2szXSqmG1lj3PLbHapQCCtbpyI0CKhogEgRAOXTA4BQJCB8CCrGYQgAE8EmVBLDAKkKQCygKDPG6gc9PF9RIWU1VkJUAW'
    '69JQd4+cuEpSJiYIyKDlMTEhKB1VABIeYDVDvBgrhYSQUKSIrKwgE4RcNYRBSYbIwpDGAQMKQWEldIRPSu2RMQR0pxHSz5LQ6jPG'
    'jeLJJKTaeYq+B0tBOjOdDdk+fTVfD04GYP9GwrJMY2DtmgwBEBUky0Bzc0tHyPFujg3eS9YxJdUSXjpfs6AeH3/J3sSYWNJD7w/q'
    'aXgjWiMZg61yDDNnzqU8FOWjugAAAACMSkzrEU0NLBQ1TVWmUtNDs6TfUYM0gpVcNsqIskgyBjGBduvY8VJKBDExmLAsE5ICwIJA'
    'gKZELCvFgE0aMYKdjZcxYDuyJEgqxGEm80j5MRNi/PUOpZZvLHLDgepmqyQd1gQdqBq0soFJtnvtaPAClLFzk2YGtGpTBfINT8X0'
    'codatoJUODtQT45JqArInh4SCyoXYRcBREOqDeXVMy0kG4glj/ZpB5cMStZNqz/LKE78na3ebHTy54s6Y4vYCADgYmOQBVgAMjEA'
    'gKA3thQrRGrtt7jh27BtGykwgbPmgyiiqCgAvlumpibXJb7wXxH2YJhbhqYm16W+8F+Zeiq+BbImo1CRCQazU8XMUSkHXmjtaQ0C'
    'AACAt2o17ba1To5RqcSIS6yS2EhjY4OPKWo5Hqw97mgqJDCEitjCUoABBWE0yMTCJuEKbDWYXj0LCAOLBwurgFWBhTIEYzcErIAk'
    'EzgQPrHpEk1HbIjIsgbBKnPN661vVccd98yQk6QRJI5OMzhrqtEEjEa4FUoThORhELSJ6SbBkyBnG1cDxMBcC5BUG4EMiGUYSwAg'
    'QkX9KR/ikoAAHpPQL0tF7H9mpe1WJYPVog620FUbLvzvTgGAIAIAAJi5wV7FXkXXparAZKGCCkc3RFQtbKxGAxwIAAEAnktmqcbO'
    'xSX4MUvU8zCXzJJP6lPKD8GPhdqRt0BZIyILAbRbbM2oKueqksed28nHXwAAACBJsj6a6IeTQ1cfF1ETtc3kJoyB2SHNkb1mUjtN'
    'HdQFjKQYdhjioRuFsAVEIAGJXFoCAscO5QIhYo1Z34ZXS1AiV0CSJCQJxZGlwOUmS+BKDIMHLAIAerSsAJ62g70L7NlZAMagMlrl'
    'WQclLCwEiK6F1EZokaSAFWvppYpWC+jFDRRrjQegiQGgRjZOGppVyDPLAsI2QEcBIo+z1OGOkJuXOj3nc49s28jGEIKwbV/YjiWZ'
    'W1s6EJcd2mDvA4ABMgBwKzYAAI6qBxwaxwnkbtNPAbZ3hFiKIdsGgEUSAH5Lpq4li8ZD8DZTD4+1ZKxrsrbEFW8L9fT4AZM1SVQi'
    'JIBTcSqSMwNSzcqjKgUqd6S4GwQAAAAkqr2diMFmsdum1LJ2NHkHg28MDcFXWtktqiriXUjZscBBR0AkAMUiFCSPJ8gMRkQRqBVC'
    'RjPMDJYAs8ACh6v1dGQUNQjABAIYEEBDKGiFgCACHCKDSBwQJcgrLJqJ2yIEVan2xmEhp8qBHA2MwiCFg1lF4aWsCewgRmE1obra'
    'ARL2Us5SDgYSlDGMCo8XI5DBZryCIEcuGoUAfuJMVoQNPIWyrACZSwIhAMInCeMey7KNJdzFAlC2gE/PXcQA9APGgawnB7ICV6yC'
    'b4UB634kWwQvFW44pItkAL5bFjol8yWs+EI9FnfLQqfk2rjwA/X05A3KmpBZFHpAZJpVVTmxDEuCPEz6LgADAAAqWKxtKqT8QhG0'
    'qptlUx2ZafCW6G5zNyYOsRelCHuR6WrbHIYIQCVh4gCATCUkRRgIy1qaagjGM4AxXYWRQzWBbWUEbQfCAVYVgFnESohEuQFAwjRZ'
    'wIRM222gJrX2KOYWYStog9EOmCWy0bKwIm5fRlJsCrgUvSI+EAEVE5EMhVJDDjwEImHoS3XsTOtxBxFGCIkQKMWGZXWuhVVHuIOn'
    'zjRa2VgXlQjxkMcXOTn3zJCNHwcc4N7LIBBCYP7KuKDYm2PG3rAiWXesYKxVi4cZJYd6JaaCA747lqYkxWLFAfsxkksWJsbWwUrc'
    'UHvyYIOAIOgzrIiwFZtHrmJLEnIbcoMAAABAzGI1hpzVVMGpBluJhqDWnrLX4NqhMlaHVSPbSRhIaWOoYqOSKts2bFcDCGEwQQyI'
    'QKIxoB7XzcOu6NJSOZRDESGHxrC6ZrCSuFuMzJCLQNiBmudm2sGZBUYDwHSkgpG4TGreXiPCuHpM4aEKnJSgDGsyLhAAVODCQKB2'
    'lxBAlEnoZYaUa5WP9oo3eFvQhICWrk7M4IodD3GNghwjExoAcA2o3KrqIMhOjEHcRlSPFW9yqcDYsQFJBLYbUNu52Ejg/UYAgOXF'
    'ALQAtKF/gIUNkkIvthAB/nHXwc6b6G0/gbxZAD4rRjolb5f4wG1LrWRWDGRKqoMP0dOWeii+BWorUqYA0wq6xuRiRq5mKTVavslf'
    'AAAAQI3VhgQ1Fos1ETBrppODdIlmcpRJYqiyScgkBpWq5o5XbhTQskPLxoBtboFtgyMwAz0JqxwNE3pE6BJk00jYJAYRGqSR30Sa'
    'K5vHMYLhIIWobO5iItkX3VO2jHrblCWRa0J13CHd2qwWkqZBQgCWImEKx3JiCREpDmWlkIEc0hV+QlCDGUWKcAoqihVKkgzA+Y6z'
    'IdZQ/7+sWp5ptSdjQMETMpL3WApkC4OfJGwwCAgXsYXeARhbty0AcDYA4E6LsWzJGMsAWJZvMRCGUiMk9sQjLAGSDAB+G6apZPSD'
    'F95QzyW3YZpSRr944Qn1NPIMykpWRdYmAAAn2ZLg8VKTqZzKwCNStC4AAAAAMdYo0Vq3SVMDoAAWszE31YUUozJMFBmqaMzTRfZp'
    '3iIjYxwUEhYKA5AsJ2d9cTx8N+++oWdJMkMgBhBjAmUosAGBSSDkFcaF06IxeLzukUQQNH1KWTmRnnhgwbZKECLZYGARHgVhCFS6'
    'iDUjQlCNQDFowLbS0EVIFqjGq1BmwAJTEzAujdAU6cDIAOCyXJMw6tOnZVSd947wA1mucj9CYrea3T8AzHUrcA5Q8GOBTERhN5bC'
    'rJI3AHkjX5TIbt4IawRMzc9TNcz9AJ47prrF1OIhmlpq6vGwdgxMi63FhW2VenzyTpickmGinclyDiezAoNNxVaNZEzgad8FAAAA'
    'GN80uNPElMdxzc+AuxbKiHn5tfN6akqRrE0DrRgjrqQQRXG4SCaNIKjC1lJHYAQyxiqErUABuFlRekChMIgxkgIJCY2DKhophcUL'
    'pZRGMeCcJgQFcqrB5rQmIiGEIUQTKbQw2GRoYmc8hx2daBgP8XjMNAIGUa5aqdg9jSZANdkLyk2z4pQGEACs5BQF0z3NcpxFWYGE'
    'EqSUBabY+gbiHgFYxAJA4cDUsuSfJtd9qVqMvDsDxBgAgJwOW1e58Y9yCiK9dTeyfWuoDBUwTcPUEZZ6tF/lANnBRFQMVAFeOwa6'
    'JMXEJbvty/VcUksGMhVZHCyityep55JPQG1NJEUJIFLdWplpHRSdFMNyjUm8QHTuGAAAAKw0a+UkS/9VySiaILttLFXXWMvBsBgx'
    'FsRq/ggQLC2jsHGDMREWKHTECAJjG2IbjIKYqsc3lmlbiiCeHfBZSjUF0mXGQocLtmSCbgR3yZpEyU3QJCgEK0uLn25OElJmyDSi'
    'yRARfJgcjRfplNWWGV4CpO6QhrTAMlALSNO6BAmEDKBiZ9MmTEaZJjP06ypi7/mGMM8HeX66+2xT9m9N5NVMmycaGBkAANBewQ0C'
    'ABVFJEPzJCOLVXvTUFAxRVXkGuvMogC+O3YuJvOJl86tDntQsjvWPsbGwUN2q6GeSx9smD4SqYgZpLSNqlSjquTxMkHSxAAAACCG'
    'Wk1TLHYMsTpkzSkKGRPNxdU9mfVwkc16kW+3hQElaYAJY0kBYBOmAVpFZCyB6ZhB0yuWQsAwC1AUYsoKWE1ggA6ghAjtNl3GIEBi'
    'WZhFtFADRoKKKlrJVOCq2OoicazQkxwFCjNg6YamUjIAhgZrWGqysAhqaIQNQFK0axmDmlY3NClYUFL3jCABBqAr5Uy0VssQOrER'
    'CMwxhUJVay8DsQf4fzztKB3ZxhFmuwETWQIBeN8GwBaAcy/b9hd9CxAIAuMVgP0bv2EHtyK7RQC2ULAv4wMA3iuWpsVq4xNvqKcj'
    'vWNpUqxOfOILNePNBgkzWAdVzcGmWfK4s7S+QQAAAAg2VHyCETdycqNpRcOsGYy8a34Tn0a8jChr2TWwyWm+mWKigCgXBV0hjS0i'
    'CgiAnkEA0sgObYDB4LsuhCx1JRyC27JWcAEYY2OgbClw0aVHG8gDIIiqnBlgtdvWCYttA9dCB1IDECYEEVckMJBGSySxwngxMgjA'
    'K0ghG+kFgl4s7+zlbVFmY2Z2eKF2EhpQ01qcjIUAAM0HDgz/viGz6hGR74vEUmwJZAMGMMLGOAbHatiPax8JwUVfBQMBcIAsBlFN'
    'zlF0ALWCp9A4lBQoKgAEMBB7u037PXGwALAB/jv2MsbKSfrEG+rhcFictIuRh/ALX6hLk5sNAww6VVWVikmBx+NrJ9UFAAIAAItR'
    '9ws1YKlZ7Y0ZS5BpW0jnjZiILWYVddhNwunEUChDdLtem0C9LngdxxVnAADqFvaKbU3JKIBeEGADYkGBwAAAgyUgkGWbQCJdhWyF'
    'XWAbZOwMAUAGAMCJbSkEheq1wNiA3RoiwOFgkqT6fNnAQAmgAWEKNyYIZQTgvT9KLFWmzBaDNEKEpOyH8RIfEg1wzUIppucd+7tS'
    'EzsN2SoFYQQyNQuhUK/bkaMdgwQyAkDqBEQAgLhsAAAgMG4csRAo/EgYuVGgH9927z61J0M40YfWZC+aCHAAvisWIsaIQ3zhB+xh'
    'MXfMTEzSS37gD+zBkZttEWBWzpQrVVUx8lDlh+QGAQAAwHU2wsBqN5KJEpe1KE68lOKpJb2zYncTXUc6xBVDoyCYcIjnCjvIEnY5'
    'EBBCDOUFCBLhXAaZAMpFuhQh1MWyzGBorJQRiVdYDBihdSBUmwKHYIDVrT1pmTtBA0YtFuEwAAgkQcVFFoFJM5LAuCbJcd8rjSBY'
    'QQesJmPM1ESSC6XFTMvJ0plWgmthADACxRNVcNDSuuBKis5Lo8tRufBtbjIfSyT2x7+iwBjsIDTI27JWFGWAz/WkQm8LAJEkJ4ih'
    'aFZBdgbAxhDVVZYcGBR2LQCeK6Z6jGmNC8eaen5yO8ayRfbFha8t9mB4sS1Cd1Vix6wqea1SFFcBAwCASaKSMNSQUFXBCa1HrTHY'
    'qFu16/GQ3XREPvkDNdrq6tnMKhhkykItoDLvQtASKMSyAOHEGBw6QsjAUkohmRItRWC3lumIuNHa1GLSu155lY5tv5G51coA7osE'
    'gJE0zAb2rpwLFShwMHqYIazWDczqt+ouFrPq6LaH0Jk2ZoKsTEiFQJgApSiIokpoZqBXZuIEXPUoMxtANZ1QaYUDlDFutwEAETS/'
    '5agR3ZgZtQe9emx2JEtdhwHGwPfCtKz2/VK/z1FJfM3nWu5aA24tI8A3CIEqBIAI/AgVkQB8AgJPZ2dTAADAJgUAAAAAAK02kyQI'
    'AAAAAQLvulH/Dv8F/wj+/xH7/wD+/wv/Cv8E/xX/Bv7+/w/y/xL4+P8J/wH/Af8A+Pf/Dv8B/xL/DP8H/wL/DP8I/xb/Bfn2/wr/'
    'DP8M/xf/G/n/Av8A/wHeO6a+ZGgHcKAeS37JwsUMcQBvqKfDB0s/gIhUV1GQs9gaI1cNuQ0R385VAAAAwGop6uhgMe2JNTOtgvGV'
    '07Fiq3LRRVRnixEb9wjCNjREAoXBhKGRDARKCRMYEBKhsR1hHUX1chiUKkLbiMayciIIpQAcAExgGxChEUnYMUCQAKmmwFpMgrDD'
    'wgSqxntBQFqSJSvCeIVWiophl0JqYJnFaJFdIAHDrN2CsSI7bhY0a2gCee2WIJSBZsYG4mVWk5q1pK5wDCEyCoywZHGVYIRk4MML'
    'AmGwkOn7+Z9oOuxfi0EEbYAtWYBAqzzXMXU4JKpjDGAAABDDxGK5YqE2yCACahqYY3M2s3HnTkcHAL47ZqllWBOoNx7ruWR3zFLJ'
    '0CbgB+q5+JFBLaUsA5BEWVvJlLbBNtOoSkzE3YlxDgwAAADqYKNjTaps1SAGRRD1ji+DoFZMFUtrw14FFTV6gh1G2FheVoiG6hgs'
    'wJYCGWRBzpMgqYpBiFCKxhgmigdAw6adTzaBXwCyQq0KBWADuhc2zIxSAssRWQLHtOKkiRDlyKqyEkMQJ2SsnLSDEAOJEoAyZZwk'
    'qwimB5IIP1kjmpDMtI8m0TUmE+HHaWcTMpCsEjKWBAAIs/0LlAPiEZIsALq7wABdG8N+VPVdS1hg48WQUj6CgwbGALb/yrJlIWIg'
    'g40lYbAFIkTXICoDKBR4sWwA3js2poRY8qfOD6o9eNJLNqYEXeon/oM9OLzZzM2A7TOrKs05RgWURIRCMQIDAIAmuGTTFmKptVjs'
    'myKSXZBgbfAGDjYJusa7Ro5Kcbfug7IloQhGAWWpmbJaWjXGCgfAKGgARkBQCOVApSMqUhTGRoqUYWjABUIYsAWsblaW0tJjBOOT'
    'lUDVAKoBuotQvZHaQPkcotUH3T2KsoWAGqHN3aEPsAsALaDICIsEJl2sEVJAOemcDKaAPi5AkHkYA3R30DDYQA7BklMVChtkAGUE'
    'rpQ7Q/U7YJsVLMko/6tbOdeMz9AGhYILBOyPsJggCr7jLUKXgC0DoFuergBUFgFggw34AA7EYQDeOzY6JmuH9MIbiXou6R1r45PF'
    'xQe+UM8mN5sWpH6Yk2VTHlVlMLIKAAAAALsoaksyvGFrssZ9xlAYdnZTpwYdrWJq9jpCWI6vkBWPgILdjiSUHDoYgaAb2IBZwoth'
    '8NY1liKCTyIfjaS0VmGHZE/mxyICGAILBZKRDDlWYBDGyqMw5q7yABHWitYl1RXjRYg99BJDztrWU2NN0oN7HC61uieDxXRCG1Cj'
    'UbM2yIXUgOmXRo0FGtN2jFhMhWJYVyya0F4CWAQGJMO8b6DgXaQGGnr1pZv8H0PTHUtgr6ElAWnLjRAhUjtJLMBaZGxskAAQcSwj'
    'AAAAFGMAZIGXFT48jnPJhU7KhW3BHpgEj/0cc+mHtmJbqCeTo2ySAADOSBhVaY7KmbsTQoihYQAAANAEN7K4TiXUaRxyQhMMIOkB'
    'tX5XsARTLGaI0lQUYYv6znp638F7gjTS04mjLUGnIxESIhGzlQBoJSNkIluEQjYuoLpDxpKJTQkBmM54ldq2MFKCZABBREAAZgBU'
    'GCHJI8KDAI2KMGqCpglYhoi2sA1QAyFN1FNielaCAnsRoQko2ZZkKAJAjFQmdNBMhrBgh6VwRcaAsVznFCE7csF2i1AiBNhTz8Ib'
    'AA6j1RUCaDEYADACADDuoo1y3SE8gHy2Y7lndOyC8RjfbYCJ6TMKAIGFItuqTUIxQL6lAACqADBwHjz2xsfWJP4S/ammno78jp13'
    'yeJQf+GfCvU8vNkUCbTYqpqjiq0sCZJCMWAAAIgShFivi2s7lDgaCTkrkuJarM59x7glqtwwyGIqFiMsEJUM3LQGSbKjsoQgTFdZ'
    'kjCGLkMpxEBoQJ2gEk5FkYigSESnddOiEMDgKXuRPBiCSIDBAuUgNBBI2NCAzbQdwOBGQdC2WegAsQRyZtIS4EJSa4EGC885hb2c'
    'WMjKBLBnLDokQ5CClMAYG9ZVkBQOakmDA4sdZIiNwXbo7ZCHwZnJuYuDnuzkPsWwcbl+o/6cWKvZNO0yzAIAAY5i2bLCSFggwDbA'
    'ExkAAAAAA2SeO2Y+ZuiHdOE/1NNwdyydSeqTdBVC7fFm0wzYYKsxahTLZPmoPRJABAAASFOK1OZTuxhO2pusoqhh9o9Nx9mDyCpa'
    'U7m00lnXy9SUQCJR0PQQSdRCJ4hKKRCqABCSghgASKEggl2IxDA05SCRAYlgRJZVFaZjg6NEMEILlWNTdgBihOOYSqJxCkkSCHDC'
    'wqUdCSv2gowdGkEpdsNgTYosBTZg2mx86HoRWE1MMgDGXrjlVqSyjE6p83gLyzKYFXBXJWRDgIzNboxpeMCQ3/Y4NnbcMih0ygwq'
    'YGQLKZZkVM+oquppBFRgHACBs6IAoEAGgNh4wyMEB1lbPxnI4AA+TDYmBZ9Y8QP1OAwma5miOvEg/EE9Di82YZspNdlUbAUeX4fw'
    'yAIAAACwBpFEJwy1W20OYrUIGK6SM8Zs1zGbamlhIYZFqE0uSRQxTVIEkgwIs4uyAUgOsQIBERALYQWEYQAgY0GPR7qIIcmZtkNy'
    'MJDLQi7KuQ8Bk+6DnYUtsa5351cfm8LLzBN2RCgYYSSBxsRJzTDAVQYkiIB0SCkCWcYACqyIKosiIndXaBIaTEvGcUxqkR3DapeC'
    'IAEAgQPjBBqFAeCd9B4cymWqSawYEQIwUiCHKGAXNcISAOMPONieMCsgvxBgrknll0DoyHHCqKoIiDEi+zHZPQ4KAL4rZibGzoOH'
    '6m2Wa8PeMXMx6Vwsqq9FWht5sO2cAIioqUYGc1SxVWyKdHTCpBYAAACgVlQtRpKD6TY4InXAq5/i2gGcLmFZMQNixyiBZIwdeI8l'
    'YWF1gAYEbiCxZUzgUQwgNAKZyGCVF8Bg7HZl7DAAgABj0kIEJgI/vUiKIzCx8hliuahgDWKqiVWlUIjAuQqiQAwoXWEsHLscoyEA'
    'MwjAg/Jyk4UQQyVOoDK0JWNhIjqkJthM2dyuLlsMjhoAKP981xjVhpmA1L2HHAbsMAoD6LHsxwQSClAY2DLWTjgg8J7QVA/2KqPt'
    'Zus3AID3GAAAFBjA1g6MQkOWtTeQbAKkAoiKiqo1qgIA3jt23ifXiU/8g3oq/o5j8hmYhA+8oZ5GHmzmRCICplqQa2KbVSmxiYdO'
    'VFqcvwAAAKB2QDTRwWpEdjMRIaua9sM9SvYrWugaUdNqtgUxQJIgcbisK71YxhaBBQImlEVykzeZIfNB7lkpMw4CUMmWo8HWjQGt'
    'UozKu57TYAT2sFqFmgjKYGAcIGCymAK8GBYtQbKCjYXawUy5BJYcMRdIuKkRTgOEBWUF8mWEJzvRTXYfyxhoADMA4OyCYcmujeQk'
    'kWfCCfogbaNXiAJWbCwHKJBCW1gRhAPZgABCYK8t2pBDawFjkDCuGVmZnhUHsGuqADnMW/sEAAAAYFEA3eF5UQNNB8kAOFwtEJ5L'
    'pj5l8IMHnlAPT3PHzPkMcQgvHLCb5C1llKeCCEWCjLCO4h5VLFOSPOXx8RcAAAAwanobcvIWuUxHTNOKt9asjfEIpEebbaiNWIvZ'
    'kgBBhaEFYQBIsbIQdmFn0EAZISAkEJEQwhBTNsgAAoMiCP43gUE2iAhkhDrlDGxCtMZLIOVgkwtJGgoXs3LO0vvjmJgBigZgMoo6'
    'NkAhSAQOEZLkQ66WSQLrAErSdjkgMFEGyCsEIVcS0A1QUiCoFQEggdM8lB6IRKEg003UmEgylo0tBciWsW+sQICAjkODBEjetwFA'
    '0AwtDXGQ757xnIr5CgAALoEUCeSd6eq5w2LbBMEihABeO0amxc6DT6E71kM9HakdE6bFzINPwW1LPY68pQi1yigrEuhZZxZUVY3R'
    'TEmqE6zZBQgAABjtapOoSuzNG/VUmD1j09o4lzrP1KySnNoMkWQBNxWX0MYBMgocIyYmsAcQRjQGwBgFhC6l3TAsJgRQzQuWYi9Y'
    'MFKIDS2MAAMsCGQZEBSE8kKvDS4AWyRmMYLcgWoNZlKAQChUko93BcopU76STkCgkRX2beOFZBG3mpIqr9ehUJuK1QZyLGqwYZpY'
    '4QiNDEZaTyILeo7ixcmJggzYWGHcco8MGJsuAt1L5hWtfWefcX+GZpEnAMC+BFiA5XgxgABJAAAAEJdBbdNaYRBbCtFTKzJi1Zg1'
    '60NfhgIIDgCeK8a0RfSJD8kb7CdxV8xojcfEp+KA/RReSMJadNVgi2WKh/KU4msQIQAAlCS8N5xsMmt2h4nZULSVZZq3ytZYjGE/'
    'g5HTYfRgadUUUzURGcJAgKoJbYWUDRITtgAQBCjoHI+RiA8pQvMK5BBk9pSHZZma9izC0JEAkBMRtlGHiN4gTAgAsFaVmKRklEes'
    '+ERNloKBctPtJUoJMEiYFcPK6mIyJNkJiBbpAWkdN7o6ry158s6XS98MBttxUQOthcQoNMJ2AtNoCCFnqLuLQ2CwwYusy5qBIdbE'
    '66/5gUnPLFTAARViI34AbAMIrN1ARuXt3gK8Dw6iUogJdrdtAgRgaNcUMgA+PJapxLZLWLGhnpUMj0UqyfoF0bFQTyMPJkcAUE+U'
    'kWmOqFOZzRWpKBomBgAAAEGwORpmk6O9sjpTS8GYbHKoS+6csyeqcSeyusIy2u2C1QkVItthAImquEVlVQu2EcUosGQswGARB5C1'
    'ns9EYIe7iE1aoYCJhNGhIA2AAECMjRRTmDEBMQFk2dOYhggMWBMcW70N6kJQyBhgbV2TkK6FAohaG7DQ1oq4GVK4HS1AAKkoZMGd'
    '2QqzhwVHi91YGMvErU18iaEpNVGYE7df1ioi6xQ3nqdUhGSEATBFihUAYn0IkVGirjzvZOifECrivWG89ZvfbQsBWGGkJ7R8AJ4r'
    'ljLG1OKFL9iXklwx0ymmJvGFr4V6LN5MEqAdrFXFnUcqNNh2EJmPvwAAAAAWb+SaY3zeajompJF4clBrOtNkGhZRu5iEZlbNRlUy'
    'alATwoShQ8a2kIA4NCGOCBpj0HSwEAAsGEAGIyQMhMYiAwUYZKFGCBmbhiEE9GUmaQyMwKwSliEWBlghbAy2tJZ3fs62jYfXZuNc'
    'hqSnpwMJBJ6uCDdBqZMyiumcZySEtgCrWZNiBpBWEJIXjVEsgdoG2zggqLQYgg09lzvL14VKMhjiMjZgbKGuAwEg0A4bAk8cB9iR'
    'ZEtIjmMsy92dsEQWZIUYwJLRB7df5cUAAAAA/ipGOmWsiQVfqI3EipEr2dQE0dea2shH4LRqkEWdJBDMzbgolWmLKqVKbGbkm5uZ'
    'wgAAAIAVw/rV1O9hnaCvZQnxrOccRBQbGGG62DYrh4oRmDSB4prqrNg2ESQRmChSsFy+b22TkiJBCUAmhiiQMbaCblmGZXGIOJJj'
    'pACkoBeRghQyz+Pndu5SQyY4ElbKwwAmUCTTxmtIg4SU8oSSeOtFNzYWjwBEKwbAjmuZpmDNFpj4AgBIgbFsb7pnhPAZUHhQillw'
    'OGBABF1AYfxuBEKWO/GQkLhACkMDoK4IS81MdmSVbdmK4BDv3RtELQAYVFD+fA0wjixsAUh7bGyzKQzC6+ORwA5by+oGUgojfjum'
    'LCUTBytuqKeR2zEVKYmJCzfU48hHBJUqRCESBJE1MtgqDe5iKkXyJIRMrgIAAMB0tIWUULVXZTGob5qamrSSF1FlRJp5nbZcJwxC'
    'DVlxsOOyFphwIRBaABMBQIIXygYHsrNJV7guo4AsJZIvuhCm+q5AY6XCMFiEAQzg8FEYJ70iAUwBgyGCEtOg0go2S4QH2db6CJmU'
    'ApmnCAhyjGzErEYBRhCvYGSDenUYJTKwlDAECETR2CxEY9IyLtFvlkCILUPWvm40sN4/7eUNfMM+N2M4cwLY1xmJJQYoVWBAiomM'
    'LTkkEIADW+paCgR4PwBeO8YihnZw6Twt2E28HVPpQzt46L2tqT0+mD4BQq5jrQxhG2xVJbbKlt/soBkDAACApDZkxtpoJNGfTnbb'
    'kHq7Y1uhJdfv03xhmFiLvYkoRtjRB2mMrDDxXggnIKolAWAhIBEisMMQwss8k0IaFqjQJrSKHoU2QOIQoBgEXUqatVEQg5DBhhJM'
    'gwLsLCeQoLjIKNV0LwKgXKQNRGYseyvdGo/qkLC5sAkUKt0T1RC4lh4V1nsT1UKnoRzVEqYAhS0Ps1YnLppOoxBjAeBQG9MAIyKA'
    'AGGP6XTD3VVjUlBQwEJZf6TCjtAtdiCwAQfBk5Bt0E7mqQUAwOrssWUoBZAEioUAAQJAKxhsAJpQtqKQ+Bo+OwYixeqSf+EN9TxS'
    'SwY6JcWhfsq+tuJ6LnkLVOpmpCwEiGVLaaQx0USHKJFQ/AUAAACaIDZb63rnon9bhZhm9kaS4aQZtZbs88AwRuRZQVUtLfG2YbA3'
    'BZKjbjXYIQwlSpR8tvGJQDaQEIGykMdrIEc+dMV0hbXA4BRgQIqQ4thg4slAGeINQIkRqlFKAVuzL8nGNdTYE2gxkSaxF0pcEpik'
    'OhskZumKKoDBZWITmhQ0wqGRkosHUw5BopxqN2EZTUUgAyaMc9H+X1fpqe5HyfKMG3tsVfaZkIwdscaa1qJngH44bsEs3ZaQicbm'
    'KfYHMaVgAQAAAB48NqVk0IOH4GminkaCx7KUDD6xKL4m6rF4IVc4IROjKo2qxGjgBfm4CgAAAGJRizhY7VEj8+OGRlER1MFiSw0F'
    'TKPFojK6so7JBVujyVwQLgosByBjC3DXMghME6oHywSWAQTgMWsjolBrgxxgNDUyhAIjC8UqCQxL4aVtcGAZaASAaNuQ4AHtehdI'
    'LGlbVqKEJMYiCBMgbsiBmBXAUJFnLLMAxlApe1hrArBFryQeKJvmaeBFN7JMRq8U6LgkSAH7C+TeDkxj5j1TL7dppoE2XhEbBbPw'
    'MwZYdfaIllIe+CCkuysYgEdBJ2ib2PEPFGOvwsjNqwUA/jtmrsTEwyV6O9RyzbRXLLQPfsgv0RdpzeRG2oBpJWdIFNcGW1yrQuXN'
    'bVIoBgAAACXBVMchq2NlNroxQ5SAUIsSzEYHQ8ViNQSLVcISIySaJbtAseIbHhRg4whNGAAmbYHchhGhuHbJLzMEJZKXW5hRACkA'
    'B4KUGRo6mGbTDea7uh4UXQ7aRqwgWWLwDIoBaWykMEIZQn2pTLzvjr4YI5JwC6BEy0DG0xUKzFCigJpA1uBVACZHAI0gxICMMAKi'
    'Z3PYQs4mry/Mnswj6Bg5xDIKglC4t0UckEUtDM0kqGzy15eRskfhxk62JEAC0UWABXu0FwAAAIgAAADYigQAbUFgGUmS5LcA/js2'
    'okb6xANvqKeS4bGRNSIWF36UqOfiEvSYmW2yOafMBEmQinMVAAAARDFIjttDrdimataKdAyR0WPNMJUxLMw8s80iIBLGbFoCT7Ec'
    'bBf1DBAnJEwcWkYAqKA1WMPshkBxux4KimW1hgFEqKiATVgNZO7DTBAynRRVeknBJIkq1LCMYkwIMCHjIsMVAgzVEbJSOfagOPAa'
    '2JpqV4owrrYCQJWJCDDUCakb70xNERgJzEyci7XWMNgRpq4JwPaHdrPkSk9bUR587l2hV+pyzMBj0TxfvETF/j4iJaqF0Dz6fEAo'
    'A95JINvh7bYiAAAAECqCZmQWsUkS2+usvhsDAF4bxqzH+BIfoqet2H6W3Iopa1Fdwofsx1a1B0duuQnYTSZ3pSZbxSRRIqGoLkAA'
    'ALAYOWitQVWsUaxusRrqg6b1RHGYt2lDrhRjgz1h7KAI3HVDEKxCauPxUIiNxvo6YNRgjBaDCHoBY2EM2BhjFssjYgLBaoCsk5sm'
    'oREsLyqlkKiRLKzU0qWVhPSj6w0BQAzABA6RCAQE41gaqEgNHVc2M4ATS4RkxoBxZieAZL2jdvURWMk9GSTjwBKaBTQ2eUh13wtD'
    'a6q6/bMxlg22DFrk2DCTlMKczHfEf7Ix7sgeArDkDSpYrRojmzjh1UEHELYsyfGgY22qKIIiAgAEwAEePNYiRrSLFxoe6mFkeOxk'
    'DO3gpasF7MvIxabpGcWOxI5iIolBimoQAAAADLULNjdSMZPsicVZVFRbTSuW2dhtWGCGYSdodtGY3iPV0BN6MdgaSYESJCNCQoRx'
    'JzGiY0ESQIkEHpkFBEgwwnsnMCYwYl3sgLWFUdvCgiAMA1a159jdpdqKjpC2VAWUCcoZxZVE6YmHHanNRhrnULLJgjEr3XYMQwlb'
    'XZlrQ3swPWJN0SSuZhgpVnsQgHJE2FjtVpNIZzSelfSh0hsN5+I/22P92ajH7Vf3BvaZjR6NM7yYsC7xknQwMoF3siXhdWfua2O0'
    'ubcb30jSR/7QP8LCGAC+O6amJbVJXnFbxR6U7I6ZrjXVklfZsaWeR265OQNMn8myVVWp2EBaqSwGAACASmx1ugGTBDOeXayGksmG'
    'LarlWs3epDjUtkWjgVm4vEREm0wYmG6oOQmPmzMQ2KisQIiwvz7oBQ4oAoXCErg8i9DaICQAaCwbBSY9gQ24kQA1bpSBCwBiGEEl'
    'evJoERgBCe1uDK6FBTIZWOxk7IAxGtsx8WLW0HZvNEpcL0GdDGjARJ004FVgQJ69r1fv4cIggQHmV844hz/icK31iv3OPiChODYG'
    'I0NXDPWCU2RyIZpxICwsAYoIYYwRt21khNU1JmzkaANNfqQMAL4rhm6sQ1+QPK1SzyW5Y6DH5G2C4GtLPZs85Oa0ESDitEJE2KpS'
    '1RyVggZCWgAAAABiMTXybIXdMpW912019gyq2Tj6syKGW4yyMCgR1AgQRCZQyBZGvdJr2Ys77sEgSUi4FckiMIDBKiwiIRzO2jZg'
    'K1AVYINNBksSbi7QSSEJrQw4hjICaTUwlGiaTi2CHg+dLFkro9oiUkgAGDCQvVHXYiDMXZoebeEaqjKiNZ4wB8CQEAJNAkATV5HV'
    'AE1DpGBwrZCbbYQc3A/3sfHyO6RrXRHyN6+s365Z/TYBTze17I/5gyjR479PFXApp7qMJNsKO8IB7gPeO6amF1lb8qX4Oh1BPRl7'
    'x8ylYqhDXvFVTa14y00DzLLlqpozhk06c8u3AAAAALCYFlMckjAMR7uBMwbFlEqs1l5OE+2GxZTEFIzRQr6YksMpFMSImiWTsdNC'
    'YYCRkYTAMlDEQyAIW0aoBC3AsNIGGYNhWQWLWECAoSEXhKX2Ag3YAKawGFSyAiChPO3MWkHsie+W7+MwIlgKqoYuQAUGQGU86T3h'
    'FH24WGHBSqpYTIhJyKdHB4w1C8xCgwoZNHIvg6QwGEUQPuExtt0hjtObml1QIQAFMQEM2FgQB0UVGoQNQnKkGMwtvqUFIQDHAxts'
    'AAzZxjBXAhDEJcGtkn9sgRiqhvBiyXItI3eUA147BqJFzomX7O1JUT0eqR0j2SLnxAtf+9Tj4TuVQi1EJLDTM4uuUXlWNTUElLSA'
    'AAAAQHyzabBGVJMjOSYCNZs64zptTYzj0OGK4OrGhGkdNI1XsrN3soJWiJAhxAuAAUwIVqhVT3dEcpEIBqsiHVkUttRToJHBEQye'
    'BdrEIRQii4SOzUiZIgGGGlas2xksXUzb3ld5hllXm6ZdZXcB2GgsIg7YQnDjLE0owl5ArrYXgAyEI5uGGgulIXQeJBqS7mStMGi6'
    'lkCXAggLnQkBkdTJ1+rXtK9/XsYJ1FWf1H7yZ6WJ88bhmJSAwJKNJUfUH8jpmisXbEwoupK6+zEAZAB+O6YmJfnBKnojrkcluWPo'
    'W1JM9PixKq1Hk48k1EZkFhWSCDLNEMoUY9YotqqShHTMOwAAAABi1UF9d2yKkpeXlIpzeEF2kw6dXaxbHYRbjBjeRqbouXAMEDoS'
    'YCAs4k1oQgMKYBcM2YMNZrLiSlSUgcISAqIOAivsN4CBwVBVyikCkhjQWEGcMQaRgHCcwl7e/PmcJyJggLXllTUjMSxiiaoBNAVA'
    'N7KDBPCAAlIoY4IhooXJsGygCV0FjRC5UpYhE2HS0jBrCsduRSLh8qr/Fj27+FYmDkxsWbsxPWu8oVJgA45awr4+ADCG1xGwAbEC'
    'AAAijqybjm0kRGTkjrlqeEj1apTtA46RHGOIvZqqIqJ+O6auxsSSPmRPa+qJMXcsXEoSk/JSfc3Uo5IPidqIFDUxSiBGKmoi5IkV'
    'qKqabLGcEBFCMj8MAAAAYjvGq22qeiNZjbRMH1s/0+3qC4ZWo9DF46pqUBUWSxg6hJ7yEoAUxjhBkJTTEpI6wDiENGCMFWcr1zAI'
    'IgBABrHIMF4AQKslQkAWCBYkQEzoBgPqsAoEqi6sWYEitgh2xoUAh+eEz6RhUCAMARRBpsvBLGYGZVNeaRejuNzYpL0RsUshAAEB'
    'rgaOQWVbJBc7wAhJytIl1HmIEwIEWAuCKiLL5+ry8nTH2Z1t97SAYWB4AgEA2LFsw2oFhKE3ScaBhff7JBlMFwSUTPai1oaiCgDe'
    'O8apZZgT8LSmnpj8klmqGdoBvC3UM5GLSUI/olSjKnEk3MSt5yoAAACkYorR1GQx7XVt8JimC5Kze/2MGqxaSWyn2y40W8bA1cgh'
    'Im5gYZSKgjk6h/qQuK0eumCQscVU6BAhJxhgBMF4i1sTWLLUCcII4RPWe1YCMArBQwESqakFqdAC22uxBF2zSiIAGZggkNIF3AtN'
    'AhDlMMlaIsANdIgFLKkhwZBJTNWiAVumMAkgVFTSTP1JUQJShSIQqGNsdfxcD3qd+iqDdQbRhaD3MDLCRsIKRHUvdgn+DQCnAKDW'
    'W4sMZJOPChBbemEaWmHtRxVgY6TOLbzHUgRMkHyrwvMGIQAA/huWusbExIob6vlIr1ialBQTK55QD09uJu2CSbbM5BpVuUQ7rdQG'
    'AAAAgENJJGF0Z6yamBgT8YiZU6tbTIeYY3MClmanwigdhQmKBFIbEnRBwRaQwnJIWpIEBY1F14lABJykFImKFBCSBqsVIDJVYAgJ'
    'AIgbqFgCLATWUGQjiAyQUIRmAUs7l0ySOEB2k0nORDipxdJQ9QJF4YWABjwhzjFhuBaZIsMMVUCALFaBJeNcEsYaATsgwkoBDgHc'
    'kgWBBDBwcIQb1/UIYxkR2zYCaLgBLIzRNxFmHCKMWjo26N7KFBBgQ2NmzEdGFjaiG9iIKSqihrXF7pCfbyCDJYzjrQB+OxY6xrSD'
    'D52vIkE9Kc0laxNjamJV/SnCHih5C1Rqu8wyEmwbc1ZOc3KaTODx5KNFAAAAAHRT0bZfNnaHDsJhwt5Vc6+xNAVXjHJMvKkPOtHq'
    'K5h2qmn6W5YmYN/BNB2E11o1gBCgDjEFogAhQwUYZCEcyiEimhHIiNgC02pUUhIVlkBMupYymQnAxBMxizBVZfr2FgItmOXndWHa'
    'EjaC577jcAHZTrqCZE/EjKtdGUh2Bj6Pp1Duts0ESQVk2lhkfAk2DFzZPYG00ZKfaDmSooArJIeiDfAZj02aCDMMBHhjfuoViwZm'
    '4PlCL3jAXgKQDZZMGHErIwAy5CEqLLLZtRfFssOAQLZMJAD+K2a6ResQPmRvq9gDpcFjYUqoh0v0tko9mS5hwq6jKiW2quTrBPk2'
    'DAAAAOJFq62zQzUgYlcZJM/QsmXbsMw3s23VikkGTWGjbhULc8AkqAw6E1jjsTEEuENkUwCASAmHKLRoQYECwGjAWY4oA8IEASGY'
    'GiFXp8CQdIVYUeLYDjIMG0oJPV81YakgHGTA4JLCC211ySWAnhGTg6N0NmBEiNYGq6BIrBwWk2KdRgYgjgTkqmSWGJHqlQJPu2QD'
    'NUWGYNtCGig0CwBNbLuFQMYy8Cw9G2HZMkG4eSkjUD8plPQK2qtUJQPwGgAA2x1FJADEvES2F4Zm/fLF7fulYwBJbkM7auv+K75L'
    '1tKHOPiQHTO1kV6y0T7oxAsH7Ca5mbRg9diKHanYqpKgM8zZIAAAAHiLIcZcWktQSamqAF41VjXW6vu55uumkQsLm1FGGCpquph9'
    '0EHjAgk7hNiSAmGwBEPYOEQ0GcZDyECcfJesIRQoaCF5QYEJcXwADA6yStCrcYYSFjaibYoiLqU8ohRrum28OAfCAYRn8hSCt17z'
    'ICo7fFlhDUcOebr6qApqpCyiTgaA1YC7hFyGZkUyQApAw0oClR48QyRhQIZwuRbahPayxo7jfn09N+RJhLbRLQFr3EvIe0EhOAgk'
    'Id1y4x4A5pVhNFZwATBYRh9JoQl7YxzZAQAAQgjbnbiwHe71f2pvCSIEYQgYFAaRvRKeO2aixsbiEmyzqB5NcsmU1ZhYrIJjph5L'
    'XgI1ZSBl2jKnqmokJgQDyTsAAACA2Rlvo9No0YprMBEGq2PoemcftowKgXzT0sY0La0CGBAXOKjNJkwsMYoKsIyxMDsQUoAzhNva'
    '18TabQgsZklJMQ7R0mJEwNoY0cakSURPoGWhVRRrsnROIowsgYIoIBuyJEae0IvcDCFOuzs2NNWiCpa7YWkWEQ9EAhSqRAoA9TDQ'
    'CFMUMFpEz4D3gwmx9Q5AiFxLn2T+ppiJU3XxQAf0f78Uy92p1j146RBgwcz5Kpgo2XHOSVISgCQFiAgRD2RLAIAKkqL7x1AdZWHo'
    'LoLIUkXYsVZ7AX47hqxG1CF94qhQz0RryZiVUJPwUt1gD5i8E+qLCO0SoDXWYmOYmlV0VMnsCgAAAODFSEJir/68dmMHIzUNI5Yg'
    'pj2eehOxFJNsyIKA4fJ0GK7YoUxFSWCRcoQsIVIAFgqDtE+u9EpqIgkQICEhjANQgBRMdDppWOp6JFC/dFvtFKeUjmNrbXE7QRmQ'
    'N1HLEMQn1ZSzcvDjmgAE4LhaLYKKkUA4AZGyITsXQXabSgAnIRgQKAZIhSCPEYGRjXVMXv+kap/kURyOjzeWVN+qxPTY4dlb1yih'
    'rvnyce2ALMuhd3F3kQmivs1+xgYAUFFBdJdB5I72hmwtAN4rprElaxMXnmAPSoLHItakObESf3BsDx4fzJAERIgzRJBbDFtNtlIl'
    'SdDRAmAAAKg5CDp2aDBScySvNBlYzWp/CC83NbiomZNU1A6rhmEYIZYUIVUGlQICNDa2CitoVFV8AbBkQhQWiFgmVtEEkKQLakAu'
    'UzJhgMEwbqzYueMGlhHARDviouhOTeSQaxALabBlsWIMlpIEyEnkGWCl24ViXNgGfKMg5TmLcmRI7AlmqFaMaQAEiBnlUFmLq9QN'
    'uV4I6ZkPoYAbjnjNBY9jAvktmOu8V/vr4/txD2UblmtUAJabTmABxJIMOLRkA2Aky4iooQtoAP5L1rrG1BI/8IZ6Kt6SpY7Jdakf'
    'sjfUw+FbhJyaCORkG8QGW7Ep5WIYVsLXEj4KAwAAgA4D8cxE7DG0Kh/PxVcj/ePG0XTZQKPFkFhJsti7NqmahqXTKAwadYkYgcBG'
    'obEKFBno2BEAVQuK3NvLsAaE2BAgIVsZ2hbt6SSDjYvvNBDLNRjXaG+5uYwTAcJ04zgYJtgMyoxuhdngremSk4o68Sic3L3GnjKO'
    'Rt0hT1XKWJeTwP808YKoygN5BYG4oWAaeo6hHciC1RagzSUaSdh8mCpPRK46lYTbMYAwQop0AcmIMIIF2E1sh7VFqQp5rTh8AwCS'
    'emErdKS1zze8NIB0uQjQLbdI6nzeKxYlZYyLRfS2UE9Md8WsxVzExYIv1JOSjwiZRSUjYxKQKWPGBylsxV3FSYllRXkB5UfrAgAA'
    'AJK1YMTxNtLVUpHeHL9WuR0cNKyly+pOvtpAODvt9fQ9sNOQFiFCDjDrCjhcRYAliTEz/B1oBtomtFERW2SMHSM1ikMZQsGQEK+K'
    'TQoBndTqcmFASclk5aJvFO01WLEMDswAAgY8A8ZRgygewpAmMxnEjNaxkWM8dI/J0hs9eYGunmhohHBaSFES3ugeBxiDCGv/Msyy'
    'ukEwwgbJsBgw2WEuQwhTMXuQrh209J+BeMDCIsYAPE8ZgGG0ISKoqCiGwAcBQfQhGxU5qChLBRRRef4zVQHeK2amJMUFwbamdqRX'
    'zFxN7hOwranHJzcbOSA22YodiWVZtrTla+fkL2AAAJBqJo6rFhveMUmypN5t3TC03llGrxW1WjXskxqVh2EhEigbEXf7EfRhSFDK'
    'NVyXSNKypjAQCgVEGAtkfrsaaRTjxFaIAYsV6bFIaiAoBmrAYEs2DosyA6EMAi28dw+p0Id8wUocxiAJmgzNPHwlxUTdjjAAUG3B'
    'pmi1oUmrcIBSpyRXxsKMbIBRBJQHVyxw3FfWShYGZBl/dQBRrUhNraYVgECBpBC61sj2aj7EE8epDSFscxsAkgAABDsFAFnbzghA'
    '7U6ykGHnaIAtyaFFG3oXAgDSXklYsgBAjkLJAAqeK8YxFZs6ILst1Iq3YxR7hrogeZuxB6aflHK6kFQmE4Sk1apaO23FpqpiWY7U'
    'nG3uMQAAADSbdT2fU/BOz/g1JWnM+5a+ztbmK8aQSa3aTY4WIcUrUIviCqKhwHGT8RMTYSHklBQCDYFU8t10r+stzChc2yBUKJZU'
    'QjLOvIfkaFxwKNyODMgATDKySKLGiF6boAZsLIqh3OQFkiuLKNZgN4ZKAHoBpTK0op3xStJQQC0xNgFTBBoAJ/EwCDiM8qRaAwuA'
    'GyOAzhRVdKY5xkFdGWQFyJa6GIswDNTbci+LDeMuAEYfGcQTYLB772xhgeX7swAAEPIAQAoWGyzLkh5xrPBXkY4CyYBlLAsrLgAo'
    '6ZoVNUUB0p47xnrK0BdkT/uCejZ5HQNYktViaUZr6mn4krh5oWRikj4nW+wclUruOfnbRwAIAABgGmw8TPMl9nwXSP5a6+Gc7MVy'
    'bEvDDKqPQIxYiq3WIlCIh466bQHWbCxeoD2m3znETNIUXkMHqfJIBW5dCilEhBGANMIyClSDUpYXs1jGLHJrhBRcADSKwUpQnZ5t'
    '7e7uu9lmE27td8LivHjm6MmwI9DCAxsQ0C27ap2VLiPQomXtnjRhOCxNV6POCJNmFhvoMStdLLU4wgMML7QpAFZbWEL+qrZpQykk'
    'HABgWTiwtWI5RuymMYQWqLcAsJHcaXxj3w3IksFGyHoXAACrBABCADK+xRgAHRdVUdDxFfMcUwwAAAAfr9nQAH47ZiIlxSS88Af1'
    'XIwdQ5qS6RIf+Af2oOQtI908tJkgAlYaxZ3TrFQlhUr4xAAAAGBjCrwgV8bJOnhnELFajTaxPtBzjJAj3cB9GA160IqGEBAEgYJC'
    'GMB4dStQYELH4FCmsHCOTd10RgCKGigcW9lYQCi3FUSEJIxtS4S2oIUxgNlHXnnn2nYApYFlnrdQLG1GQbrD1mCkBACvGNAQx2kQ'
    '0WAZGkkAvlygjrwUBBI0qBfSC1SDBOmZIlcTAVAA0IMEgQQurarvZaSKqBy2EYAsd+z+v30EgBGCOFBM5zqzP4YwwldJ5pzJqPkQ'
    'gOzQtgE1kVgCfhAMAH4rlsIk6SFeeEI9PakdC+pi9RIWvKGelLxlMJ1KWSMlbDJHVY0qtoitthkDAABAXBap/OL3KSzbjH5RrQJh'
    'dzSc5Gza41qKRKwwDHBQPYsoQ6xrugPhChLBujELD1h0UgLwEIc4xILCI0E6AlqhQlWgWMESgibMCII4wGO5DBhilZDIcGRAiC4K'
    'FeFIEUiaikwiwJdUNCZmdYyAULQlAADEyMYFwWgAgwBBDMYYWJBlH/bhODeQHAxAzIDxhBAhAVXQDdgCCMGriu9tBo4B0k00TInj'
    'IIwIJONtdLuorX3WVtpQjFzWiRSAbn8DAOBRZ4QWJMnhK4WWDehJaLdzGPoAfivGJiWvQ1rwVKGentSOoYnJ28GCp1iHenz8EEyX'
    'OUkRAHJE1EYVc5BRlZtsqa3mBgEAAEBt0FQnZ7Vyl26reWpuFV3tY7ASdjISQOzAgVrCPcZEohNVIEyIbbAjGGSgjRCYUCE8U892'
    'XueQDHQdVSu1jaVQYAzIAVatQLqMkEi6C0ggJHYBXlWRNY5g1BCzVmSqY5GYhcTTChtQIAFWpxJqaGPBMqTBthIyzXVLMklJ5kKs'
    'TUxRJax2wRCBwsExtGmEBPKC/TpuW5Fu/jDTMgyV7a4ZrQw21NmOCIyELfLOQs5KHtlqSgTm4ECsQoBlWxYgd72574ZWBwMgQgEA'
    'nkuGooR+8MBXNfVcskuGsoY2ceFHhXo+crMJMJlm4h7sGJVKEtNKbQAAAABqGmJUpbLW3EYRwVTVLKnF0tRLSDQrycgEiqUYFdNL'
    'EKAOSI0tE1WMMkYIUxUaUfJZkGBCTRTYgI3aBBACNkEXINxsDBlggyRsrxRAE1abERpCuxjIAXB1llSolwVix8eZgTs22A8BZJAi'
    'QjFiIBc0YbWElW0tMKhgaCQFZAlMJqtBY8PCe3zYRYIiYQMDXSaQQwuB9I0MTZR1JMeEZkOoSAEgbGGAF9M7Y4QlG+G4pOgPuQcp'
    'r0EbOdeyHREONwkAETXHsVhRFT0t1jlZWOYG37JvDE9nZ1MAAMDiBQAAAAAArTaTJAkAAADJs0QTTfvo/wr/A/8J/wH/BP8R/wD2'
    '/wD/C/8D7/8Q/wXw+/8V/wv/BPL/FP8H/wT98/8L/wT/Af8M/Pf/CP8R+frv9vLy/wf/Ef8A/xn/CP8M3jtmribFxIob6qnYO8am'
    'JfUJsqc19WxysWnCVmmOVMWwwdka+DAAAAAYYoBgt6raq2yrWxqDO6YxhsUYhoEFnYqPYYqFaYUWyDMK5QYRb1W+JTOKHGUKiGVS'
    'EAikCgAIiCxsQErHEQHKuyEYurIWAlvdwOB+ATYCFEZABoCpAiiarMhADakKO9NJOVSzbTw2PPEoRTdDnup0jqQ2JogJKGSXwMoo'
    'XaqgWQuVwdFOET6qcvSUDPgLXniUARPLgAHkaTIlzWFciVmSbvZcBBi6oSQA4kaSFMqiFdZOMgKQnRemgfBThwYv41V9vqxoJeup'
    '8sQOgBUBrHgfCAA+OyZoi86Dh+aGen5SS4asRtTEA0+wByPvFClrJVHJBKJl5pBTpUqlEgmFAQAAoNGbJCdrts69B6yqlRo6VyM7'
    'O93UKBnQKwZhpIWg2zYEETQIyTi0hRkCZCB2AQAFbce4VOF8Q1PH4FBQIVhuZkdo2XhKFjiFUJADaNiJvUAkhZRgMOM1nSEjVhCy'
    'DVZrWQCigh6R7JokPVBIOEAARspAJWsRMEJK1EGDx4FPgJqDbMcJWA1TxnIgEBaBeUbbdlCrDjD79Bf3nzln3GC3bMSBBvxKH6ZN'
    'EkerEv31GvgzgLAQu27oCsEBPitGumSsg0vyY0Q9G2PFSKdiowcPydtEPZm8Q1DOkEnWJ6A/uydIVOWqmJRijPiqpXoMAAAA3jiI'
    'gxtjVSeluJ9g1sww+ODsxhJrDmBXb5Ls2szULDS4TdsRGiHJkUyAA6csgDJCGIs4CrCFU1YgGcNSMjYAZYMsh2W3LGxoDWtyj8Er'
    'dgc0NBkAXckAVSG4ah01AG2RYYBgVnIkjOXUKoDCYF0SMYJpBhtSMUlj/ZAukkbySmgkgRWMWgjLuLuGRkD1i4iqpkAjGGMkG8eY'
    '9MumrwiGmUFGcQAc4g5AQGyBgVAgCykSgBDcAACB4DdvAQXgRmAAABGa3Q77NvdPEgDojiq7MNxmA946xtDHiINP/DHXY8nsmIkY'
    'KyfpA39gD0zehMjTM1FJQKQ5qtg8mJQJSmLknhgQAADQfVeV42S77OUGLCVuYk3NxmHTkmyJu6I270eDppgt2AgiYSNMIe0lEGhR'
    'mKgcIMkUuAGUISwYADlghC2CjEkEBAAg5KADK8SgVUUYzDhXpiafpLgAQADLUEgpQMtIoBmTLKpsvGAXRmUZaLesWRd6nVhWASVD'
    'BJYJxikWKkKAARpiGQZhLnblOCYcMk6YpVd1nWtkARJAAblvAOYunCMyBhGABcPpenZ9VVmLEKAFwNi9P2gmIlwpALcAIAaBJWuR'
    'wDIgAf6OggBZwt1d4ASgAX4rpjpF1sRL8Af2oOR2jGWKaIsH6Z/1XE8jb0GoFTKDhAm2qlGzElOibctfqgUAAAAIIbXyy7ipuSJl'
    'LAJGLFnq9WSdE6trYaXMPWBjNQ+zkyYSoJBECCECqcIgRbftQivYtlmzZaXHjoDYSVMVQyUQCYlQQDi5iwAYegDLUYgR4AmFWkhM'
    'kqkKqB5UXRgDsOgaNyG3MmsmWIyT+LRTAJFiiC0JWCcKAyiyjCoBsqhZQMRF2mhuAVZ5Z/PaDiuvCoOIIc6MSDH2OMHIsgigZy+/'
    'n4hAi3URAEJ+QLIcCcFIJrCC8fAMdyyCUKCwwSJaGLAjAACLgEWAHQZCbvQjSYAxsrB4ETpJB947lrFl1IkXnlDPI71jmWryWOIL'
    'b6jnkTcporYkyxZgg61iih1VLCuPxwsoHwAGAACMqE1bso/Obfwb9rWaip38nlqzD9GQZ5NYmPZWUlHwMiSpGxgmmECpxbKxZGxi'
    'jBFTGpKgRuCSaiwRGbJOKsQKFrCbwUIgLEyForBEJtk9d+aS4ISywAxL6Q02WreRCgoMmM6oqKADV2QEZoiFjLMjSMDgdDbEZA9B'
    'p6usHOdqGLGqK0EIQeeoo8YoPPbVzK+oIU7LANh295fmx1VY1SG0rhWnSc+xcQPCbKY780pSkzshGsgPkBXAArBARFIsyxXjW7HH'
    'HQbdafzhk/1tQADeO3bOZYhL+NR5mqmN9I61d0l+8Yk31I7cSBuwPUzuyrnYYpI8vnXwoRgAAADEZie1We0W1JZgM3Azqao4TJoi'
    't0q0eyt2jFAQdgTKoFGogJiSjUQIzL8RgCX0CoKgA9QAAMvIEoKhkRQVkUBWFCUQKJINuCxHvRiACWkDMLCABTXVD1sHgRZr1Uis'
    'Vhggm3VwqyG02yh/JQCQLDYgYYHxwoDkMWCxegGWBSx4N+der4mshUFgYYTXuCcTgMuUz3AReppgQD9qVxxAR8ZELUFXVr7ISLVU'
    'RYzRloJiFgGyhAAUBl0AkOwIAwAAQAYJIBzHaE8cA0T2ul8ZQGEQ6HZgWw0AfkxOrUVq4yHbZur58ZhcUo3wxofObaKeDx/oE6SA'
    'OL0sCts6OFVVxRZR4uwbBAAAALGoiIM0WpzderwRT+POQfztNtvDWVYciywSZSVtqU6s2CRylBhpxstE3S9hCWkAEyoO6SDCc28S'
    'mZykM4JxhZshBMI2ZZsB2hqwQQQSQolgeUKSgdiYMeRK2U2PWCbitjAis1RFxyr2iBorSFM4VGMhmFLZs6IwsUhUYIFbJlMQCDkt'
    'JVOuNRg1QzPQPZGcstONWKEDmLZtjGGlazT8kCM1RM8SIh/Z2C19pv39XJJ+9cr3RciBEI+YkQ1ADhRK7oQCy3YXQEJIgASA7bhM'
    'UxFkTyqadUfUVPzHun+DLQHeG5axxNTEh6jYUg9PfsU6lZg4+MC0ph5GbiZtgAixFVrV5CSmCC9IamAAAABQ1DQdR4071IzBZjGC'
    '4GwQHy8ju1PEsmMmtZS2uyTzyFQM3DLaksZuCgVeziWMcWAMINCEIuUwxNhL3TwpoCyFAZCKEwROMBKhwEiUg1RDGhFCCiNB2iBM'
    '0SIMDBBxCOMeRDFdndJc+iqKMvMUcWYpAIcoQYY2lkNDJn0oL8daJWuClCTXijIDDJOBhWiaCLAERgFY9MQJ6WbG2XkgJ0xekxkw'
    'MwJ7d+nLobcTTBP5GeAvSLhxCETG2IIIKQAJgwgtHLVoGuQgjgFEaC+6YvGMqgPeS6auJrWDVWi3NfVUElxmscW0iVUqb1vq2eTB'
    'JAEQWYkMrKMS11JVsaq82QIAAAAI3mJYsath2O0WWy3TJGno2rrvghULsEmzSQ1DTSEDiMIwdIwQtroyIDASxRA6TNuAhRcZKxMZ'
    'AYiWVwUMiTAEoAXJoQufOhUieb1O1Kp7vLQWMYwRgYBUp5ynzmexd2w1IYU9jVerCDDQDQNTZRthCgK6gfYgJugBgKQoGEJ7zVzS'
    'Aaw0XlSAiBXJxREEQkZI8lGdpM25o/6VdFzZtajpJoXzawuRqgb5OWYKq44sEBjvywqDQKF2GLDt4JZAWOBgJ7AUWgHeS6ayhz7x'
    'kBxl7IHJbpnpFhuNC2+wRxRvJgkwPdacJndFLFPKI/YLAAAAAHWpR4urI3W101cHGIiiuBmq2TB6L52QinU2sbGTEfagkihC4ZIE'
    'RqkgLduMYlEIPFQCUWRogiJAgMFlZI5Gak9lsZXpMXawk1YmDiJaubRwk5Ma3CyOAJZ2kkdgL2vmrJRFCoKpcdzucXYyBEMX6sLC'
    'aiElkzI28ayQAjI1Lth4wkTa2UO6bJJ6GVxrFsSmGIoKtFoCSZA9Qi1b3/6PmqrYnjbNVZ1xSM2Y8MoPwxTNwjwjyboFFNr7stzY'
    'iIoosiL7JCc7IKpypWrI2czy1inBYBy+O8Z+jOmLD8m2pp5NfsnCt9g+8cKwUE8mN5MErGCLqWIqpqqILY9H6xsEAAAAHzTZmBol'
    'N9WsWhvwBq52JV5m0qZRjVpVxSV/ZIwUK6NRBEaaUTQ2FggcGisD2jJgk91PJQhJEhkFGDSUI0aAQqwWVghggdASAWAPhIhMpOz6'
    'Mz552bkoy6yZWEYSi4SCCVZJvUgTO2N6FKUiZW6GMzMC4zQBCDVgh+WBBHBRxLGNgcnoGpLYtuMBQ2McARbYroIQbAkR9+OrmI4m'
    'AzRmKEfzkLoYgw1GeLPvnw+AZfK6BhIL4C08rZWz5e8S0JuaqmKqojsgPWuv7pb8sCQApmpW1cyIcfNJAAAAAH47pqYmq0m61O7g'
    'ZA+O5I6ZSbF68MAT6rHkQ1CTEpWUAShPRYGYVVXF5kqSNiJ8NK4CAACAGNf0G+litYsYtFnNok9NBbXWxGRnbdHQSSdebrCjkUAI'
    'sTxYNkGIACwDBCq82JIAsAGAWDGACsA4cAiKBWBnSIwJkAMMlgAzC0tgGdHCAmAVGgNuV+TNq+iZepuFAAEYJwISLANYlsFRLERC'
    'AUCGIgw6DcBYNimFyNCZIHk8MkKhIKDo0IDTQk7caEq5T9k6ibRvBSlEs8NVCQSAA5DBXbMoaRZgyygCq7Mp76IEVC2w5FnZRUeO'
    'dyyjDoDKzKIAqH1GpnVETCt7t4kCAL47prpm6Av4gv0s6R0zUzPUAt5gP0teoCJTiAxbVU5sShUTlGdkg4ABAACLMc8aq8FHUbFq'
    'Dom05mdvOZBtDBXVkYPbyyjERVQBEyh04KjtXQJWGDgUhACNw8QAALKBtWgALQiDbIlIzEKMwmCMAdtaGm99sO0yIBFWUKEDjREy'
    'DqIufLZMs4oyrkC0bRthJFsYEU9IJnJ/BV4ETLaGEGhLyMQCNw0WFQItoNV2FAxKewDwGrNiVdUEH3E6YVQm9q4DYHpm8neqRsPf'
    'XkyUDOkDsZSXRLM57n8GgVgAACof4gXa1+j/uWrjURkDNgANfjuGOtWLOoAD9cR4S4YmZlMXcEM9AfkQoSZLqSwgyQjRmg7BGQOj'
    '2DSr2BSiQMhGaxAAAABSeyXtuXgvJsTShsTeZfgvJUfQJEkQYRk3VQEfhoh4qFzEqLBh19GEjUNsgAqNANoghziQaA9xKAEAkRxh'
    'CQhLkUCA9O2wKpSBISyGykpn1BA3s5rkFsUyJNNPkCvbzm5lBhEwCzCAjQYRBMywqhtJ0OvEQJPUCMBN0MyYofBLZAm8jdTrjRwK'
    'UM6I0kwDGKDDyhtunoN/E7tRBhTAIRJgx9Cq/mLE5HyOJeV/Bmn+b2FmBovzPb1jIYqoysYwsqzSFZWCICL5hQEwkEEBxH6tGKoj'
    '9gEABnZRAN47ZiklawfwtYjqkUkvmaWU1CcWfC3UU/EjUBOZIiMJkoysI4PYR1XlZlVJgk4KAwAAgLEimlBTzm2yzSf2h3forhpV'
    'EdMKRtXKiDEbmYW0U1MQ5SBSBMponlkbpvdtVpcBybgax7bAgwGwHLhBAMpMSQHp7HARMACrwiAy6wrgEgBDdcsM5QDMCpDIncCg'
    'EIQFFu1yh1YYsGcFymz2TdsMYlS8N6jkYXsxcdox4GxPA1BRFqTHpQpxAzEkMVQCAqO4ERZRGmxFJAgZIcR5MuKargt3sTDcRE2Y'
    '381qP9s2A0wJJm5XWNgraAAOiWCMY28KJcvEhRQXwMABYN2K1TWyslMAnlumokTbJD9k/yzYAyW3ZcpiRBys+Af2QOmboCZKZGQG'
    'TItt1EiVik6kQcxPDAAAABC07R1Nl9RjdoQCMVeavOmEWxvOGVk7t2Kpq8RkMIbOR1azOe7QklZqmRwitLSJVMKAbXCoDlVLY2GB'
    'h0UMFG4WQhC0jekIaFqH4JSMGiDAsTOeRSsDMMLjTefTKJBkt42ZFdLkIhgnjFgpAPAIJPHwWvliwAkwFmAwjQkNsJt7YZBuIREB'
    'loEGzOLeeC37dXwuPSSYStmF/m3cNE3zj523939oZGcZL+Kaj26gDgs0kykiAliMka8Aw2NIahkA/juGZUzeFgxfC/V85JcM4pTU'
    'G0xva+r5yc0ECfrCtqaUOJUrEF4gUhtXAQMAQN2waFTrLDU1rGItmCjW0GA8znTjhRtkwAo+yrKNkZksrAgIBLaILDRrhUrQcFW7'
    '81VFAAkD04zlVbIaJSGgALpJyjzwAHYLjDRhCCJDEHZs2YSNbQBSLocmL0lS7q8pwK1BrTvgKqncMhHYjdohgCSIhQCvhZuhvMVZ'
    'QgNgr6BKjWOTuIBIBkCkAB5lL3ZYWt9AxlT6JMyENEOiQGQg82vG3l4bS6fmD2cqVmx8AvAawAhAUvQ2S01TrxiQvJuiuleeBICR'
    '5D7o8qWJIABeO8YsJunFKpTbmpppLRmKlEEPSN4W6snkHRFhKgRRlaAXbJWrElspibZo5tdjAAAAoCfL1Tzix5gjMYs5bQzF2nn7'
    'VUNpaBTBKCd/ZPb5QjCoRAghjToiY4mIiqDdmJihMypRVUZBmzZG0kLRBhlYDtPaCcpFZYpZBjsErwLbBjfQqlSIDJNhqxBokKMO'
    'BcJ0QUMHsCkmyMjw9o5RAGoYeyUce0ihRYub6pDOmUwBcUFHuBMjR/QsNUquRnqJQRjV2sYElEl4n43PfNHEbIofZwHCGMuLcIDE'
    'ZrBeiCtWGpZMC8YYI7AFFgCAVsAY2Q5hB+4zIQAwrmIvt24AAGHjzl4b3Si25R0BJauMsldzRa1IDAeeS0asRfSDS/K0Sj2M5JIB'
    'KxH94SHZttR6vAkqITiUAminraqKrUpJKW7Ct2MAAABQa40YHxR7dtluREgxgxHq2XHKMTm1tzfJwighV6oqhCIIHGhFwBkxFCAE'
    'cuQECsCIEHtASJCxjU1j7BSMOySkQgFgSzYFEDK0JJATUBM4wAjINjIYHHmIWBUVmUt3AwaGVgkAhmDoci7OiKnUwDSoE/dIcWfP'
    'TeTuoc+b5HSRdOSFaYtVAjdIOt6cWgyqbACc0MjMc5JyOfJGSB480N5K+gFxY4TVGmZJnj44MBiAMMJPPnKyx4NCFQJgXeQwsgkk'
    'Iah9VlFVy71i5ET2GCBqiIjx+W2mqR5NAf5LFr5lrAY8oZ6P/JJZ7MnbAm6op5EHwyQgQ1QltpEqVVVilUKlJgYAAIAEA4s4O6jF'
    '2tjgYkRo0q6ONf8HNBpMGwtLC82MVRdEVRIqgiBg0UZXDDciICoLN8JA4UQBKYMsMDKQXkpe1XTMMkkisFTGyBJeQmMIjMDCDkog'
    'mbaCIBXKYuhSOyJrSNugIBZATATg6m17rYMbG7wKQ4ygIXKoQsk4SSo7wiXNEDJhJ1rbo8Zbj0xRU/dalgYLXQbLQtiBmjOv5Ksk'
    'Ogks3ZiN2EoBlmwEoIifztMHxEYWAIgNtzk+Z3jb5z6KvQNwaMe2Aks2tLrbt8TeJ44A7bd0CXnRtQHeO5amJjGx4oZ6HtkdM11j'
    'WDxwQz0Pb4YBps9aKYqKLTYiES/I6xsEAACAWmJMjWaLiTq7VrshhqtKPcGnxeIg4kWyZY2IHdbZGCoAchgTxy15wsGyECXBGnhF'
    'hKEA5FkXJFixRYMgSGQuMoUhNFiQDc2norVFHojaDAALzgUQNDECWmYgowZkyBR+cYWUI6kRWUQ0gVO0QZRZoW1oMAEAABbAFA0A'
    'mAjS3HECcwFapJ2WLLOTtyGUjACAWKIq6ntllTthzG1HMwlfLpHI5mBKKQzm9xtcQcb+zh7Z5EQAAFg3jVUBGBbkqfUqlfjFNtgG'
    'AF5LBrQktYkF0yq1kdsxZimpJlbRtqUelbySMLMoiSJTnoUNsM1i52BTEdvcyTQMAAAABrm9uV7mRC9iiEas+MTkfqxGAc0zjUFE'
    'O42xDpIlUzarUkQVhKNNfUAJIYJIeAlQBIgKwFPC0dg5CwB5mRcrMgwWYUtA2RgoI1BQMZJkQVcmW1V0AkMRmSGfWpfAYRs4DjEz'
    'sIA1g40VFxZK0wTOBhiKTHWMFUKr6s+poAE8KoAmYxsoZwio9v5qzyNb1ygTgxZEjEVsScgQ0xdtJjVM4G6puu76wQQoRCJU16jP'
    '9QBgkQAA/KF2GCQBYD0hACRZqtj0L4w2GCO0SLbsDyVsAYAHj2kKqKphDJdW1n1hlpAB3jtmpsbUJCyKpy32oGR3TE2NjcWquK1i'
    'D0ZuMWEWTLDVqDSrEkOoiJDcAgAAAJSJY4/BftwU53gedOznmonYIlMHnKyJ1kwkl9YumbMg5oBRUkTLLkbGllnHIQosyhhAHpkm'
    'NBEBqh3gvjXgpcpGGEKj7ghZCwBA6LADEKAVG8OIJoy6ZADSTmVWbROucOVArf1q165XAgJW4FUAiVakWdXOYsBLgbgBqESjggIM'
    'E5gEYRZE0QZZGJ0ExneXEtGwV+WkoyLPAnG/unsFzFVxbDcgAADLuAMgLJkY45/lQtQNWEfnhOp9yK/lf9IkAChSKAMAlsMAP2GD'
    '9+WfzU8GqzdyaacyD75LljjFa2kfOCrUw5HbMsUp1JIeeKqmHosvMDUxkiIizWJHKqaapYRQaI8BAADAiwbDv5zH+clLKka5kdpn'
    '7Ix1f/4oY1QQucbut2vH2zZE7CHcHA0JQWGQBkshxsJUNhALESgSUMpTskK4gHGEELaNASo2NhgBkqpApIKGJkQgqtxDLq/2oVSd'
    'QBMg3AWmGqdhKhdi5qG0N5kbeP08BkkwmWRgANUiSpOJh04bQRyE+uUCH5xTOXjuEAXEEg4A03EkMAKDJMGOGDTHomt3PtROTGZP'
    'n+u0Bg/CDaY3mEGAhK0wKqkpALIIUEgUBMK3hUa70JfgyVusxFQBNM9QOWOKKAA+W8ayZGgLsh+o5+FsGYuSzJe04A/qufiGrFNT'
    'JlEE0E/2wRZbMSnR4cmTUBsGAACAFtF41ITywe3JZ9PEiMWTDuebjWRqh5WkGWl2M8IeVKXsxSiJqJyYOhh77gCzgOdnLws2jFiA'
    'VAMiyM9e57k0mNhQkl2hScpRBGlpsAg9pIzjGCdQeVnIYewFYARGoxm7ZbUW1qiBrlkc9KjXNV4FiXuRhGYAHgDDyowZSJcqLWEJ'
    'mkmUJiQsjyLXS1xYyOQKl45KMoQzfEDKc+M10k4G8GS8eJsbAUzdNKKVInvWLtmywgOkWF1LgQkjna5gB1VUxIRbhsQDAVgYS1IA'
    'XjsmxRjTJyi+AlFPSmrHJO2hHVA8oR5LbqZnE6zNbaZKo9iiE0iwpSYAAACAq4ImT1mwmVMz9jheA1pZHNNRxWiYaVQTzTNGFYIh'
    'lSEq0tkNkANBGOA4OBIuCIwwsHaCBQZsgS1WAaASRUgp1lBOC5EyIWCHChuUFEMJTACYJAnqZp0Bg5y0y7MLJgSV2yrAAYJACtsI'
    'wKxSgqkIh5SE3T0SQjJeEnoYxGISLGxDCA5C02mBLCfA3M3V1ao9rkRRXPpCOEZzoMRvEe2ddvNoXwpZdcdnQDYARnRLASJAYIdv'
    '0rP2WGFobORn28iSuwaBJfUAvjuGpsXMg1XxtqaelNyKkayR/eBSvC3Us8nN9GwmRrLGVK7KxSSpEAVqxwAAABAigxKanVVibaLp'
    'ghpWA7ujqGGSCIa1hZkaWNqtahiFg4WW0GEgQvAAmEAG42YuTNog2wEG27EFogsnrqUgo8GSDFgKbIdAF6kVSU1DBxQ1jQB6zRR1'
    'DEzWrKtgDRJI14zBea6ws9dOl6MAOm17oaFFKw1ShMjCxADI0FjCQFsh3kh53Xnsk1DXCtxAAzBtgVYbGRdA+qseUNtVSiMxKmQ7'
    'EKaNWqAMUV5Bu51XS4BNYOMSVvsA8AUGoGMBYbCzwNHQt8WyiKiFhaSKPKKilpkEVNUYjfWoTKdEfRxeO2YsRuqhPfCEejK5HVNR'
    'gk/aC2+oZ5OXRFGTQpk4I2BU1ahUFbgDQScfBgAAABWjpGyxRtQYtSI1nCMxXNVIKCKGKcagI9S2nahhxB4J99hCOMAQQExjkC0L'
    '3NYCqAWsYEMjEJrCCJqgkVHLxhkYoVmREYzbJgFMgFuMRRsBjZIFEtNOQ0TILQoxeAURJsQEWAREMhZGIAcdgWOIAEWIEBVFpfIW'
    '0RmbGZEC49AYA0CIgjRkg1eSCAMStEIAS4D6iTB01kIAFUAacIwQxiAnh+2qvtL7cf/SKzfLsABLrQAAAAAQqNuHAUgKQ6tjGe9H'
    '0K77+R4K8mUYFYTegxzGQBgAXiuGLMbUJf/CDfWg9HaMmYusS/yFG2pK3hJqpCgzAMlWNaqYKjrK3YbJDwAAAECziJpuM+7Yq1nD'
    'EK20WO22UZuKOohlYGmqZmOZ5JVi4RKyBAFRByIc2TgUWCBg0NgroUFAIANNgIEAPIQBCJaCLTAIHNWyioowgiRkRMMKackAi7so'
    'QAEgyd14wGIISEqhEZA2JG+qHf1LIpdh70PbpC0DgGkiCqk6MCzYTdmAbKqBEotmEpu0yQvcUuX1J2i2xWfE/GnkVWu9oQiPbxbJ'
    'gAkhAgyWAskQt9uPL8CekOg3vgYQxpaD0AGWZQIjgQDvt0CMMRqGYHC7/QgLQ1ahAB4rhtiHdvCBJ9TTSOwY0BjZD/EDb6jn4htJ'
    'nSTKjACjba0aqXIulhAeIVTPVQAAADBqovUhVbnWpTdLjGDquHPws+rgaPHYW44Z08JONUAVggoICcN1HEnGinoBAmNAAieBwBbA'
    'CK1CIyxAuQoJLNlIYQTYiDTqg81Fma7pKEWqSvRYEwDA5HnNRSAyQYKDjDzRo3bCEJpZ5kmaRLEwdNLUWiFAZC0HdgLViDARIWOD'
    'SdtqgY5DQJgEVZIJSDMqPJVxaHmrfAZyisBCAmB41dExCH/4tx1zRXcbo/lNyOKuQafa/qwwaPMhX6Zy5WtR68kGHAAAlo3istW9'
    'JdgjCoxrdkXVSmKa5huDAF47RrIl6xOL7Olp6umwloxES+oTq+r2DOrpyKcskXWSKAkBRFYUkWzFVhWbi9UQCOEHAAAAYIKgJnmj'
    'CqbnkEV6SElewnGbWmApVq1YtW1YMZAQtUrI9hY1Mo4wthEAKILxCGkZ1GnukuPmpmwLbBN60hi0YgzYLEsgGZOIFNiG1bBiADAQ'
    '0jHhgIHEOQqkXtwaUQbKhaSKeRoA7iwXMUYKXLlgeyzaoWD1wEYUZDoAZRB3nEhlJCM8TcFqWUiFbmeSJq7VBoMM1UnwciSaW/NJ'
    '1Frf8ri6mVbGhDk7a8cylsJHfGc05XYdA7kxKjbKYvbVAggqeo0YKvnPAZ5LRqInWwdEXzP1rOSWjERNNifI3mbq2eQdyJxKQpYB'
    '+sE2KlVKbJUGCYVkDAAAAI5VfBgdoyox7sohFoVY3OrwQs/iJedEJXNikwu7DVMMVDFtIEmERNXKYGQqYqKiJDvAlgzyQASALSEJ'
    'A0ITuwWLsJAWYwP2Iw38sIQCZ2Bh2amkRS9QkyBkEudCJxlfLunkrmMhGRZIGZgYQea96m58J6UrfAZkLzVRJ1TQJAYicCQXWJl0'
    'EBHQ0AmaCVS26EKtyIFFKBFgklcc2QfZ3KX7VelBLYyua6uXDmkleDMrhXGjyr8cgAVgWfAdahca1I1IUrCFuwB+O4a6JrWJC28V'
    '6ulwl0xliWwHD9wq1GPJSyIrGSmPR7aKqSqWLcaIF+TbMQAAABgjhP9abzYfnzRPUyURTQ9i1JjwAw15FpkGwxoLcdOCxDQDTQUK'
    'NsuBd0OCSYnQyFgIELBOgGWAQJYEkO8EETUT2ukQpc2iDNWNoLNjwIunyHiEBDIixIh1pLFXh6gmLtZMViYSAI4BQtJ14/Z2BYkJ'
    'wCCg1kSiLBpUmBxCWDqRuqmlQNA4REpSgvja9Mo74/4oXRLS9abMdba7IEBCBmKqWUWV+RZOs9orxcwb5Wxz5tE2HrE3544bAMAC'
    'FEYBAHStwogRImqJlRGKKuTreR2tumdkVjuPcb47pq4k6xMrvlAbyS1T05JVUy98oR6Hrwy0pxRImRt3jVyVclKqb2ePEQAAAHFA'
    '6xfTirXGSJBLNEYaZK8jbam5byT79uZG2DYsRbvVUNX0rC1ey6sPJMbtOEEgMHIQG2CFskxoVCKUohKSIZFxIBmxC1gE6lgYojSV'
    'EpjYK6Y806BNQEeAjCNoXGYaDZ0g4ilSDIKyqyAJBCRIJLkIoDMwJt2GLKQywkyE8EVHTQEFUKQQxNt9A1AmQhlNXEgKfA1nyUWg'
    'z940Iud85lXmR7b+3huBcCcQuMdClsAW+hFYRQXlloACGLQDAAGWZgM4TggGAJBs6ATGACjctyBmEDuW4x0MkGEle8kQ3TFVFDQD'
    '3jumZgpeWCV/FuzhkV4yNmOIBcHXQj0VLzZIc7I5pUosE6KASrUAAAAAYhFDXWeLq8FuUW/kxD5JKi+1O5MduSz2uZRgF93TdWQj'
    'wabT0QozDKI0KhzvIFEiTbwJEag6CC/AWwpfs+RXDgqRJHtgMCnbWgxmkZG0MzgnxCAM2A6wZ0kygIUAXHZgAyq6kZujXUmhMJTE'
    'uK00p4KBUg8u90qVGtKs1acf3a1WSJ69D4maJQAQACgyB8a8FDbXyjhuEl7zYOjVT1YZEwBgS9EqqT5B7Jfndy29971vAoAhBmMD'
    '46zSnwZlwA47loQ2eycZHIYOAwV7FJgG3jvWJibFJL9UXyPqudhLlrrE+uKBL9jD4oNt2QwCMtQpU9gyOypXSoOgitoCAAAAGKL1'
    '0PNJkibaYjKE0gUxYvvYHLXBtBYVtRldnZigBlQQrt1SKehbW4NDaINHjelidpsB+tw2sXjI8qAFS2gJgaADQSMhAoyIm6FJoWxQ'
    'ZTxrsYUAq9oWAsc2WKJErSbbqFEEktpMAzU5AkiaiiiRBhRFjOIkkIASJlogUo6bCkwDYaBMCGXEZFWWRoAoRIUW8bhC41AYJJHQ'
    'I5khL/zdIYqRsIgtCd36vmE/9UZE/r20ksqzvzJYINmxgPPgqY/aWPa+UWR79haRAn47Br4mtYkHnhbq2XhLBqbEtoNV8LZQzyZv'
    'EVRrAmWVHIiNsTZzVRUdJhjkUQIAAADQOsmkXJ2BCjCd9qlqRVwnjQbH2W4XD2dvzE2xtz7oXbF6QQ6w4hUKVEPFIouSqCKqEAuC'
    'prAlkSww2I4mpH4O0geAYlAg0xgLrBBigGQsGAKjBYpW2ypT6YUGEhBQRAxKygiwpLBlaikNACqxGlhTC/TixUIG2gIW3DaYpQXk'
    'Mt14DmXJFD2SSmQ+x9fkc5ky+Bh1IpRILc77MrG+vBVYPXB3zwefuBD+W3PfRlrNlXqmQAFwHAEWigiYKQQAnjumOsXGxANvBdgD'
    'JrdjLGNMHLzwhXpWcrFh06zKqSollhAej2cEAAAAgM3UYm82vDauxVA1azddGZ5787cxssFyke00vAmtXTT2lhPi0NtOKjZTKMAC'
    's4hQQRAChoGBIYKgRGBWwB4picEVDkOLSsrYQBGByCAIglzgqDdWM0JBQ+g16l6qGTyPc1QlF0FKmjI1MJSWpiu2MYY4RWISIAWJ'
    'tTQNncmsAnUlVQUySePnDThKAnfN4NwAQd8YC4VUZgwQAjJCnorDEOcSg2qZpHsmVHoeZRA1H5tDLY3ohIDY1Lz2EEU8bBIH5IU4'
    'EwQy2ApeIwEA/ivWPib5Ia14gz1UkjtmJsXqIaz4gj2i5GLDjm2wI7GVmAqGIMpVAAAAADWyGfsYiAEnJq0WUfsESx2Zl1hkHZXa'
    'PSpLXmaLnKejiBQTxzJYbROXohOIAcC2K6aNrQJBSFDrAOtUKg038yhgHewJEJglkNHSLhWHwJ5eFGgsGdwWhIEBMHlslmBlEx8A'
    'bRknUc0UwNLj1fJg0SS5TkYr3TkwNNDZxViGSsJSwUq6xCvMkbZ54prlwy1KCUnHAgHQSiQMFiFkaKm00UFddko/ELRQ7nug5lPv'
    '9a7Hm0Lt94XoZuiOK41pKwvAMoCwVwGZdIdePDauRdTEA39gj5gMj7VvoRYX/sAeDpcw7OzkSlVVkXYkfF0AAAAAGIhgCsP9IWwO'
    'ZiKSZ8p62ZKsZWTYKXn29LM3etMhxDGz3BMsmVxWPKSGEIyAiIxETO6UmRSgwAhIFoJFBwQIY7UMC8aSQjBth5HHgYWwmyAELAYS'
    '2CYEi6VqLJkSCrJAoaR0hKFoAABTa1UnBIK1CgMRdolsITQtIQflZNI03YGdAi2GVEc2AHM0SaWbyhB4CXPCQpDVYF1T1DDQVR/C'
    'yIoigw1JqEy7JFfGYo9Jr5xlTyqQdn8AYI/AVhg6ggRooujV08eu5D0VAV5LZjFljCZ84B/YI8NZMnM+o0984A/swfCDVLdCKGtF'
    'BARlPEcRYlZVs0axSVulBgYAAIDfo2pKzTglqySoQbmCmnuor/7XbX3epmBvhIwQ19ZpcURF45wwnEFyTlA2KBRSGTBoaRoWmMjt'
    'sJCIjBVnNENahIpAQSjJRgHEalvE4DDBIEB0GI3BopKn4WWgaGTiIQJNCchMYmgxWtURypWLNVoYaRBmUlrTYSnKiJQFkQOplCGC'
    'VhkvxRKxFZAzS5ZxN0MxJMuAJi6CFBWZlGLQpatibl3XcqJxsbMhBHRwAAJTXSp5PAdep93frmZnxgvjGRraLNkAcfcAGMsCILra'
    'AIAAABSeS2asRNYSHrI/W+zB8JUMUImNxSL6sYo9NH7o4h0TXWqnJJMgs6YUzKpi8qxRSoZ5AgAAAPg8Vhrt01glNlY0XmxSY/q/'
    'W5nS1geqGBsOPX0QRSFdhBySti1nk4nCUCCBhQNIVmFlOgktEuMQp9tp0S6FlGGRLGxiFmMEaSlchKIpVtRHFixDMQl3CCbbqtWN'
    'JtpDE+LokEGv0HQ64YwvbTkZ6Nek+2RsEW1zSDdi4mfTALneUUJomrUZPIsxk4ucKIaEtRIKgSkTNUooK61oFBiEkPfnVNp3x2zH'
    'S7dY+yPG7Cddr7MHEfcf0TUgSQZbAmwwQpGxST4AgFYA0CLhwFiAHVEoAAAAIOonAwAAAB48TibG+OKh94Z6ZvwVR+di4xBfOj8I'
    '1zOTm2UTcpdtZTOTa3CSvKBDAAAAAFyLKcGSmGAWh0FVKZhuIdE60gvOhg01LbJYKpaBQaacIRUR8SAICFaJxiiKirU1BgiITKMm'
    'FTeEUwiIEggchtgiJQx22kYg4pC10JaEQBRLDg1IH3iDrgrjfZdDVLFUUmzTFJFmRV9A4D5Y1UvlQA0gNYFRqXOGbgICZHETCGct'
    'QbR67J4wQeMpoAatDTuKbUyQuSRMxVMAiDw2TJCLgLYSn7SAc5K3a7br2YozB0QiFPFnL0eOj1af22A1DgAoRiwpDGDfxqw2gO7Y'
    'sUbEhEazAF4rhjQmrwt4Qs3kVoxZTF4H8IRayZtItSKpZgjYYeaqlKvYpDPe6TcAAAAApRleIIs04xpX1ZpJU40kJEmi3XCEwASb'
    'QxQRaEJQVEsKCCKhLToshePAACKCDbIwDsAWgmk8trFYLARjujAOSRnjBkJJCCTRNlgAQHnt9IsxzMLSEMSiKHm2MivehKsHFC7i'
    'lkaOGyG8JpTBQa8gKNktkogisoWWoZ2UGBg+TlT2ljsTEDaB7FyHpgxThk41ZjcAf+OpZeMsaN1912cThBLGsJPVUYAVBoZYhAIv'
    'YEJigSylcvCYU5XxkWqqApcbNrMBshAhAABgf+s2BW84FkqeKLp/e7w1VEVWm3rmRAVVWUie7AKArR/52wK+O2a6xcYSL9xCqKeS'
    'XbJgNcQkP3CEpp5N3iJSNQMZAmgxi81MVRWrkgbnDgAAAIC1Rq0pq3Q1KgjeNCxmo/Vo3nVFK1Q4kWCv93QccakhjGDZbhwYG0MY'
    'YkZGDKGFDClEEODloisRlkChaeHCiUlWm8iwwOmWCKGRp3NkMUXlzgsT8kmXlhYxk5kUraEWaoBK9yiaTMgUVGecMo2thhALGDIj'
    'GUMUJGthzah7yoUCQSeGBRsqQgC5Ju5TL3oSh1MEaAiQbCMP6ORcM1f0mog0X5f8pFukfcbecAdfqzlLtsCATVwCQF1ZxrK8Mzbo'
    '5lnIiKhwIvmGkaGj1cwTQVU3mmEaqi82BN5bFrEleeOBpwV78NhbFrHGeuMl+ZqE7cGTZ0HWKpIsBACAtcZkq6qKUDlGwgMAAADI'
    '1ibvdJukaw5iASggGg1FRNgJrPMX6VGBTuZPIwzLdayMOO2VJK3KTNBlMwEmvSIpDNYBKEmABoLGK20BUhRAYGuV0ggMAJW2AnvG'
    'ijumY9kgI2nKG94I7/GZqAegAkDj6QSkiTGBQ7KGnPKgjhVgpHGkgYkJsiRjE7uNJ21yQgRaCjucbpASKQFkMHbmwutqloC0A4QG'
    'RoYFhYbKEAsjYwMrbh9EzlVCqxhs3GgvGAd2hJFk21hPkoywMEFgY0MkAmyjahIKw+P0fFF4n9p766nTzO56/gCSBU9nZ1MAAMCe'
    'BgAAAAAArTaTJAoAAADkHfzuUP7+/wny9P8B/wz/DP8D/w7/B/8A/f8Y/wj/Av8O/xz4/wv/Ev8G/wD38/8G/wv9/xH6/wH/Jvr/'
    'Ev8H+f8F+f8G/wj5/wn/EP8a/wL/D/8O3jqGomTQxQtfsAclr2RKY8914sIf2EOTPwAAAMDarEqVimWCEsInAAAAgEAlEQCggLik'
    'qru8/om51MaguXG3Y8eCUkWfMKauhO/nt2BnLYNZ+YZ1GCqtQ4YQLLhDgEgsZJ9gh1FhQRjB4yafFJSTkAWcWQVgiFUiFCmKQCNM'
    'SEVBgIRAElNDiCUFatBCLQwpglBDlIdaxgLkGXAzA2QItBoEWllVVHtZYAxZygCq1NU0A4li0AQjbFp13qtulwZWSogonbNUcg2v'
    'UPu6Hle43AsZiXw8RqVpL6w66rpW6XDJasSkfJrqpVZq1xNCVS907Nd7mr2BQcaduAXQFABeS4amxvpSXoI31JOxloxliRFLe+EN'
    '9az4EaibWYqZCpGBDBE1iuDMBAy2OJUr5aDG8GEAAAAAQO0t2fUMrWeiPZZ3G6uSfLMVTDGYVzcj6itnWSiNggC7jRKCWDsgsEJs'
    'TDgAHRgtihUp4f3JANiSAK9lEEhMuBoFSAZFEmC8e8xS7hfYBsCuHRQdG5wtpXDYi0SaqsMMQGZEAwTqWsk84W272o1INdCmYO0k'
    'I0VKYIrCQHfO6umaRKri023UULV1U6YB3pnuWswY2x1LhBVEiOttR0nhFEbe36tIqzSd/ta7zIQ2CRnsF4RNcskbj3aDij2NFbVs'
    'BRKC6xsRA747pq6HaKV+aH5M2IOSXTLzPTJaqx+SPxP2cPiOQK1MESFARstWc63KbBU3jxfI5C8AAABAT92KUTfbZHpMNspFAFvN'
    'dhrMJLvpagVGjk4yUaaiyKS7WcowlGXTZTkiqUAAUOCJLQxIIe4jRgAuA86yBBGDYiiEAVgjIAtwqbXatLKchhBZIAYEoMYdQwwz'
    'iEhxZQZ0ROBgeiBjqshbgMmeTocs5zRrxcNgaKRf885ALUIGyAIHhoTFaBSqUrFIgyFenJDIxmBVVqMIQ2SQkGU9NgkARCAAAEMd'
    'TohUfIfLh3K6O6nwEkw76rD0RX6b37NxhkdUWVhxBAAg5BvkWzpGEoAsC3wZAZ5LpqaFWOqn4AeBPTDZLUtdIn3Jn/gBe1B8Q9SW'
    'kRQB2N6YVSnlKjYycNtSCAAAAACMYo2rxsaMWjBxtZgzITsRiyUlOwuxSREHAY1TG0EYtriHqAQWIKyYIDAAxdhGygAbkGXCDkEg'
    'nMIiFGIFBxoLgRICISW9lIsMNSGrAGN7q4I1CBYvigeimUoBntyWkaloOhxkxjjuicCrEa2lcfdkALQWZKgU41GnohkAqG4mtRTC'
    'UHZcj8BUd3XmAihZpO2lmLtaQxtumHOwqzfqxTTxnX3HWLa0yLbRmy+nP1ZoGMUBMLa9m463UAAbAODbgRQA/kvWvkVq44U32MNi'
    'cNn4GuOLFW+whyYXm4bZbFZVsZUkJBC0xQAAAKCiKk7mZEeREpmVoTqOWCZjtI6P1cLGPgftHke2mAF9tJSuXYAD7JKRlhAEijpC'
    'Ykl4rzwiayOQSAZLVpZ8cPQk6JVQgFIqLACMISgMjqospRSqxzAjoDAENsglKICloBtyJXCUJQkhB0AWPQoRAOSC1RYrnDZ6gbF9'
    'JZQFMsrEMEvHfkKXuaRwgGSgiA3ZBXM6gxTPIbnPp9cZ8nrpn/n1QWuN/p0x9uEk8o8IYdZbVgu9aNtTyIAgBSAZ0CIswLblcHdr'
    '683Y91ELOL47liJGxsSFA/VU0kvW0kXGJTxwoFZysWk4YSCmarDFpkiKolpqNggAAABIXWuaQ4O4DXa7XSMTYq50UkAxVb1LVUZZ'
    'Gza2a5W9QtgOA8pqOwRLBlm5hOFImO3+pySQBDhjIIVCUVZASCIhWigIwAAgCEwCsK2AkGB1QkL68XQ0EiQwbhX8vIy1I2KQjYgB'
    'RA5ZIcSE4O6eSQ2GXqN6dZUBJ5AtMMuknCQK0euWL5hoMJK4cjUGAFIRAyFtcnFdUGGrTQJhZAMgdV6RxrJtYQHopmIZRYBaS8L7'
    'dHxjqwVAtvyWbhYKoFuEG3UEADaW9gNC/yAAQN+Wnl5YAAAAxEHeS6a6JGsHDLeFmkltGYqSwSdojoV6GvmQGZM3QGRmAlyXGZlz'
    'VI1RiWECX56TrwUAAADwOs1y7jItiyvzeaJ0TteyQxyib2K30ZL2xhCWg0KE4WgQUsTxOKCyLGbkRVoJsgmkUAkCCxZhKA0zjruq'
    'SgVqQTsMiTFiPNmouggxDpCJR6ZY5ILAiEZIkFIBogOuUZOiAsZKMYJS3aTbSJZgyEp76YaUIEoHWQ1JkrQrzOOpqlsnWo8F9E9Y'
    'FDSwRbEICZDijJQAulIexwCDBcCTDKgXBl4jC4z1ZAxgSaAPHwjA9BKYb3qEMGCbjWcDYEnoSQiBkIIXJs04xlvyj41kCRvpn8FI'
    'XYdSawD+SzamROriA0+oZ5NZMsYpQizpU/U0wB4AeSVM3pCpDWckFDtZNrNMRp0h9C0AAADATEqLPTqOPmJotYQEwdoGzYgosdGa'
    '5HoYRmVj9zAyHXFAAN7ijSOJrBABDrEXGRvoEMtgO5RdkT3jPurDRrJBYpaBLiJktiUvxkZDrTJr62e3566faKurhmLZaFAXA9sW'
    '0avTpcBW2I4QI7xMJ9hCmZoa4LIbYLnZKplI4jQ8zrgommqhCFaKie9CZPR6MAOQODSFGGl3ShbYll/+JgW8AAAAEq7Ty5WovbMQ'
    'AgssRWwjdSUZeJyM2V/aEBjoKrmUAAJ3pV/jD2K1Om5vb4oCgmYz6D4AAMiy4wDeOxYuxsYhfuCrQo3wdyxciWwTH/hTTT0xuZFE'
    'wiYbm3NVYpkKYU43AgAAANBgxkUS6rneYLeW0GgJVS7KbIMflWmN1RpqDAsdkYVedOpgKcuKjwUR7MChm/ApuxQrqGNESwipWLBV'
    'BsB4kzBCqogkLIhKEAYYkGjVKI4xJtOCRZ0kkFmkAYV2SqByaaBjCSpDBiBGCgPTBYCgPdLGLV7iczHUFkAJQxJnGqzkVnBjY5Gu'
    '8ZAtgwWFiRLfCGTASNAvGvngY8CXxm1YiU0AdHfGepJCqReBnrAtCfGMLPX9swGxAXwoA0DUx7YAQEU4kJo5Xe6K0mkCG2MCaX8f'
    'UT4BAAC+S2a6BV/yC18h1NNIb1maEqlL/oWvEOzB4YNt2wBQlLVZyJgR96hiii1DTOToAQAAAESDJbHR0TGiyZLgarFLclepP/3s'
    '5JRNEI8rsvZel9pRZ0VqW11UW4rAGJA6XMYEktROxVg6JCUCE1jQBgKWQ7zoGhpa5HLoKCC9lJEnkkoBmGLcNVkyooIUFNQq0QXL'
    'UlJmdszacg2d/W6PaG+pHgWRZJICbIBmjQbtkkvZtfYA9JGiVBMlCRcrckEJKpLJnvZNB4CxJcmS5iZrDBMZE9B/QyMtIVsWsle7'
    'JcUdQUbYGLHI3A8R5XFcAxEiyY7jC6y2DLYCKQDdZncj8uYXtxG5nAAgOdDP9ZnzAH47pqxGxhI+cCtTzyO3Y8pK8EP5wFZEPY68'
    'JZG1kSmLAFopzwwYeaZqsmxJkTZMbgAAAACMcpkWtquaQj4qbq3kyIjPOjHokJRsBl+c3TMyJUK1xGMjt1YYjrAwBnfcsQYJGwAU'
    'M6NQQBk5oNSAkgCZIAoIhIgShoA8A8h2ZaBN7kogI2ysghXvL/hohG4XAkxEhxa1kFIDxGa6I2zUg6AOwzHUvTfWE7/MDawzdry2'
    'DXs/T/vwK8h1D0WXDE5FgETGkwRV4oGyAQwiZqux68BJpBkkhBS3wDBWrOKKWoY0WLI7IGO2tI1wOmAUfAAK9SwRtLqt21sIhGVz'
    'Y1jNf0QLQBawrAKeW9Y6xoqJTzyhnkpyyUKnpFh84I2EPTD5QGRtZEY5kTKAUBMFjMFWc1YlVirSKQAAAIAXzRU1H5PmTZZQYK3U'
    'MndI2gkVjRGzcRiNEdHQdaonmpiwLXAkRATci2ADBDRAW6FWskx6kVJ0BUeMETJgh3bGKjRhrkIESa2GEK+eXLbUNYzxMl7hDf2g'
    'RDKZQFyNQL5kAoVp4lhVZQiKAgogMJoeojb8E2lNMfumRY0Eqdg4Kx0DRYzAVFsW+iptC6hekFOsxaISBkGIc1CWR+Sq6n5hA3oC'
    '3NsICxTgxUAlSffWkZBJZ/TLb3z7GIxsCT1hWTe+W2BbQVdtoOe7OABeSxY0xejiF/6BPTDekgWtQTQ+8AP2cPhCWKcXyALbqFxV'
    'DBtJ5HGV1gUAAACAQcY4+GTN8U9Vq/J1ZF6PGD1qLKYYmCK2LFUsMisWqqgZoTVowz1SsES8MLZByBirCwIJg1bAM2nTJC63tKwh'
    'C6wZggLkBugU6nsQYEcxWA6oDhwgGhISClSsq0AJMo0dYQCpoN4wm4rULINrUSKPLGswne0opLpWc5JSlv2hSVUpxLB1GyvIsYDu'
    'yClJSaJhdXVVB2zWt50FR8qbX1xR5wNnaGL1zH73nL6hzhzAFKP+SWQSmurTXvuzCqkYIiIrt+T9hYIcK3ZrZuNUYgUEnjvW2sTE'
    'xW+qH0PUlO6OnZQxfvFL52uIWumbEOtUCFmQsMEJCaM4xVYluiSVO32DAAAAAColYU4rJcHttkxRKgmzteOqstmY0wprNLVQagVJ'
    'BWMVTBiigVgKxQKFUiRLQIDtlfaKCJFBElOAwhhCCxFYRQaSamiOIxOBIBSGEAURhI2dAUIGBE2WGsdF253f7dP9RhJRVDKzmGVZ'
    'cklXdkKNOqNoyTgNyZQFhcESYqmbgqwqJLTgRGABC9UFNic1lq6NHmsei+ZjJscGalYU2gjH5GS8e2gLAWEgtMoCwEtkm0ACwAj7'
    'rzjcg2/Tnqit1m4tWZYsQPu32S0AAFgvbAAARN5dVRkX81m9cYUwHwY9oXdd3+oQfluGpsTOSfjAG2ojuWYsS2Rbwge+UM/FtwgR'
    'Z4QsJNhNW6GjcqpKonk2SEUAAAAAuFbtta0pc2fjJIwwHSylnu6S7heyQvaWmrrbJd9qIJhOVOpDPKPEVqAGILRDG2GMIrVlxOK3'
    'VHOBZWoAJBOQdncJQEJCMF0BEgsI0SFYSBSAkxiqBR7RmaRXIGyAHLMK1tF5CsyqlDE07jBZSY9YYjfKzGqBMnulAGPFqkaBhSEE'
    'UMdeggGVc1TtIPRaA6tAg1FU8VUpyUTQJsKZDOS5gQCxCgNGgQGEbLyAeRbAzqjnWQD46TYgVID91H3C2PTCMvQ7AIRfoEthAQjb'
    'OIK0k4UkZMuLrABeW6asxMaSLvyBPTjMLQtZkvlixT+whyUfgcopJWWBBBGmM0pscTanSlWlJEgtAAAAAJrtQkixDJlgm0giPU4a'
    'Wv5No7kPkREW662CNiqKRCtgYZeiMqgYgxU73UIRRMEVI/sOpeEkBZKRehYkCYRNEBIHGTWWFeJxJAArCwuBbYCgCT1WQ3Lcu1UA'
    'gcAaG2DIYCE0BniTpACKntia7mOEFCftYoHqIcadYkAFAWBMGS+hCtIQSagQZZCizggb7EoPADYowBDt0PvltEmFFrp6qeqqvylG'
    'kqt3GwIRne/XHGMTW0A/79Ic3nyEoevbFfvWQNs88jLGEbX62INH5OeLAp5LprEmq8WKL9SzcZfMfEtWi0X0Y8EemDyYtD1JQJxK'
    'QazFjqqqSq0hoP0KAAAAIGIalqlZVVPT2RmPyb038TNknd1W21NLHdOBRiQ2OZHG0HTlakWCJXBogxo6YEFA4igoAchGwkNIBCoC'
    'YQFIGhukEnIJIm2YCuQkNO3YKSUitoE2ZaCRQAo6oWIQ1YLJfaWDiKLQQNZKK4jjirIYXOASCVNYTBSBISoKT/ZU1EaAo+xyr4BL'
    'NNQgkYCLpKSFkjBxe8AAsdIl5V5i6FiyTWCIaypEjWP91N+QPXNGnLUm1QOAQYqIDHoCkC1bKwGO2hKhMZYQRUFBsupC8lQERCTf'
    '6sCORabcvggAAAAAfjvGOsbMg0+9r4WaklyyND5ZTbwsvlBT8iGp1ApZFSIBastCslUVkysVa81JzRYAAABAouAlGhUcTE7ZRuOD'
    'tLedJSJqS822L6u5nBEarap4v5YtI4YwtACjQCYUBUWRGhAoiAhLwgZAVkvGrFL3yhoawLACMgHGhFbQFELKXVIhc2IkX70cSctL'
    'sKyLqqRQ8QkC9oa9S10G+hkFlEhW1s2sa4qOK4RSpo2JIAVKgumRJJIUCbDa5SrPWnTiHoBhtDztfcVVda6AkYSYlrL6sRQBgLFj'
    'ZMC2cRABGAniGIFBCAE32IGejRXGDo28o+FJAAL5hRUC2G+B7Y50453UEsS0gr2BQtmK6m5aWR0bDAoj2ACAdpFNDjoCAN471rok'
    '88WFN9SzMZcsWUkSk/jAE+pZycWkZeNaDTZllqGjfDwk9hQGAACACQkm122S1aKt4RFLWkxLSX3MdrXRkZZqoQcyMka4YYCaXhqb'
    'IBQLowCkPGhNyiNE7oktIRljUiEAUeIJQrPKhLajYEBAuh2YlQBnYvnsxvXyuiCFsgNjAHqQAmWOkb0qCxCydwFjV+NINA6QGDyZ'
    'iwjU0e7WXDQFIdFS9DA9HJK7Y4BISxMK+7wYS43tRMPyFsS/7VEziozWUvW8yq6+sjBIdlRGjtGRb4fMxgCgrBNhtMV2ZN+SNUJE'
    'UkF0raoqKRCVAuwgrrBjHFoBnjuWLAWdhE8cqAeT2jFjMUYn6YUb6mH4JplKETkZEWCTtapqFMswUiGE+I4BAAAgM9F8rA1TsCma'
    'MSgJw87B+aW4GStSom1pxbS9Qi5E3JJVNAocUrYtBRASEmswAFCFUCy1MVZl26FKkINHWJZZWRUQAggoA+FqwioEmLVd5IzWqqKA'
    'EAD12JBYNnYzIOMus8AzpQEMGCXYpLAWwEGB1bYhxFV4YNRQDcuoe1z3NJRgGAJI41R2GG/MEY0gkFkyc8QuCePFJAMMIcYyPAO5'
    'Av/dbbIaKuwRJIc2oQGx8dc6QBjIgWWEI5X8UWKojFQRQNRQhRUTDOPN4WMeNkWQiwcveCJGVnsFAwDeSxamRrYlvmRPa+xByW6Z'
    'uRLpk/gQ29tMPZm8SWoyI7QLAULY2OKuyVYq0YjP3AMAAADkEE2tfbQYQ+uYYoyzJYGEnpqjBUc3s9mJDSOstXKIWSoVATFTm2hM'
    '1CNVYGxpwIBrgBAvOTKEqEMVA5gGAhAOvZaZwAHGbYNNIxiNq6Vca1CazslB6wADgZJnB0VEMH2vZzd9M2VwcMamd9TnJ05VDVn0'
    'LpMCWzXMmMgVu6oQJGk0agmSpYCici9CneAFXRHWKpNDdRTLshGPpGnRhw8y1Nlt4FUGI2wjJIERMQIgXZmgKwpACEM8RG7YFXYf'
    'je83lnEMGEnopnvBwgBIurFERJJ94x4TMMYAkZyMwAR+W2YixfriQfuBeh7elgWNMdp4UP6gnkfepKiTSYiMgA02NlfKxcmJGAx5'
    'AQAAACAkLY2Oqk1GeiqRqCgan3Fw9vXEMuYxxMg3MolhiuWgZgwKs7EtBnXtkxvIvBAVIsQ0EQIAYQQQJwghd8MgKORywHQIIApR'
    'AjEGGyuC0RJnUmWw2RJaCD+kdBGueDFpL7UNnelXs8AolD2Ja6DoHMYzmm66rVCA9ZzSUEAKRk8s1TpgDKKrmmbZDh1WhK1nYZLp'
    'VjCTiVQp4gOfBx42ffoFsLnYRZvhYADeyVZaIa/jZ36DI0DQe8VyxxjAIoRYyK3joL09Eg9UxFitYsgHMmUdf6D6eABeS8ayJvni'
    'ofgDe1C8JWNdkvnEpfhnwR6YfCTqyIwoKkKCNGojQtpGVa5iiyESnREABgCAojerIW8brdutNSq5ejY/Hdf7h5U7Qcn+wDoGOVMk'
    'iLUYexNyEDokYAEIFLUko14sLAAUC5CAMaQtcJSNCgqI5EAFYEDIVZKXxQKMV6hOGQAxBsNA3AicA9zSyr3EDoKhKhRQIHC8ZCV3'
    '5zA0pmKAtmHcQvs76gS3ADDdYZMkUFnAhIHkhWnaEDiXcdc6zpGT/BqyLHPXuy0B0912NWHo4fVt/P3s6TQZ+bJa8a2noDNBoizq'
    'n9jAAABIH9uhsPXvq0UgAGFL1qKAAwBeS0amZ2gLgh+wRxRryUCX5DUBf2APTT5SqCNlFEUmkYlCvccMYRtoVVWxJU9RSgAAAICA'
    'WAXpfmNzXgQjkG1OaaeQoybROsq2WZKveFegwAOBZ68UKggVkUAQBxwYZmxjCFD4mI4CRqYS7NUDgUOCAHANIZgoMIlLAoHl2QIW'
    'cPYiKJnIhmqnUOGeQfFk1dtaIMFjBWGSCetaIIqgi4CpmSkehiFuTSWmKE8kqO5mcqQkIAYDwhPgUJIQAskAMSUWRiAhGdtQt4KX'
    'sgQHLoRkHu/ubzf+5c29jnVVU8ztjG8ZCgUAeAGgmUFD0mNfhu63tOsA2TQBHlw2scWweOAGe1AyXHaxxIjFg/KEeh65mTQgAntm'
    'qjgsm1g7hkDxwwAAAICJYaTJDWqLTxe7UJmoqKOYXZKz9qZnyd4SC8vMPdIkVU2XQJ4iYspopZ2EQIGzsVoKhEAADqIy3ExkeU0o'
    'hCB5QCIBPIrsIQwACYxIQCXKBlaHGAxkYUl4AaU8EWIiSpIGHGZ4Idcf6JYzwC48oLrlUEovK0EhgBjASdEQGhC4m4SUYkjEsAkP'
    'jkC2JYxKRr/0Lr0SANIOEJA5RDcM/6+F/F1ar0t2woj0k5mvugMEIMTPuqNAkglD28IY4MsJAiiZZZSFKvEAnjuGvsf0Jb4kt0mo'
    'nkp2ydj3ZH1iFbqnBXvA5MHkTIJIK04TEWmdLNucxTJlCMF+wwAAAKBWwzCSfUg49Ad3WuIVqdRku6qx7OyIpiOMHUzhJVRyt0dV'
    'K7VoNevEXuNgoEKE0AKJOCAULOTTPEcgXaitkNA2iJTLl/S3EAKwJ05UMm3giFXjMeAvcgFmt7ZE2AQWAY1clesJSWZhIgVKGFx0'
    'OnQ55aJJWcTmVWRg6LC1EiELk9CAsTVnCIQFkhAQVpkgEQaBiZDEadf0AnnauxnTh75YiNlpXVAWzVJldBmstmAAgAfbO9pHgBgq'
    'iKg8AgBoTjJAM2eYX7wUQwAATNiNurcCflumOibVwQM31Epyy8Kl5L544IZa8QNRU42SggCRqZwqILZU3FyrYllGdM7ZRwAAAADY'
    'GFNpmn7KV9VMTs7cIXUrIs9nFvvUtLcgiwiYcBMSKpAcCGybDBzhSHZQBpJLWLl2BAJZkIAIwAkwk9LdX81k4DEGS0xgFUJJbBMo'
    'f4BGzgqKzL7As90TakSiAjsBUKcXe9rJnSooByCG76z9iqadXg0DkAjk9ZKKSTsxAFJ/7lVOEuh4SgJM65Ykg0l1UCwAExoFtkBY'
    'obgREpYv1i5+I8nIjtpIHWNwaPRiD8hxAxaWpagAMNA1AABgALC6He9jQjfIKEsRUVF7MXKmiSyHQnpBxjft+gG+SxayxNTEAwfs'
    'QWlvWepSmFq8cIM9GL5AMZkZUoSt2FFVLIeuoIRMPgAAAABRIv6Lk43Po7WJkkoOqzomOyxyFpgmucwZObW3FjCMnBfYDk2E9Apw'
    'iBksQgYsA0C5JjDMcyG99ASsUGDA1kowhCE2BLFDGU82ZCAjMKAFRBqEDDArAEpcwFAksC6qCiei5hlPZ8H0WDkhwiTjRaIViBZG'
    'OcSLKSWFhgmBNYayDeX+HM1OmRQEUyFx2WOkcIiTP763x34dp0IAwSp/yCYMYseWplo6HG9x6/g/ZtR2M0APexzn8o2RQ2SweTRP'
    'XQthS1ETqIsY9SFs28/EAyEA/kvWJsX6wYoD9Tj6W5amxtakrKpjTT2NXEzmhjMS0hjsKLZKikfQTo8BAACgbrr4pKg2HFU1R2sy'
    'ErAy2KvSBF80e8mppeTyBst1ZrusrM4ZhCLmhuwGBiSIHcoWOADcEiJFUgQlgAHKRBUDBoECBAS72bZwAzwbCCxL1IxjN6g5uc+d'
    'VJFVnVmOBGRbolhhPF/bHJemaEJAYUhSRSVALcgOPTkeY2JEOQyFhkJZdBxTM8KmYjDZihIpKYtCOdm4o2pkREKFcdkrBUJWaBur'
    '5zggsjCMOwgABFi6Ehnu7HTe42/Il1j65oRxAGNjCWJ1MZIcYu8DBBUjgPQIbVsvFIlEbhFUkYyx0z0qhuRfARaeW6asRsZixQ32'
    'kyS3zESJ9MWFJ9TzkQ8RirohZSUBSZRTXURsmalUmalSonxiAAAA6MHalIzVVsmRMiIq4lM5To2M2jNn1swi2TIVJF8xArmcgW2j'
    'LhFop9SgFSOUNoDMzoBLREuyLCDN/bRRKazGsYCKhPGEBIkJxoJyl01Skbs8vPVQm5ZciljfmTfuV802o0jEUnpqVSekrVm7JlPk'
    'acSRbUSQZ5ngEffr2CkpbLIS4pmkYwAYNzOTHhJPC6g7UKJVARJIElif4P95DEWcUvHGbmv17QjbQaYpt/JMrPaPFuBV3jtrKW8B'
    'SHHLdBACJk029VmIhckDnjumrJVDTcCGehrJHTNWM/gCDtTz8GLSslWUmVGJrRCpfNQCAAAAUjWSSehbvEhzzSKx/LxqQcdtJDvr'
    'mFZTHzEIMgo7LXQoacWwbSjMCLJcYVMLDhQo7kQAkrpQSKRyEnZSsIDJnDeqMcCk10EAWoFFxAGSWrud6ZwDyKrSy6SFUu3aUqzo'
    'EmhdkRcDbdkzSzUWAGF3QUDh1ALtlcBYA9BYGjUtgUEcxrKlGwONykoKhMrdpBmklaqWLIERoQ7LmP4yfrICgBEWcLvLr/K49wrv'
    'GURWkWQaUSXZ7yQAZG96zrmvv5axLPljYw/HEApkFGrn2EEEUQVA966VTAMoAJ5L1t4nj4mX3oHakVyy8SabmnhZPaE28iEo6kbm'
    'sTYAQebpkRERW6WRZqVUhpozT64CAACAqM1dYwpmmx2akYSW7+Owqrm9l+QZOfNAI9fbC0Qw2gwD7boqhIAlFJgAO1bkJrQrDEC4'
    'TUODTQbChZOU5gb4oYRrz7BQOQSWIJDpRCyJKURlgETT7flRlTgC2DmV3UbVaNqmE1fhipJ4VVBM3G6SDt+Oh54gLcxWowkBoB0P'
    'OPDsK24bKAUyVQhqrxTzeawY6CYAJAQ8CdiWbMxgEBaWAEygKNq+RgQgFNu2QRZyYLQEFgLHUBB8gFEsiUCOgwOHCFldOeRiGYOs'
    'nW0AAAAA3YQCbOTLfw7VaH/fsWWQLMvu+YDAxgDW9XbBm60C/iMNPkvGIsWKJX7gCfVsnCVjkWLFJH7gCfaQ6UeGjHoD1QgCpKK2'
    'lJjFHZOqmCpi6PByCwAAACCqGDHWaJYWMNaoBakWgmAjYRgoDMPniFiBCS0iAUvCm0OEAxgUug2ORAAIUOZiB2AkViQwA0LKzjaB'
    'IACthJUc13tkyoOFHVllYIiUQYNMmMLuSpoEgVkxDkgPuIHqk4xbyWIQlGxVHOI3j+M7qz8TVw0i1rhCqLgAFgbRuCgrBmYpaphC'
    'DmRk24L0tG5dqhAqxW3rxCVT6d6uxTw7zxY4tCz1AEmzYW4QDUM+GABAEaEAAIwlIXyb3bWsTutAKNAeImoVAD5bxiIl1SRcsh+o'
    'ZyWxZIBLTJ/Eh+jryEL2QMmHCFFvpCiJgEDEqUhslUbKM7FJIkXNCQAAAGCyo9n4AGoxqYxY07V79zmuMSnEyDzJGQdkh6xqKCi2'
    'QysuB6AwmNDCTpNItoBIApAavBYo5ZIjgXchkSqhIKXEO7zJkaEQHizkEEGXSBJJ1o3eZQNIW6mdUw4jFUlLm9kYtDMbWbfYuBNX'
    'HvesYxRGPK3EaDBrqsIQXDNrHXUs6iitnilnNTwD0dIWHk3ZKEA2oG5FysuADOxtf7X0sUHeWMhg6L1Sd6r+7OacGyFzAmNk8I0A'
    'YxPBEkAX4NFfHeBnCQAA0Q2MbO+1n21ZgINQTSvt+7IvAAAAAD5LBromi4kLb7CHTGPJSJSMdQA32EOT54SoN4JaIgEAtqqRqphK'
    'xhiRGQcAAAAQopicTJTkXwUAFCCrse0wvyte7BVJotTUatXGan7enuyNESU5JQeUHTQK407HsmMRkYYoLZdpGFYwcgAYQ4FCZAwD'
    'Bi0kMNCmuqQJSx4FkCCpZIgNWEGCkQBNp5QjpFxYktdiFRWZdq1lFgkIwYSS0kBTBgB3bABRmKcF7uCkdU3zFACWQmuZ8vTwTBMU'
    '3Wl6AOFQTOGwdOBzUjkJfncg9IINthA5kGfmMxjVZWU0gzGwIANKv0RQFaN572QfK5S7hMbYqI8/ywZJKNQjBgAAwL55AoCCAABe'
    'WwamJ/fFJXnaYg9NbsvU1FhdfEjeFuwRJe8IQr1FZFYVwGjHViynRnEtxQSJvDwBAAAAwJP07sG0JvLK122mr/nt9DaBWpXQbSy9'
    'EhJDdBDNiLUTp1WY4I5EghVi2SFAh2ohBQhX6AhI0mvl0mattRMZhaESeIEJbNwMO0u1LWgYVkWyxFQEjQAIQGVgpimNKwoZSkAa'
    'AxCALNuAQcSoIRC4wCEXxZdj/AGbtCclCAswQMU1CVcWLiECkQWGkB4txyG0puPzWZNb9pR1RIhNT6gR6+/ZFMHkhhGPmZRDO1q2'
    'UGiHK8iO2gIkK7BDAwAAoA8jOwMAAAD+SiZ1T9YmLsm2xR6MzI6BK8lq4kO0oZ5HfgAAQLJqUoatqmJyVSVikGQ+AAAAAKBCCgL5'
    'xzbEHG1GWgQnkbvaGRUJi7UjietCl+YtLcezQ5pfKmL60BVrETpRoxVgGxE09GCMI4QxtgmQVxZYKLwOZoC1p81YLTO1JCGYFCjC'
    'IEAOsWDJDtRdIBEAHhNCF9SQ4+yM+jiTxtKyTBbkHJAcCKFS05VLu0sEcYwEGEpICQkkxNaKnQYYREYsNAJE0FmWTYiQQo8x5HEn'
    'EEnmoXLAYYBPLJ02vOp0omV9W56vpanolDu8dkRFmrlyBcAgW4HDxpKFdkaW5Wygu4eAnz8yeuyQBB47JokajUn6wNuEPSiJJSMy'
    'RWOSXvhCPQ9fQF2lKCPCrDRSTkxieMEg2mMAAACwqJg8JFdlJ9fNmnNUrYzKOmZLG8NKp2mCkBgRgrB3sCZcobqhJQUOFRmMQUMp'
    'ABcgjAMGsC1s0jAwK4hScCCleLlYCAuQ4hgRe0ziAjBWCTsKHINnuGnjQQwJSKYCg0QHsANhKQAwVmxkcE/ZDY46e62UJIYqtWDj'
    'xZikBztJaaq0vpeEkMqAlZ0+9xkQjOzTJwLAjIHXrXS5b5qm+74jTovvG7JxZks7e34/mbEAfBkTRQbARIyDrvXrZzlmoAJkWCoq'
    'h2OvzilgAJ5bxrol1cQDN9iDkt2y1CkplvzAF+pZyYsM6maiELHlqjRGKrqCxKjfAQAAAGbzGjVWi15BrI60VJWwUmTbqo2lVQsR'
    'tZ1a5Fkx8xmUwVDQwDQRVhqrCYEkLQMExqhJwHTMCMAAELRgxBKqXAVlW1SIy7YHESKwgbRCSwikKFqc5CBs4az2RE2atjMLCG3j'
    'EPeUhzBABnsnU0YFMBDhFCloBC/CREDBPAtQtDdGYVBjSSUQI2ohoWS5pfTuUJySCUPogoOZ6RAQF/VH0/r3VOVeLNpevbHnYJlS'
    'AyADAGjxAvWtbfkGALCtymMURQFUAM0/Oz4gqGkY+SooIgkjf76TfsrfAz5LRrRE28QLb6jnklYyAWpkW7zwBXto8uFacnMZ05FS'
    'EimKqCeLxFbNqkpsKuXWuQAAAADo+e+Xb7oz3emNODlZ79NypgestE3GYGmTYFmBKBVk15LTY7YQLESwiAm1GBjU9ghZCoDCwlLc'
    'lEFEhfBZLSuORRQDBkcoxMs4CIvIuIlwHAqlK9RSLoZJC0pmgLLotmIBWBgpHWVCIpjMcBo68tvUMlCb91k1hK0umQEJhUmDZwIL'
    'GoBibFq1i+gcx6bnJpUrRshYkbD8s52JYYsUolkXsuryjMDYRHYYYJhB0uvr+GsOi7cncRDHxvbdFn52x9osxwFgISKqq+RKMvZn'
    'slvFN6sAnltmviTTxYP0BntovC1jU5Oi8cAP2IMjzyJlzBCETAkAsOaaqZosGxMoHo+gAgAAAMSSbUxh9K/emgfIRgAlGjQTQsoO'
    'LSbr1ZDzcqzVQqWzNdKiKdM0zcKEUZFaQgdBwWoIbWCsQQgVRUS0ooEQGxACrJYDDAiDAAhLUmhi9BmlMMihJFsytmUHic1CXuvJ'
    'CMcJtmCNeirTVqFaMQBr10KeoFz1KdlkvJDG4vGxslWQYxQQOmgJSxHPATtNLgCFgAQ1GRfwaOKgIXOYM75U6+WphiUQO8AYuuaa'
    '6bWeL81EzuwwThv7a4tGJ+jpcDo2gBAAMbYRblIA3ltmZgzV+A1ftdgjJbllanpMFOV3/KiKPSh5g2KGyIzITJDBeaxAoS1bVSwb'
    'Anfg7jMAAACAGCLrOHnQUEO2g+JDVKuCOzuihkE1MuIZWbNKP0slIjA0CqPLiiOHDWIUuGxGgIqESDByhRqDldAAE9oAjbEQXk0o'
    'HKH6sS2f8K7wOjQADZEFWNmUxyFuRK0o4wSgnIxKqtBmRRsJa2oK8LK4YALejEGCdDcIGkWJ5HRqJ5X7lqoXSVAIKWUqeh1GigaH'
    'xkaY3sNUBNdn3aCgY0iVxKtcGZo4xCEOgUCWI9uvSzZeZW0BvAAAEJjIIBkkrCchG5EsFqqKYa8q+QgAAADWZxtAkgQAXjuGPsX2'
    'S/7Ehno0vR3TWmpeh/qJCfVU+pyCqRkmW0zUBQDAVjG5YqoqBRJCyBsGAAAA860kq7H3LJufAakPIEORosY+WJUr+tRLRSj2ksPS'
    'YpRVQyVPMMUKCtu7IER2KkS2QPFCGGEgFABRE4LxkmHaBYic7Rc7JoWxOpw21o5ViIBF7KQsxxCCQFRjBixiBcbE3SU8q0NszDZj'
    'n7C2WLAQQMMqN42EwEPU020QWQYCtIK0tuWCJgGxyskyoQOHWqEsxgtAaMsyTkQ08zkiGeELPlkqxtcBAELriChGyk2rkz5FgH0/'
    'CxqADwsAkIQlWasaSZJQXCa8TTlDVUQgkdQm7zbdBKgb2HL4c5ssAL47ZqKENgmfqrdZWs/G3jEzMbIf4ofqaS2qKbmZJEEvOSGA'
    'uyab80jJ0M5oTgwAAACi2MC1T2KWxDJkGNTNEi8RAyeMLomi3mqK1UgqQuWRui/gkFASFSooF3lZHgBWWCOryQAcYQNgS9i1EAJC'
    'MMKsbckM8YCVDiGKLINq/DkAqZaVBivJnmBWIqYIMe0ASDlMVtcAAgJKLWUkFVRbFsxorVh92PaMexHpQ+SlpJsksECLjaAiWxjl'
    'NN2ItfuLSA2YblgkzepjxpUInKZnkkCCunWJ1npVUmCFgGzvN5Y4MzASjQ036ObG7uzfcPOBGyNAMQYAgAA8AMCyjGOH8t546LZF'
    'itXpyKJVYHg2xnr2kwVGALbCSCgAPkx2vsTWEl/4AXswLCb7mGJiyR/4gXoeuZgkbVU5sVWpNCJoHgAAAACYgsXJmtgk2XBosoul'
    'PWRWI1sGo1OrFpqRWs0xJrEcyNPWpFOE1a6I7WotYUsRxriRsY0cOWKyJ8YABAaAsWm5VDIrWACaFMajIPf2hqhCIyhgJFhDISiQ'
    'Knp95XkseNtv+QDBAHQ4MIKGhBbEVIjcWnOCOHBOmCtR1pKmBmpCCgvSY5PEQm6GcrK2uybc6rpJkAjFo3sFKGAQEBphi8v2wYl/'
    'oxUXt5YsAdiCNdD1OCvxK/eILVDEAsCAELG1ODBYtiz3SIamE0fSM4EBZFl+2ilmJAAAAADeS6Z1ylALeFuwhyW9ZVFacl8s+Fqw'
    'h0qeCWoykyIVAABOZMKoanLGqEShQWq2AAAAAEGtxCEZjMWNDQAViASrgy0hyeYDxVVRHBnGO5H62oa0XcA2c0J3GMTGuRiA3W09'
    'YLrBhsDGTBjYMMhIMQCAiSC0wRYCygqMcAqAaTtIRIkAMLZA2KsbLFhZl8J6cDHRW6znqWZIrNu0/NCZifAClpguyBCHmBFtHL/X'
    'Snqh4iwEjBuhN5ehq7pgCGONCZnKbEpLAclqwJtSIEGKMhICSnpJsEEAAnaidilAyIsQkgEu007PbaK01E+n9itY70UGsAUAKIpD'
    'sJDAwQ66dAUY/Ti8JWrBPr96F/vIlgCeW5auJPPGh9XTQj0Xb8vMlKRYvCxua+zByIcQM8osqMiCIJwwQ0mwVaWqqpwkErQ2AAAA'
    'AG2B+qHxdEjmCpWWWhNTviumRBhrITWGFSuYefltVu+EnKwwYG02sgGsIAolgWxpwdKKZJAAxHSIBKAQgwJWZLCFlYS0DEEK+1y1'
    'AMJqGSAP0EoFwBRtsEyKflKEJWeAYZqJo0A2b8KUu2/2WlGCSRtUwlHn4KaYgEzaAGCXw1oFnhXJ3SpaMFrQBa3JokiQiaIu8J0k'
    '7wp/Ox1WYVcGadYsfVZHJ/VJtVZbp5/l/gWenjhpQYIFQ2gbYSOBJBtFgiWwhR0EkqSimpGKrAyqWTn/K08ASAA2AE9nZ1MAAMBa'
    'BwAAAAAArTaTJAsAAADblM8vTP8M/xD/Ef8C/w3/Bf8K9v8S/wb/BP8P/wr/Cfz/D/8O+Pr18/v/B/z/Bf8N/wr+/wH+/wP9/xD/'
    'CPb/Af8E/wH8/fz8/xL/CP7/B/7eW9amxWrjgSfU00huWZgaq0184IZ6YvyIYCpTxEQmQOhZK1OcEFBVbFVluoJUS/oVAAAAAOto'
    'Gp1UdlVs0cdc2vJgcog2mBx8Uq5lwym1BI0LmhIEpZKRgzAMKEGMTQOwIKBQtJSmsOxOFBpGBoyILEBGQKBpU7aNjABPGEUESCxX'
    'uPuIB5ERA5XAjGSNDA4ZyrPEK4aW2rDEstNIZgaMwExXd+yKTaHpXEcVpWgYARoIBTDKMCCXSTBJgoEONrWElyTZSw9kT2MSE9Bf'
    'I1qRowtcZCVBGGQM0g4DgMDSDnjFqMak2+UGSmUEhBy3sANrDSxVTSQVUdVVamTRPJWskuaZYEGwGAQGwAD+SgasJtWSXqKnRbKe'
    'hrVlLGuSL16y20w9j/wAABIZwqlTMjmtFqjisHlUJQ2E5A4AAAAAKCDgJb5b/fQhxHgZ7+5Vcrhwxq2hYHGpoXPsBwZyVzqaJJWG'
    'xu7ANYMdEHocW2SDAhtUBsAiGAtLxADOxYgZEhOsERozWCOCJcX+aIIKUmGLAiIydH3dxkoJwNjLYOdIQ0OmHZLKpefB5M9qHW6q'
    'VfRqkudt84wkZsKRWEwxAjVjdTsWySQwBtG4ulcgVqbKUwV0l90tLcYGkatHmYYS0NNSBImke/ZmKeA3MN49th71bkiIRdrwrzrM'
    'zDTCmCijOMkhJIGkMJRWObB7gI4BhAMrsMW7tEMvDhADvjtmsiaPJZL908jYQ8XdMpM9yZe8it7W2CMmH4JKZlKElAIiJqsh0zZS'
    'pZyrkkaBrycAAAAAzdhW+xCNxGSjbySr0m34fZZxBdNIR48gi+SLgWpY2BFNdzZvPMHSrOXb2HnrArQWMIigF2NSkGgiSW0pGxtB'
    'yA2KWgEM4Sq0IldiXG43NAYk56yqlkCJaSwAQDVBCEFCqijCFffsVjitUALWaXMWkamrRdK2bR9fRM1gl8Ql1KyGhiizp8oBGRyM'
    'BJowLFCLRMRd2GWWiWAq7u42vQCZ77mODr58MWTFyGdkIEJbAEaK0/XOD0JvPNlfrTDhjLenR9owAnaw8WTbboHQtkcOVUBAeXqA'
    'OrhWAABeO2YixsTEpfoxop5NbsnUlKRYXKIfi3A9K/lA1JGRUZEARG01FWIttpiqqlJFaS0AAACANUgNVK121NEAJpssxu8m/tiY'
    'v6tl2spEqoaTx7CyOCCECANBEBSOkC2DJEBtBPFiwuuTLeUpiSaQA4eyRUPosDAgIAGDlkBAoD66G4pSFvJAJqDUiFwxTqMikiDS'
    'oixYlTLgAgWRJFPuG2nAETKzJokgQN0iEmNcxZzCatzqtteFhaqSpMBmVIbGiFwQLcAmseXAYGNNlz9TWticbERDvs93zl66xby1'
    '30UH6I/aoGARLAhRNf69zmyau6qgKkKmtaK47CCGkG6ukVg2AH5bZqLG6pIuPKGemdyWqSgZYkF0W1PPTF6CqJMZFJlpG2Ow7GDT'
    'IERJvwEAAACgqCYxoUW9WsMg0Tw9PYzlji/s1NL35aJ0vxzYzKED9LDhqGVvUO3Q7HekTHe0aMGsoooYq3GDrQ6wmkGADEAUKsAS'
    'IBC9odfs2IIQZLOEGiMEnLPuzUwEkIXDdlZKYlpQPRZFkIQRKZpmlqvBQNFRKAglexyRxl3rO8UJ6c6KyDKGUTIKDCmlsqNVdGZ5'
    'b75GdDZV05q1WMgFEAqDjYNoBSkCRvimXkwJBl85V7bTKBPOGzLjIzpj9uEx3gVMYLUyevZ3YFWs1ZBk3FQFQESt3NJhl4Vonu69'
    'TQCAJAD+SxauRdsSfxHfUE8jvWXhamhL/EX8gj0YeQtMlTKzlwJMss7Kg61UTCBkYGrDAAAAQELk3kaMfy10E6xiNbItu6HmRcyk'
    'GkNI7TMsDUNETBGidGDjUVAYW0hEGhAUCyGBKamDHRsSwAYAl+wIsCBAdGyDAVQjKFRRw7hK2RBBkpFDBkcWJmW5GjldGNDZrKo4'
    'VURGyErZYdWS9qpGhNWQ0aCmCaFloM0gckjmbqlKjYnGmUAZIqgxFSdT1JgAecvGIgWSR1MJk+wL1fpGcrGthzhLnK7pY0QXIwBb'
    'BltiDcFefUqKjblT2MZtKUAgdTAR1XwR2f+yjMxY9agEyHrhZ2QkAH47xroFP/SfODjXs9LcMXM1Upflk/QEe6DkZtImmBZjpJyK'
    'rWKJPBLmxAAAACAWe7Y2rsQNEqZ6OWtOSWk26gnxXjzmVnaFLdEgsqkjtiVHBJITBQFMTGhKFngHLIABQovQjgAAsLUA43OZ0/eL'
    'bmIgEARoRZZMyEDT2WaRNBBVCBaeW4YLACJEIr6D7UUeanWCqBYneSF2t0MSbfUQTxYYHL+SS6swZRIGOipFCGcISDbBeAG7SNpO'
    'iGorzXUleWikAIMML/87AfsTOBXW2vuPtzPMXNDn01h7I7YxoWqImB5Ckj4AsBRt7RBJcW+yCRXr+dbetiVi22/fezdvsW8TEgAE'
    'BrgVAQCeS6amxs7FpdanCXtg7C1Lk2Jq8VDdJur58E0ysxSyLAPIXtgyW4nTSWwMT5VqAQAAAFpl40/3pe29kVfqcbxQLN346yar'
    'YdjoSDXF0saSFkOtEjJGARA1NXZJg2EcQgjULmATtrEIkhQhGcKKA7ygdNpCahGCQYbAYKxQDYgQEg2EYkFtYcs3ebOHFIuO7Ohd'
    '7aFOslFYsXrQqlRD6NrSfpOMOrAwCAAn/XQnMtB4RRKDsMB40iCAwTCdmgBw39PKzcrQ6ajWYBg9PlzKWO6z+RmW7spesX5dmvoR'
    'bQnNsmimGWw70AvvwVgi9J4XsrRXf7m4wQmeS4a6ZJgTJAdqw1wylDX5PKA4CNeTkptJAizWlqnKNap0bqPPAAAAAKIJNhxoKN61'
    'VrVarS5YMS0NTdPOGkTFHiummZr2bXeigE7KkRRMEkodqAlN2ImHlCz4LrVVpEzAKoggpyafEHQMQGATYUkog3AGSMAIKxgSIEFA'
    'V3XVUggiyAkrwHLTpIxKTSewlUFErCZHo4QcsgBSiHKwTAqpA9BaFQswcS0BNA6RQSoMxIhYVY4LiJFJMmVEbCQHXbJAoS0IibJq'
    'sewOrZaIKYxRgHBXYJvbLAAEAtCbAsiuojrwbAEC5BewCWEDwC4KtkOHXmQDBLgPhGz0JMAQsMgi4yKmyl4EAABAJtoHkFBoAwLe'
    'SxaxZ/AFyYF6PhJc9rEksXjgBntYcjGZwjarRo1iWEkgJE8AAACAylpPk6fno3HaedN1A4YMurJ3VDrmMVmZTDmnBhkPc82wBrOQ'
    'cWgjnUjihVVrdaurqV2P6ddzX7aABCRVxikUmThdpG1SYGIITWhCm2QtgASgsaOEQAoAJm6Ww8WIAoAZxgC6GIComoKIdhLaQxTA'
    'JCTgthft/GxzclGtJmoGcb9mwKAF0oXoFQ+QpidIwGeyfeZsjsZi4uSS01w+GM6gSJLAaLa8igs5vZkHHqzs15VyX2i1Yn5k54KL'
    '2W/8KKc4/ZOikRALwhZAxxYIhAC9cdPZgNb7dn8LABaybQFeXDamJpuTQudrwh6YFJOjiUltElbV04h6HlnC9piDTc1RVUWUkNEg'
    'AAAAgLjeu1q0M0JvxuIMqUrOOrsZY7jV7GTRIV+dpmlUHRYRmvZWE29WFPdSKHXFEh49KySXNQ2rJEACKQc/36cQCkORNoCoUCi9'
    'hIrTZKd3U64YuQxxWbSsTBbuhqkNSqkU3qRyfMOOhCVt3xkHVvXCdE6+Y1dNTMXOQQWKMFOEOUw5jSwTYNvUQNR2Dz1dJiqsM0WW'
    'spVQoWBKSSWdQRhLWsogYQsRSm8rAoDA0YgN5NFReqWwU0/nGit9iMWC1ZO8XNiyALsbIsuBQiFLYjW2rM5tPJnGugkMflumsSaP'
    'Jn/gC/aIklyziCmDNy78QD2PPJOiUpdU85A2AMA2alQVW8UtjzvEWwAAAACfxAz2vL38tQYWgArERxCuOBm2tqBIRu+21ucXlY1k'
    'stIWEvmCx1kBakOF1gJZi8FBJxtYZQiQ3UAkbJKEABpSlttO4dgYi8VYO2CV1QNaZlXU7anB2ChjiAU1UjY99irWNghohMFIYUp6'
    'enrK03aDzAxOVpml5Wb2ADskMeuQpBQ1kmhh9WBJiLSEjUOopYEZBvBjUWZYBAg6WZLVAktYfF4RFwAAWSwGgUg0x+9qfGEdF7Hn'
    'dG/91wAIRTa2Dfa7DAzCWwEWDhYBAMgwrgpmunqwUcUAYhNg/GMAXlvGuhZZLC4cqOfSWzMzJVksFjwlRD0r+QYAgJCxMVWpqipZ'
    'JHCVb2IAAAAAUUEizQ0ZTQxiTDU3O8yKNJYK/pgoMTIuf61uKXRrMco012WZJXIeYhTTU4GH0P2K5VbiA++OoW+Wy5cOQuLCQsY2'
    'Rkk5JvZKBAibyAZAkmcFkICKjOS17bKxkW8oMkWHfKMoG2xIp6NQJG0CDHjKnkqi0khglVTtWWsMOIKewjTYeDpB2Rk44+l2xNU8'
    'mGynM6aK1YYSFDgqbIOWFeIjCrkMev4M7VUEAAOrvICxMQGAVptP8h754hATSZ8hR6rNut8CBsa/IIKvUhDERWgwwsYGcMeAAGEE'
    '+v4WUH47Br4lawerZFuwhya1Y+xqhproxTrM2MPRt0SlNsmsC5hky2xmU1VKwZYY7zEAAACoE0WGlYXAVEysbrWakcXV5JgYnZKo'
    'dX5kUTPPsNBSwyTIzkYIRNxgF8b0hMShIAGpJeygcIQ8S7hlURbhiBUwXiRA4EAgK2WiTotGUoAlCHlv8+lSsTEG3Mh2AxKzxplJ'
    '5i6LyL2ZChugIVuESECa1XZJyALFBMAauOUmMUyQoxAwaBCyM+sJtE+JSzaJHaiR2gvpyUtyYAPe92gxueC2pQiBiSKQ0QKLLwYz'
    'pJ7UDWIKCQt1gQ2ELESyjFRURYxbogAgRQncbf1is+NWBEF3RVVvqQhgAJ47Fjo1SQ8+scEeKM0dM5+aPI4UXrJpph5NHkjaSMyZ'
    'KjJkbNSYVUwlRiJf6EwAAAAAtZoWSe2O8YHIdBhxNsRHixyfncHfLBsZQ+YEO9QGK6KAbRMSiSnZEzaax1pAvyDEsEfOCGAKbJAq'
    'pwQhZasXgM2woHYLFWisisgqd+1dYE0XApcQ6iG2BLgkA6WKciAkhQCHBbYlAzbTyktNNX0vb2AQCE0WUSMxiWRFpIIGAzBBIjcy'
    'PyZFrmFJUpL9ODJLrphfqGo3/oojGOWRVDZvFmSpjMq5CowsCRAd3Q7qA7YtAIY4BixgNuflOAIIZLm7t4vVkWXYgNuEAD5Mdjol'
    'xQTRbUA9HQkma11iYwKeUE8md5okQT9YR1Wqqiqe3Nk5uwAAAIAYBrEEr3Gj0TE5tYiq4oa0lpxoWExXDa0Wy7IZiZJG0imuAAU4'
    'yBACa09tntDbzlrukWiHAzSJNYjGME2GeBWswgIhWYRYiJRxaBuDkIhkQLZthyaxIKdYvhUbYCFpUJBaolwXMh0DAC3lEBcDK3to'
    'GFI9oc06kLSUAkZDGi6yESuQzDQwQwyzYlUPWe2hBequqhJCzyS2TWSDgNMDy5B0MqRVN5mOdXaRqI1kJNkABkkQxLJBgMDYHVmW'
    'LKGtFQBuWpAtLKPnwLLDW20AcHuDLhhdLrKNkSWLfbe2AoCy56YCAJ5bBrFniAOSDfU8WltGuiaPCVJ+GmAPTD5Foqa2FJwkpNiO'
    '4/SMYsmtyeZRVcVIDKE2DAAAAHLorOklaF6lUX0OFdu+0j46+JZhvwhLHXNlFURKkbYQhY4WyBB4OoVxV0jYpGiYIMUDkbzshwRx'
    'USk1QEKiCTGUHBLGLfEitgrRrIUEQJqoKgOPI3pnAwXtGmWpNABoLYTCSrqikGJaaRbaWBKrAxujRMIeehGIpampQDkFDIVZK2Hw'
    'ggdACWkwgAZg5fqTMInIRrtJirR+tRB2BxnGLIm+q7So0ddFT10e6SG5yEZdBsjnfwcf4MhIEmDbkonkyABgyohD3VEVOVj1WA3g'
    'zi23Sl3b8MQBnlsGoifVBM2xUE8juWUge4a2YHiaqafhO1KomQRJsDbDOipXVUp0NARzCwAAAKDoauWK7XjbqtSWMRItQc48TYZg'
    'mqaZby1WjTwXRwUHMGsHYSgCBRGZ2ZJA2KEYg0NRQkIEAMJGlCl1SXFIiwAnnQlRuoU8TI+icpIpKizlAFSEkpFsR1BJAjIS6poF'
    'kxgKkaKSdpgGnL1mLaGgIiBVCY4xnQYxdxN0NLUOnZqx4LcQpC21isaQlISQPvmW7+JZMohdy1vksSQGr3qpxXivpJsuToHJGcCA'
    'ar4pIpsDNsZfAxYyxISyLSPjiNjUCNhhGclWjI7gzQPeO9aixOjERdpgD0x3x5qVSCbphaMAe6jkYsykLdVIuViWDZ1g2wsAAAAg'
    '1kiCxUpDU0jqFauIiqnG1nJM6bp3Z3OVZGCPWhuYKFgRiRIoHCGEQ6AlgbCCwJDLZ7lLXBqFhEKAXQAgJQpoixCCCL2CxlJgFMoO'
    'QykNwgwgV2AQoe+N5gyZT1P1WnEhoUoQLBIM003WAttrKBmotGVkCSkg2HlkslAKaACDir0a/jISAUUJiBXOu7FcMCaHEIsgMHBZ'
    'LDZlvwC4IyQL8PBJQMX8zcb9KhfXfCUUvV+lAFjGjZ4wBgCQZKnTqCPL+PUqQDF35FFBdt/fxwVSXkumLiXpEn/hRyLquVhLxr4k'
    '6RJ/4QfsQfGTqVCPDFk4ZEKPzIybB3JNaTCV2GKVO3CVDwMAAADkWKM5vvVY3p8mQpTv2utlp5ccmbAg2zLG2JZpiqpq1MITNhDK'
    'lNQWshVaoRsp8X4kCMCkNAQGEcjocDkC2gVCiBXsja6EoYxtS6E6jaLwXnqEAikTyQCAAiuoWUIUbdh0K8YEk4fFocFiJfz8VX08'
    'ZdEcYiVFjA1KDLENQK2sghGAF9yMsPuDIaPXgqM0EGBAcev/BH9HzDHkW5WHkwive8EqIRA2hPdBZi+btvoo21l24AEYkBGAtD2F'
    'Ag6+W6auxs5J+FD9Wahnpr1l4Upsm6QP2Q/Us5KXTGoKkSWFvJDAx6nKk01DooGfAAAAACpZuLqxdc0zRlNXsYqPZprVIoaRVT1E'
    'kkym9VjWXc2QIbYgpwJYIgLV2W+zTIaKYRitEvKeiCDB0AWEkAAkSTHIxBFACEEsYdpgTwrASydTCAkXtu4ERl1ATQC4HApsKogd'
    '9kqsigVLyEaCvmGErbhxjRsbSOsTqEEFETnEZQOAYCAmKxpIWSIOGwBWugDoMBAGcCgL67YMlPwYhoDdafQVba42qOnpVHJ/vev5'
    'QsxUrMSQLyKCQcQQABALa0HgFAD+W9a+xbCMT2wV6tkkuGx8i2EZnziqqWcmNxOxkSDkyQJVo9jUZCI+nlLUBgAAACBozbOzWrEm'
    'j+rO1Uuyeouoaa0ZzSExMXt6aawkCyUznSOrMlQ7DBSRKAoIJZAc48GCsiwwOJQECRBKLlACyCAZiF0xCdiwzRhTZkoeWFERA0KA'
    'AHBBRwAqF8nR5/ue8TKBnSAE2IaFVmML0GA67YUAdaDNlLERpJ2XHhiSHUk9WXgScWCjpgqM3iLNJbzk6gAAVlQGWICpt7Nz5e+3'
    'n/6C2EaqEpxzm6ezmwYkW3asEME+iwFBKDkeR+4tARARQ1iqnFkgwNaTLPkjAR5c1rXFVOOBJ9iDkd+ybC02GheeYA9MPghTlR6p'
    'DUQSbc6UMtfKlapSjWBQagAAAACI1aSVrjCE21KdbNeKafy4DDjYj7Uzr4yInYMHK60ZsdkwESFEAkcdErAClQ6VjMomkQmFAEJK'
    'GBs0LBdGdAEJbFUFLAqBMsVIiDgOxTSQSaOGoKsmQkoiNi7ahXolYK0KGYNZg5YKrw5dcSLK60iDClYFxWKt0+3BFrBmUos5tne+'
    'tRWyAVtdJk4DYCs2ACsWNKSgujWB6HSKEJCwXOOZC7cW+jSIhLyNTk0qQIu6f1fV64OeWUGlXlvndJt8cwHu1sWKhLYNBJIIubFC'
    '2S0GYAVbfgC+W8ayJasJig31NJJrhrpnqAXJMVNPRx5M6AUImaZFCHNULjazmeXJs+VrAQAAAFAN1stBI51eX7S7DKjNpGhNWe+d'
    'HHDYN7G6jhIN3BhBrsAZ6QNiKvRgkuwiIBiBWOJANJlmIbEBEQOmiKyUXSQC4wEMNmg1CBHKNl0Fg1ykBAQAoCIGCgeFGJ48JWlC'
    'BKoCQDakib1GXTO9uLOaPRQCtHOH6osSKbBkiGjbiYdxAkkAYBLEssUwXZO1K16AEmzZFvLjUcswXGQnLa75g09TjDH8E2KMVu70'
    'kaSHARygkA6oPGS6KyOjd5rAkm21+wYC8SyFUgBWG2rwvwKeSxayJPeJCwPq6ckuWZiUPA5WbKjnkZuJ3gKGtdjMZrYqEZXMHgMA'
    'AAB1gszk0DDspjOmVRKCIkZSclocRxuWYJZq4lmyZsveTMw8Q3XNgJFwgIVio7ZRuCDFDQlWlIvMinG9jwpZF1Kj1SBRWBNYKQxi'
    'FZFNENogrXBBkKQ5etONgBWBaFE1qJpVXg1sJ0nUiAFYSiRSyhLNQX2BKbpoOam1S6Yt6LiagpDF2eBqwURAL1AypgZmlkZlYDXu'
    'irzSlD7zeepOrQD6xY7SbvyHMX0/Lvoy+rRr1h7NNOPLNtFRUx8OsUEY9glEaCm4USBAdtwWFkat3mUAiOxsyPzoiiECCD5rBm5M'
    'XotfmqcB9tBktgx9zRgTH5pjhD0w+RDUU4dQzVxIVlSi/hopnMyAqllVbEUagvwmAAAAAJpiq6xxiH3eJ2uMlZw+lJws1rGSfZ+q'
    'Mi01m0EaMFoSGbksBXKD7FboUADYIlGQhXESwSgDQiNEgUB2kSyq1NqRIGYz/aKLd6bkFL0SxVFGOVMKKdVgs6aWlXaTRjhVjJbK'
    'sNsHpYUgFoAWZrDoYXqtWJlNQ8nHYzJnsk2BOgJQF2ZWD6ajbEChY7lAZYNKuJwQwqLATOnffO93HVq4rSdoLaYQetBjYNdynSsT'
    'RXE/0Y+7EdTySOY5t1e2InpGVFRERTKhEgAAQLPz1YAd7AJ5JwB+O4amhnaoK46Fej5aO4a6xtaSX7JjwR6MfAiKqSGUZQCIsmYi'
    'k+jHyFWJrVKJk8IAAACgNqmk8U6uqZ7BetAUc6tnqptQWLFj7m2aFQMbiNIemScD2r5PpGdGL+gFtqEAHBgTEIIQgaGTSCCMI0Bo'
    'pmDAIYsEjZFs2rYS8IqKMIwlYDfTBUBSOCcqzwJpFNJhMCexFb+0ohK4uo1zQDgUpuW9u3XxPpeol2WIrnRWJFWJ2JFaTEwQCWJT'
    'U6C4MQA1TDBJ1AKKDifBlgxIrL7ry7Fi/426VeWT3E9z1fXbjButF9+GtzdBSZe0FgcyMuJGuA1NKEHY3BhHnjUU86m67QIgW4QX'
    'BSgAXjw2tSb3CZJjoZ5Ljsmu1Ay+IDlm6rn4YIIEhDzUZGIbUVUVy8bwlEfGBgAAAIAaErdPrDZnS0NjXdCEJrX4EzJVDCNHmGph'
    'yz6X0IYBwd4FQhi5QdMNwqApHDOAkFWrEoGwDCAC5dgOsHG0rcESOGyYdSaFrdAoQ0k2AKHFYIwEPYGsamyYFoPboiBktaWI0N0g'
    'EmK8SjE2KUFJhGEZwJoXJTmIQQUmE0KBqixzy4qeBVgxErjSGBKveGAt/iGRxfLmHVTvQBBzw0Uy3ZkkG51PIVm50lEwpMkzhBUH'
    'yxgIpLBRvMEYsxoAANmv9mqZjIua+1W6YO19IayIQgxeS0ayZYgJkg32oKSWDGTNwATcUM9MPkSo1JFBVZmZDUJ1xhMS22RySolT'
    'yeDg5QwAAAAgagX6CutTdYF5s0oFs2IzqgJqWlspU0xNTHAIGRIhZHVFOXdIioFxbADURsa0DYzHEk9aAVYMGQ0IaBnQGgLL2oBh'
    '03R7BGCmVyMDqCESxx9KjdcGVgyIG/VsEhsAs4QdqujpeMoxNoqsaGPQXWYAAPq1cGloo8kIWLNwAzUgwg57mJwRDKLb25Ql7122'
    'XZtuPAwYPsp8hVm0uxIGT3uzDaIDIJtYCAgQSBjSEML2+PiRkRCYSBGS5NC3yNdeCiQjCwAsyzEItm5I0MpYHlzWugad+MAT7KFJ'
    'cFmLGuFLuERvC/ZQyc2EaYNN5qhiq1i25BGd/AAAAABQC1KJOakNODbu10WIFLfeVMJBkFhCpZir7wZPFfU2FY5luZd2EgDb0pJF'
    'NSbCCKVjpYMRmDaWFVE2RZECpwsUAQg84yDoYA1sywgQLMZGJEQQTckiV0UIMqZQikoSz9pERICQJVEYxYhylgHixEPGIkRyx9PI'
    'ErkMWWSTNbEGC4lVFC/pTRexAECRYDDZhiycRIlwYIOEodycPfA5Q24yFwE+vbml6bt2PVnDm+mkrnefGWB07XZCy0aIW0I1ogl4'
    'DsBBEAVukQDgGDuzIgKoqgJeW8asZmRpcMAeYZJbprJmrKXAE+whk3cii9OIKDICspdsK1tMVVWSBB6ZGwAAAIDJJTEtMe38yknI'
    'BXvaOBwGQxXSetUjAzOTzZhwFRUlDDciwgpiygbDFcRG88AEcMhCGBocJpByBFUCIGxMNBgwyLElg0PSFQhiG2DSCPlmOZEZ2Qmh'
    'Klw4RiTQQpDudhS5XJBBUlE0VhJmhgDImY4MsQpIpaFj47KV1QaaENeoImsExjIARIwhMxEAmMFMSKngc+lT0GTOQ896JZn+f5zW'
    'H/kGx87Pp/u+nlEFRHw5FQVGbcyLAfU0kqwbLNu+7XZhyQCgpCqayhpRRCQqA61lMAY+S4asJK+JB26wByWvZMBKhlpcOGAPil8B'
    'ALZRmU5VJVYNhGoBAAAAgAIgSNnKI3bEm1qVfQZFRAhEokNnsh/5SObs7K+MnciE53IWdndmU9XbFI0AhEAQGtKuMkY75GRhDKBO'
    'rRLGYhGjycYCVCFGCDFUmcVSYOMQWTUOFZfYAiNEt9posTd0LuC23QDpaDSadKRYckARizJtQlZ6yXINcjBTUw0LgiwUJp00Ul6D'
    'NQ4oVgFVBawh1aHDWU8iMinYQzEZiDJtQAL0rFJ7Geeph3S6kx1xyLai43U1sxJJmzUo9XEPvO/299zubkHMiLERAI5a9h7F5VA9'
    'FhIPflsGuEbUxIobakd2y1D22L4g+JqpZ8V3gJqIyEwSWj32rlVVbGVGQs0ONQAAAAC+CWLTnXuIWVVbVTNFindvXjpz1iqqDEtF'
    'B3OwySdNVFTM0lSgPaKNtXVcEXEWRzRNRLt6P5C0YgRVJKAUEzVQgm7UtgcFwUAECmKCMKwQE6SbSQoAxTNYjgCgmj4aHE9ISAEa'
    'MzqRa7JTMIAREbfJ49UgJ1atKYctJg1mANYC0pjGixPAssuQhKya+MYge4oWGGl4WV1ZwHuSkP6h9HiqMXnKJdAK2n3GBDvLBj7k'
    'R4QS0oegh/ShDCCwCfdgS9j6xgjJ2L0yZ/cvL8ZAaEkmajlk37IsgywsRzBgAL9GAN5bpqxEzIkL/zQdasPdMmY92pa4Sn5M1LPS'
    'N1JOCFGSYHrMYmcVm5gixnNLiQEAAMBEMWKfsSEN3nhUulohwda0wOjDTYY3JDePsLbn26J9ULKiYQBECWEFJigDQpas0CB343EI'
    '4CtcnQRBoxaho6EAOgAyiqbToaJYsrOAhZZCAGjAFkaOweOCznYsujYpGLxW2ByBZ0IHFHHhWm7PxFGLsocSZcjgAkFVNhGzJtN6'
    '10iQpO7qrRk+BYpmIooCFZSza5UQEkIuVbGsZIZmZchzfj0+8LNiI8lgvaWgpqC7oMAD8mK9tgE9+ctWSAiAtAmexN7e/ga7KAQA'
    'RxwAoBu4AzRtBQoAPlvGuMV6YxX92GKPHM6WGS0xoqgP/IA9ePLKQFlPIEOaxeZii6kURJWiAAAAALzXnhkcDELIJm9QNM8wLNcr'
    'O4ZhWmjgLlFF965I3M0EmEAsB+yKrpDWEQITWDLYSElAJCznShTvdo5ZysuiqRUkyRhCAYlCReSxwCoLQgMxBlNgISDAAjsj3IhA'
    'e91yi4WEZmgZckGAq5gSZjSThBqMhA+ocokRWL98bMCIAEBmpNRkOpWIVCiFNgFuCgMVlUnK3CXDRGXcVoZM2xuKRHtP/GDtYZAF'
    'QGz4v/ftE29jc0bamNZ7vgcAOCqBUFeyBPoMYCMR7p4NfjumwsfEpb5oB2oluWQhY6xf6gduRdST6ZskK4qMsgLYZSZOpRTDJDpB'
    'vurwDQAAAADECEQ05iFKM0HV9Wq36ImlsdGmphyGMRUjmNXIxLUkawscsHX7CkO5AYOIDRBkRwr6lBBxwrKIa0JlJEABsu2QSCFQ'
    'CgQa00EgyVnQY4KhRjGyIHkTb7lM6SBMJ7IA2FDRxt0v5aVtDw7XwUo3Na6UQB0NGDn8M5wSSAmtZHs6wPW9TibIFEv83kEOW5Jw'
    'UK/AWQz0R0f8i0SmlWUBhicsYYFghRVkApBXhDG2jUwXAHBoLsgykHtCCjDSLUEbDbAMINmX/TfbNgAGrVoVWB5M1qbG9MVDyE8z'
    '9lDJMNn4klQTl+Brop4VL5ZY66hRudhUgfDp7AIAAACgoGoXh8hIm9yYzYYyDAM560u1M1tZwjGMXN66yCDPwnDTUqUgKFkEYaQw'
    'AVtmRSAEwCyBIJBhQmQMILpjIYQHYeEVADIDWAFBhJFxKAlsyowKHAYeJge7AzkHmZUWZDWjIpMuZ4xYDsnMcRvZvAzPeMkSJQyW'
    'TSvMEWIgCZTsAe5kqBBSkUEAClAZMfcBXkIzxAZSIxysIMCAhdLHKNpHpmEx88yYyPQxTToOBgEC+B4Tba239Ee8WyXr4RQgySHW'
    'h5IVfQ9vRZZlQBLSEReqkrF5JD9fVQA+e6asRHjT/yJ+wR4UY89AlMhqlk/cUDvyDQCA2R5rjWrmzAxGnrQOJQAAAABYEAKg7gcw'
    '62+tV1fNcTW7wK1P4vzVvYRoKx8ufWVaDAuTwVbOyFlKWUbjxYYkIHIUrsgaIk8MwHhAsWQAjNJUN3RVDwiwMKsDO5SEA3CxuAlA'
    'UiGskDGWLCQDYNQVCm+wUMCkSSlcAKPwCEMf8abJKuXSpmeqs6NFhPFBSLSCCiwKMcDP4wyKAshOLvACisUQREJgU2zIjd1wvpC8'
    'x/v2u/BEDUCZw5G5FH5zdq9T6axntmvJgICICKyx11NGRgBm3wD1XpSXxM06sC0jzE4yCAYAXlw2viVvC3hCPSspLjtTImux4gn2'
    'gMnNpgkQbbZKlcaoKg2Ee/IBAAAAoKamMmcZcpOPHd2MKL1cBZ23z6itQR0sFUnWmLHGRemSFXeLOhb0Mab2LDTWQIAZYAmckgBA'
    'BkcTgVHS4AUyT2mkJJVsJLyIUC3RixYBSc4ECCFUEMkSwoOdYKG4GwW5hm6jZjSsGIe9I64Co5FhQiENM0wHC3TZAqCoBUZJA+62'
    'UykTllGXaENoQ2MBXZVocCjR7RLCFkgiIOdI4jtFjPpa82foMVxnHY1bXtCpEwDT5xwSS4sshDBWGNsGAACQO3J7DTpRCwcAwOEO'
    'BktBIAkAvjtmpsbExAsb7IGS3bGQJSYOHhhgD0ZuNnMSTG+ss7hTVUoVVJInAAAAgETUjX5NpsbWMucIUPMKhsOkZMt8GjIMw8gn'
    'I4taVQyjJCAcFIpFSyCFiUJMWKCOAXJBAIyT7JgaQxMQQWFKqGQFkkR+R7jIa4cy99ii0+4wgtjlODHjm/laC1oAcjDpKUC1l9iz'
    'IBkiQQAGsyKy8LRNJY1cUXUDUACs2NYy2KyQCymmpBW85kquF8IPYI2xkEUzEMXI2DLI8ruQco8Q8WaCa8+YuU72ruL3u4kQX/8z'
    'cye3rgwWqvdqywKQACMbY8mynywAkATedpaQg72hunYEhz5MlrEktYNF8DZTz0qGydKXmHawCm4z9VR6s2MSSNbi8FLlxLAhaODb'
    'AAAAAFBVxbHJbk5NLGLWSb26Eb7W2GBYJD6bmQyGbNudYWTC0wyxl7QKgkblqDQyoVeFU8YILBRI2NSKV3lCJglCYVQCDNz55s2+'
    'Y0X9YGSIUZgCnHS5EFsOI6zqDlJNd6nINArHg7rp1cKOUU/abqtMCEUYZhMLrxKgiQB8Sd6VeZCQW+iR8pP3RgiZfCEBmBhLsrDQ'
    'tANM7ihTHJJrJ1L7XXX53XTp0OruXHzdN5FDElLh43fPEE23XkiBtLMAANkZpSo3nh7b61YzBAB+tpD9BL5bZq7ExiS9cIM9MNk1'
    '09KS+ZJeuMEeMfmAyWkZWmWQkgyuZybWSiNVsSNGYiD8WgAAAACrIvLd5oTUCHjHz2rOEMyVsjHZk9MsGRl2HbcCpgEaogwkEeIA'
    'G2KDAggRmJYEAkLksRoAWJDh6UlchImahQIz2uRlVSCQwKsAMzawAAASt8jBg2AcmQQF0ypMNgBBnBWFWXKyttAg3B03vpdVKxVX'
    'yd/aPAm6G5RVQFADNkGuDlDQyWq3ZZQCSEYJEC3gr2fX2uddezPN+3wmgJPec4R5cWFFeBJY+iCuv3ph7c9EFF2P5zOAQFZUGVQU'
    'EWwcbIHVify0X3fgAX47hqYktUNbJU+oJ6W5ZBxT8jYJF55Qz8ajbC4AADbuNNhRxSlF0Zy7AAAAAABLGiXYE0acsjaSllkAPaAc'
    'q3rlLyJc3PW3nVyWQJim4eTvPUi7DTfUFJEjOApejEkV/7QZ5ojAmAlAkgAnicAs2KcgTvK5bRlJsOsFSCtIpsNgtHSm/XHRnuKV'
    'ptwukRZqgKAKaYlIWxUX48xVU9V0MyyoEwOGAYeQuTYxMKDWDFionTRVxEoynjxiL66yUlPVTWU6JWgwmllXWg1MACHYoNhfaD1z'
    'rf426NqL+VhiC0JCsrwC7MdX3mAVYJCRZVgRgAlsAQIj82QhhwjbcAlj1FUIUe+xLGGIbnb26erVkqEqqt5KJmHLEAuyrwV7RPG1'
    'jGjNUBNUXzP2qJIfAEBGSknUryYxB8tXVVUMITyp3AUAAAAAUAEhjyZG47xgVxNhCrcRYRsJ23OiwmJcZV3S1dKcMcMxlkKxmlCI'
    'KAochBFbkqETOGEgJAJbdNC2JWIgSBGLYiw1SFIMsjKJEQwUQIS0AcEQdzcaypSIXwwMyDCGiCANcAUFcUU1FU0MskIjOky3KrsE'
    'QZYhYxGl5SwyTS92LQiMB5hs2oCYwiwYSJfUVpS4IgrpkyxYg0g+ZXncBqVCGO5sqK6m48qZnY//puM+E4fZtB1zTNsBAIzoggUy'
    'GOACQLe1hHI8hCgfdASVF+aJqN41hWsAPkx2vgVdfOIN9g4ixWTnW9QXv+FHBXuU8UbGBog2W7G5KhVbBu4Y0mMAAACATFqTJict'
    'Tfa4rW6aKq5mSvB79sNR6/W6aRiGa/am5jAXZlGhRRCC9yLvJmgbBIQqUlBgCtOh2hEpBbaE1AIYgFDGADJNuEgBAV7GEAGsBTAV'
    'oMGGaXIELIAkDVAGiQgmhcvMMCFZarlVgtEsrqJjWXl2wyEFuAQCSlDQSCyaCaCD6gI9Y6OwpbHR0h7BGAMyIWWXAlmSZMnnKS8p'
    'uwEhhifqcvU8jGRHoZGNBRYYgQhRJKMc+lw9KErc0S3ZcixjEwSxJVRXTkuCqMjYahiGUADeOxa6xtQkXTo/ZuyhSe6Y6Rrriwtf'
    'sEcUbyItiHaLfaTJ5GpWqYTMLgAAAAC8OEiSZTVJ7MZQiKbFjFVBjH7MbR4uwbdhsx1D88yuYJQxwiA/ERiNMpiholiIqMHYjKBl'
    'JIETTEa2V0jRCxZo4VPghSLjAHTipqDcmjZs3THEAykT/uSlD4lkOZpCQGETSqSUwEBoxLTe4aIAvWh+T/bJsZiHtKOZFHRYsmaA'
    'baiUR8ci1zRBp0FC9nQIiRONxICBZgQVgGMTWzYQAowoNak6Uxr/0nxaNFl2mq/qs8gx+s9X43RY4SrwNGiBBKyIkEIB2vezILDk'
    'Xa/HTsRKJuPqpiiD2osK/kumZkreFkRva+xRJbtkqkuGOIA32AMlb6SYTJRlCGhjpiqWrckkYpD0XQAAAADUxsF/26M5k5gEM04U'
    'rY82Mr3O9NgKcw+aSHRFI6HRWiwHilAOm15hRxibVXGYlqMk3VGWrsjATg2oRwgGOcQAmDLGdjglVegGE0sAoQgQnFxZJ4BHYGDp'
    'wODnJdi2MPmqKxYIjbWUFrqsoem2GycN6nVNdReAanJZUHTRKlcgeDRL0IoapZ+Unq38WgPeiJACNTpn+JSRRb6xwSTPxOGLeZ9t'
    'JjNtQukbL73UQlFYtolqs38AAEByEDiCZYtKhg6IPifAIGIg7BVRXf96vwpPZ2dTAADAFggAAAAAAK02kyQMAAAASVYfM07/BPz5'
    '/wv/B/8K+f8E/v8Q/wT/C/8B/wD9/wT/Af8E/wf/B/8K/wH4+f8C/w73+f8E/fv49vf6/wb/A/j/EP8D/wf/B/8T/wH/FP8I/wQe'
    'XJZmDLWkS/a2xh4xCS5LOUZE4xI9rbGHJjfSAtG2W1VVrmZiJdrOBgEAAADUsGjNZmKatbGj1WLNoSh2S5n47cK9+vzRPJHn556b'
    'BqgoUxSECkQqrkBhGiBtosACAxaICSwLhSBoRthIDSpCh0NgoaKxIQCMAyEa4VBYCLDuarWBGtK5JqpSZADJTSGPckm84tWochox'
    'IyymzIglF1W1ody0SrNkKXE9l1izsYZMRNykoSJsgBBTIIUrcHcQST3RjYYc0djYQkD+xNmpYSd7i/fJLv+fvnqc/RUT4vNuyXau'
    '6OtmgSUA4bjyB4ywbGO4BclgTFS37fkIh8gEwfMzBB0DvktmrhcmmvqBL9gjJrtl5lqkL/0LX7BHSl4QRa2MyMTGYatqFFtSHeXr'
    'AgAAAEAEcfVSk/QyRoVBRazki5lFxzLKotsUS7OtxdJSTMXMUFogFiYOhH2EQAiTe2QWoehggUiSjIpXgR1IAmAKVBoCQmMvEgQz'
    'K0KGAQAroVYGwBhC7AFGICAinZ4SaykBeYQtQYWUiQJStClnF9PFJAMBSOma7AoJBsC4ZobqXCBikSiSSaABELax5DhHUYYpSQJL'
    'CBtJj7goRaD/ECCQxF7ZAgxdYSNBfOcOwVfri9P9TFmIhw84yJr+OVQo4yAIrCAqFdED9hqWsrO7s1cB3ltmoiVrC/iCPSjulqls'
    'yWsBP2CPFm8mdxO0sLVsTmxm2QrElswuAAAAABAlsduUbHN2tkkSSlEjDztvLq2VWXeVElG7MyzaHkEpy4QGImplZaJQE13NDrcM'
    'YdMDmXmhwMbThhBEZoAhEVhyroSEUKKIKYMctBEgQCTjN95HooEiyE0QBAuLrdYQGyuZVZkrzdK51Go9MLAQAU8+bULllYy63BiH'
    'kxGDCk4eL2W2UJgYMFkSVuIAMNBGDsFINrpjTBCnkGB0TjRQu9Hd72JbbFqAQVIXpLlvBd9ABukeejGSpBu1Qr5FoYQAImFjpKKQ'
    'r4a9oevoTi4H/lsWcYyJJXwobjP2CJPfskktmTZeuMEeMD6YNAMphNqsIWxVxdZkExvkEdIvAAAAABBTbA6u2hMtdt+QBmpHE+pW'
    'iVcPTjOsOmJ1tEbHyBGUOly1dliKgDcZJ1gSARIDaawWDowARCGjFQ1gOgBAciduCZYwaoBaKclGwhgf+FROOSonkYFsBpVFQoDa'
    'UihZs7YAXK0oAEWSZq2VWs3cqw9cs2EJ7VYmhPdClozHmM7VoRIyBWYhoTvMSsvK5VNCdYpMlME9IMmOwe0mM8AriJFJ++cdE3W9'
    'HNDyTRZ5z5aFcUiflfYJh44yClsOTFehMSq6x25YqIiCCMri+rnT+bvbjO9bPL8QAQA+TBZxTIopWRS3NfbAJLjM4ljzWFDcVqln'
    'JQ+mD0AWhZlSxKyqqkqVRUmY8QYBAAAAwGqYo48+OJKoFkta9MshbyeFuaWHuunSFRnGjInZUg0oMFZgrE6nYkAQG1LhYKDpgBDb'
    'IIytDAFDVrotG1YSHEpmAKKEtgkEHotBxogGFCQAhVHRmHCyXIvSJdTC2OqRCw0spt8QwB1fxla8AhCWMxhJpps2tsGpSEzYyTxB'
    'QqVgQAsDWEaUZ1VqUkwEgKhVZUAWtt2xQ2yAXimTYiEs7AgAaL7aiAFE/mOCFb7UrB/HMQBgyQgwCHk/kIwIZIzNIwliGGIpOn6w'
    'FZVHBfPYIjQ4ZmsB3jumriXrB3CgnpkEj0WsyWuCYkI9KbmZnA2Y9rINtoqtKlaJaN8FAAAAAFo14qStNzDfdDSKA1SYiPrOr805'
    'J9aVMkStmnYVNbGiKgNM2Y16wl4Qc1O4uYoF0Z0fw6JEmMAFCoeIgwdsQIiCduxyWAbHQMUgZFBjvBgt7YkSRhmJzPZMRYw9GCk1'
    'Wo+ykWZAi43kyiJcNSdeVtqA7YFaQRgPUU8nMLZAQU4cThahqfEAsI1iRtImLMaGxjRC6GAqMLeyabABVrzhDef68Kieqy3/hvoX'
    's7BQTaAEj4cdOAfKTCBMiA2WtDqISI8Qbx9ZSJKM7x9uWW5zqrl8TFUWu6KmiP0LNC9PAN5bZqYl8wmSG+qJaG+ZmZosJuAJ9cT0'
    'JYVKQhnCGEzVYKvoqFL8GgQAAAAIRq033eZoHck96+BuYRFjztmyHrJoybTpGDFjxohEw5U9IGNZClFMyNojJ5EABaIArBDFCLlM'
    'TQR5DiThAgejAgJJCM2ytHMoN2PG2QMdkSVnFqHsAgC1EQK0CVHreboQacGuWro0c4N8txFyixpnRNuS0JgF4rZlQLVSdMJM2iA0'
    'CqFNgCadntC50owpqCzS3m1uY9vVXr2lIo2f6jw1/+91J7YTCb6dDAOJo5vmtVcKZaIgZAvVy63SyJ4sqUjGeJqnWCC7EsiPJ8si'
    'FF5Mji7FtCW+9P4IlOyhkuKycS0mJh74AXtA5GbSAoutKqVcVaU8HtkxAAAAACqiUcxu2gwHmw1NJYimYgz6xtSSVpWFVLIgk4WM'
    'KlRyijdCFEy4syAwFmBLoZfBi8YNiJZYSsDILRaoRmATJCAVISJUiCwbRZRSRMqUSwaCJpzKLhi3uJkvPwzZKQID5UBSdzlwUamm'
    'JVRMUQJAppYIBpHVSeSuhYHGwiCcZU2NiyGU5hK9MOOol6xlGWGbbro67YCFdiPsSSzAFgKtGr9LfN1VHD0+zjKzQ56xI9NLzxvS'
    'Obb9hcmUwkBmw8ASxSQ9RtTYyG5WVRmpq0hEb2hWRui4UD5eO4a0xuokPfAGe8j0doxlSRYTi+htwR4wfiRqyuxJSZBBmoypIGw1'
    'ctVgqgJpDVMAAAAA3w3pzuPPMQZre/y+P7z2/o3SMTFGGTpSpNABNbZRGKUJaAzYDmMAuwyQiougICKeAGB/QJqkhSwMbUJiDEhm'
    'xWJdBIChCwTqt52lEWAILamgMBRgQE0UQAFQE8crjkAzTZMKhgRRZQ1RYY0FTdMSOHsRfuTpBI8zEDAZmQZbpjOEpamuRJIADAPL'
    'KiCCmZJtAwGgc+oe+WkVEH2DVX7ZZAjIFoIIElcv7GnG2Osk0ldAHenHv7YI8EZgrEbvt2MHV7C7doyPJHAVAB5clm6MbY1VNqyp'
    'p8Ngs3YtNibhITu22APTB5MGQYZQrc1IZlWxeVSVUSDo5MMAAACA6VPDtSXM16JqvqrE94W3DM/JoZo0VXNLv92s6IQS0XGIwiiy'
    'KqdhmUYQmkXGQ1KSDUMTgg1gTVcoOyjaYMzIIAUOLKEyFtg40VAOIaBAShOWAOOFrmU8mV4bhzS4gcLP7RIRbxoqDHmCgmQNhHY6'
    'IWAtogawAWfKtgJYukujHqRBYQwwq1rglatwIkEtTgHFAJSjWZGIHQQYMKCY+8RXZy8tAIBFgPmbYzOjJUi97GlzITUYfrLp2ScI'
    'ABAKJF9yYFkI2XHZCmzR3HLzgZtbePfXe++OWID4NQiBBACeS8ayRcTEJ3Erz/Vc2ksWribFxAOFuR6OvgmKKiJSBizWYnKqKibG'
    'EGLkmxgAAACC3obczVmOuUw7sQSRKHVL86ofTqilFqNks84oK4zIC6Lz3FgyBAoXQlJWyoSiTNNI2NjgMIhaSKkCvEjezYqQJCGA'
    'EE+CowpKWMgOgcoEpJgZG2R+dSBuloaJHLYBFWFVpzELJO5AqO2KASkhxNmSgTEGMkYTRUIpQxO7KEhgMy0n7VPnsGGzB8rVRZhL'
    'Rt04uXorWNmY20z6lX9Nhy+/wisS2d7g9TJgAcJakIVmIM0l+Xzweol1ZHwZhRTK/vETGIEkI3b/abfDFiDR9730JAsA/jtmpoU6'
    'WEXbGnugpJdMdQ018cBx1NTTyMUkaa0axVZVCsRAcfcYAAAASnG2ePuVgcVwcDCqqFXztsSITBZ2Xfc5WSSP8ZXWjZGND6uqkVwg'
    'EbJqHKtFtAgZrYFUJFgABIpDxiwKjQBpJGPjyaW0SAiwbWwDrUsRkIMgBkJSgGQEhcAdMKNkduaqyUKcVBxZA4UArPYi0qRoqdHY'
    'oaDXuHIsyl0lAmN5laexEQ6bARULGsYskIOBHEqaBWAAaFHkolw1HjXBCrI8z1JyG8nZRVYOxtecSN25rVfXr7duhhBGGXq5VFDJ'
    'Rkaii2H+gOK6pJXAshxIEl0LA0bd3eU5hoCAjOfAxhBJhQz+SsY4JROT9MKGeiqZLVOWkukkfGArU48jbwpOO6UgTs8MyKHL9EDl'
    'WZWYYgMJclMRAAAAAPJ9nmfZULrKuKLpHPEGY9XSWKxqUoKbqxwZKnVRUQ3+ub82jt1NESiMSJgCARXSNoowQCLoEJodK4xTxhD2'
    'kgVd9yZhUxCBNZIxS0ZDMBIANMSyiqZQVFeZCAom8GIBeA2oAU3ZignLZhpV3CO7VBoIxrMljNdb9BUCmVhjmxCWZRgUQKJeBVAt'
    'JcpZPIm8NEAgHEgCzgiI1akMiRjvfDls/53qovaSuwlt3dIp+8QpJwi0ALKE9B1m/JZ2IBsZ2bZtw4ICh7r+t10AXlsGpierxYUJ'
    '9TQSS0a6JI+DCwNqpe+IoP40RC2w22cdpFh2sKkk3HalWgAAAADrONp898aoPSZjYtoSg0/cWBktMV75qPKUMWFkzVmgeZVIoMZR'
    'AMQ4NAYHYu1AABIShsaE6Ke3WfsweEMvsIJkyYRo9SoAo7GRxEsqH3jMdF+ZWhq5M9lMpkOwksEas4KRVhPVqqXNjghhLagmER25'
    '2q/Sgr7fCBYPtJAxogBsGLyiRVQId0TmhWZyFgR0K2LFgCVJY/deZEWNvAGZMHvl0BPFAAxCMSi2/bUytd6Ol4iqwKMICohuKh3z'
    '5ScGUHgTmI4tu7eMLUubMZFObzfNflumokWKJb0kN9gDk1oyFiVWl3DhQD2PvEVQMw2RAoSwxRTXis2pKiJ8hJvQMAAAADB0I+6l'
    'KuWkPtW0ihqijk5ok61JEdLIt4uF7TFjqqCihQjDjOlo5VKICkCEq+XEOUe76iOSBbABDFZ5CABYTLztlgnSqt7jiTCW0QJjEpgR'
    'kBEmnCIDHzBS2Gu1JEpFBIGCZVEQIAmAtQMCI8yqUCDbayT3eMF1uya3AC0EkNiwKJQpspJJcDeEtFkaMDQOAQCQQgmFiwFDUB0Y'
    'TgGHMSHfrEUXgzGAEaFmcDW1+YPzrp8CAIy0IqkSA0ztDdFr8d+qAPm7qqK3BDUEAP5bFmJM8gXBMWMPR4LLWrRqtQE32IPhzWwO'
    'oM+clZkxUiViTCRfBAAAAKCxIMawmWgbbGxKpW7NeaLN7pRVa4fOyTYzrlTYDba9I5te3lBI9mEYOxohqD7AQDRcARZmqneCMH2g'
    'mIAWBgsAAgMoDGDaLAsGOoSY1UIRQhJwC9COTstfEgHu8J2dj4cKkdVRUiWlZTBkkopVjGo94mHjEuBwgUooVKSwiVp0xyzYmSDF'
    'difJVDVU0gURAbhRjFLUKEWp3BkXTKzuzaQrkCW02HBMAt6npRfu3zsGx68sxTLeOVEUEMmBEAasMzY4fsVtzQzaAAA5bhvZ9ktL'
    'IEA2z2MEe3F+O8a6JtUSXniDPVqSS2a6JWnjhRvskeJbkDWSKGSCPjlTjao5itMSJXwLAAAAgJARc9lqpW830wjJRlqrxRLruWbo'
    'nGTj26KdGIljAm7EblYgsANt0VBIAArXAFA6IKVEgeUwAYEUSCxVwCrZAJiOg3ESzmACqzMh8YoM0GgFIG1QEwpnJjRgIwqWxWlo'
    'AwCEMgmEXuHqkNP3y10MGHvSyDJdjzGFFUbJimvIGAVGoqrR3S3U5Rknq3FpQagEZVFPdDCAwMZ0wMgCgQHTyX8LEikNCZ9/KFqv'
    'ma+pOxImKyeNzuVk6bvf6g8EGHHT2Ja6e5+eu6aqoiI7n/YYoqgAfhumMsX4wUNwgz1kkiuWxifpxQM32AOlH5GhQqYiFQBR3rRC'
    'hq0qVVUxZTAEqgsAAAAAbytEQ05Noj7ry4dtDCumZeo5ZWae5otsrc1LxfQ8ifjb0LYw9AkyOAwwssNxeVAQQAqLcQkNBcK2tIa1'
    'gpGwYMESjkKKQiriJMCtZQOyJQLUVEMuMb27yIqFQWoxbiou6GKhjVNM0Gw1isome4mRQsaArAHckAa0INQFlLDKQku3vK+d8KfY'
    'a51r9GgU0xQJZIipcMZIyKuBfpIg1DpShVQyqP+873egU39Zxrkshlkxc58+GdmJ2r3fcSUyTItt69sCQECvntu9NcYpE01FAF47'
    'BqYlr8WK20Q9FWvHSPektrhwW6in4huRdQpRqJCg12cdNdgalUrCo9rJXwAAAAARrLGP6yVXe7Q+VGqaAWuxS5I2ZMvB0EXS69jO'
    'sEypwT6RVrXR1Ra4DFh7+1AWAgA09LJItBxIGIcrAMiQsgIDqESpO5IBqWn3yMCa5Uwg01BhuqEABwggkIZRQjBtJcl03gNYtit0'
    'aMvnynp0HiVirACRwBK7VU3cgRqq1AYaq/GaiJQyGIGzsmjWvCSqSzJkbAMWtToiAoQkQVm3szLgORdBgBzEyfl2Xb1RSqK/Q8pY'
    'CKG4ARlMHPpQxuJ1BkA7BAAAofZt8/246ci3ylIcyRCEwgI+bDauJ1WR4J8h7OHhsNm7muRNuPDPEPZgeDNhgGizVY3Ko6qCMYYS'
    'AAAAQNO4a20wmrTEg62pQooJbkK8yWSgwa1Kfsp4Lu2saS4FL8ph6NCB8bY9506raCZXMKFGg0cmjiXUoERgU4S2bVYZwAkyQILs'
    'EGYvjgwKkRUGIxppoTQlBsqGaUCmF1WUPijjTcFCO29eoTPbBLPuW0CDHWJ3x5DEfouoOxmYrk5p5VlJJmopVxlr6FF2td3ggWEt'
    'Nyz9qpqklPZQL5zJ7MIGiHJMYNkKYR2C4ed8NpWo7qd335EAeQXblnsfE+7sX8BsLL5x3R2TyYCxbgAAsEILbMeKMIPqfgEAnktm'
    'rEbG4oGvMvZgJJfMRE3yxSL5Qj0pvoVUVBJKEaAfZlWuKraS8oizKwAAAID8JLbM9l298SHHs9oxhop1czncz9PFk020bxWL2LKF'
    'kEQMB17hCoIGixiwvE5CgzzgYlFjwjRIKAErvYAb23bhhYFOgiV0ZNmKK7skklMATFRYxmZaQ6eWSCYuovbgWCCGWlJUyx0xEpgu'
    'qsEappuolcAyqAHa7iVtQkl5DQ3gzqQTAsX0suBYQ+UqoiINGEO7FTL0yAqibsbJhSSF4jNTMo4sP830Rr8h9PY4GSC/SdZ72j0e'
    'ZRA2aR8Vnv//bNh/FwAAwK2b1IYIAFRlzUHmq6oaske1cytGAd5b9iIm6cSld0M9m/SWjUxJsVhUTxP1VHyBqGSQQm4jJzZXMdXy'
    'lPB6AAAAADEJq8ZxtFFqjO8R0xxGlK11rbWwQXMimGolNbJaGKgkCjNhFZEwLABIVC0xsQjHgLWIyLEGY7eBYgUTYscTY2gbAjFD'
    'AFKvYEndldx0egmqIsDHgIFlUFRBNp1EzshkStig2hwnaA6vZNMOsuadJQMWDA4Adyi6VrQGFIBEWiQjCyBFgIYusiBU9gKPvCeA'
    'mcUq7BoyzAKBJSHYBRgbg0C4JWCAVnnRJeR1h2j292tfZb3Tc3tXV4p0Nj0VtBsBIMUrA+xBRsIv5N4qgKw+q8qKpggeLHauRPrB'
    'CwfquWRY7H2NZXFhQz2XHIBEnUyZsY3cTLkSE0N4PCmKHwAAAAAGNUZjshqed0vEqgyZ7DJSrCY2tk2XXfItjF0LO+RWbdWVytXS'
    'sAXKCGtzPNyEgSiJCACcZUCBzDgQGDSAw1RaoN6RECPYyQhkWQrdjJRALQY0DqE7C0mp7T0iRHiUSBgDO9GT4wRYCzOCMWLALWyF'
    'DCFtWAAW2gCAYCBrvGaCXCKvMN5XhRYoRlAjsDboVUZzQQazIZO9q7hQ9n/seoruWPOemJGkzfYk12glaX4kLABbfhIv+fPfhC3C'
    'kgL6J7KoyvNGQTg7DoqqAP4r1qLGfeITG+yBaa9YixRq8VAdqKeSmwmAwVpssbmYKqKGyV8AAAAAIS6xoZjNtMTqCcbYlVyzWKQy'
    'DSdM0w+7kZmqpnnWxqCO+EYuhzFBGTkwjBG2QxQToAELcFZMLLxEjsgAOvAgxIAaO1iD0SoSKsDImUUoEPYyzQUyB5xAZJFArKoh'
    'IZMSydofpZWCgMZoiBLJQUAbQgWEhiEgspIo2uOjOAIhqh14NJMT2OkAU9HinAiVU7CmqCnCCaAcjEoZy1jINnA9lE5d5IAUZ7rb'
    'quZL3uOWbToRU4eMqT4N1YmmsbXJFpLCuEMRyAbJUSImQEHAI4deMD5sFmXMMBtkty31XDw2m9pj5+IhO04q9TzyQEQPQKipCYNt'
    'sLlyVZVqmA0CAAAAIPFavfGfzEeHt1dN3prVR+v76m6eZrQRoTWrzQjTMNPEDDEWoel7lghu619Az9OGkcsAglA4jBFWsmA3gfCA'
    'ILQtxFAO5CEFSiQM8cVkQRkMCBM1MEp4UQUukNqQOWTQtAI3w7jDSZqETEcEyqgQAZOQK7TIcHaRiESmZjUWlrVSxjGLxQhWLwAJ'
    'jIihbCJ346qoKyNVBJnKdRlrKCFL2AR1MbBKYDNs7j5nvLoh14JO8MyGwSuW/lZ5/9l5kC1blp+9CTfbTkaWGksWlo1FV6EFHjsm'
    'cAttUj/wNsIeEJkVI9qjteRP0TFjD5i8RC5OE2SJtarYnNmUW4ovkF4ABAAA2D5uH9XaPG0gqKqZy2fEkO3s2lqV09VimCl5o8Ww'
    'L3tJExQr8ATuKJBUThVaHNcAKYC0jQJbBoLMLmgZg7FRGFCQ2BgnyIFACHsCJzGwOiFtZPKCJ7lQVA4SaWYMYccsYTGkVjOmHDTT'
    '1Q4UUDCFaqUMFJGKBKM1g9iIioRsNUamKOwBo4QOBWShZJbnEu90iVUB4KYkYeMPBJYkbiwAEADBuMt124JQICTFZcVIMB5b9g0y'
    'xthZEAJc3CCyfoaTSODMB7LedWPH4lYrWNHnQUQ1h+q+XV1Iz9oKGAD+OibEGBOLFzbYQyWxY0KPsd54YIM9VPKMzJr6gqwSAAAb'
    'LxWbq1IF5fHiGAAAAKDF5LNzEX7G0i2AKgG9lC7pQ5Xr825lWFijtEpid2phnSmvnCFHGIrFQJdGDhjm6dpItAgW0iMQhYhp3JSl'
    'aMJFhkFiVAaHsg3KHkDkuDWHAYtsgVnERqViHcALjCRG3bZsPAJIAlKjCTBe1F4CWPqJqUUFYENQYHIARAiNocuMoZAhJJRJKCCF'
    'UtkGEyLjXmIbLCEvsJG5jek4Q/6prV3b+Q6dJBXPnPCHYWw0bH7XC7lvpvKyuDa0wcIKiCyjipqIKlhNR6sCXlsmTC+yPnHhmLEH'
    'JbVmZHox9AXcFuyByTcAAEQ79SNHxRbLJklAIi8LAAAAAKmABKZiJVVnWdCx0WIYiqdGWimbY6WHNlRsVbN3ix3GBD/tNbZoVLKa'
    'GioZlaCSTUGnKQuDoDCRQGBCRACkbQCMHFhuossOAZpIEhhQKWJVGoAhtAxSo3BpqgCD11JO2ngZK1PqmACcGUsKgTDMCkQVbdlt'
    'yTAQySNe+E6BSLM0hA3FCL1uFclqSQU03YCgAwOsKlC5fVh7F8FWokOaAzUTU8sM6T5NHQzi1/ZSs6nOE+czliSMdbYYbKNQEZbj'
    'EV0t0dkZbTJwKQYA3jpW8RidBw/NbR97qCR2rNIpfiZxNTztYw+UfERSnEGU5AEIFHGqCGzFFicVW4lHOjFkDwAAAACaM+TV3edx'
    'TzeoqBXra+7n9qY95I0R+dEYBgaGRoi33ppQQRgECsCgBQ8SNBgEaJFDY+aumxLACmEAgABhTYggtiaSQ8oYZMpC5FifPCTukD0j'
    'GwArFYwpxWmsb0USCSQaAuLVg0LbApdToAlAuCY3RHZPJ0SAKGqWaTQyZNEAAy1CiTEwFJAFhMlI7xNB9oAEmzA7kxc1foaqMGJg'
    '3wZCSwLSzydsCzCKENCDAaGveJc7WepXiqiqmoqwFjFV1NA1mqwSQwEAAK4yAD4rBrIlj4kVT7BHidaOsWsZmFjxBHsEyIcMUVMS'
    'pQyZEDEtSE60Aqr42ComscQWdXYBAAAAEKIvrDcmqNS7xHtykG+c6Yh6Y6xi0i6HEmMJQsFQEUiiQhzI41ULWIFoM2AzGCxHBEEC'
    'gSyDRokLpSDAyIIgh3FuiFGXbSQG0MsIBG5DuUGYgEYCJKWrYAkbiXCkXkcYAw24x8+mIbawV9wYCeuytHsmED4Y0hhUcrIKLF9j'
    'Vx3pqKZIgWcVA5ZAyKKqZiIgbtVHtfn7SqJGgDAmLgjFTF+RcmmkyBIAMnTyh/nnux7YtkOhuOVbZN/2kBwjbiRAEFEV0C9eCyhe'
    'Owa0R9Tikt0W6tnklgxxK7RWc4l+zNhDJS9SZg2ijGCrqmIHw7AoCfL1GAAAAACRhPGIarNO8va4y6DkjbG+caDBSo20z8iJLSuW'
    'Yi0GyBBSaMgMFSFQyCoswPIggMAK5QjwQmgAMDgHy3Ros7BWB0ayMRHCVcYRIaA0RggAag0wjhmMCyCCCvH+1RD3maBdCaIcoygY'
    'oDMJykCSBAkhGHA8U9lZZR23s9iZVC7TWAiSWHBe4knKjT/rfiLDpTAILEznJ8RghIUWMPCEJg0bGRG4JkFdj117M8DGZ2HzjOSA'
    'sRQHC4EVGhts25c2rqKgoKr66KNmQlfhAX5LBrol9YlFcJupZ5PcMja1yPrEInmDPWDyRmbWDxGlAAhbJ1XNlNiYoJKevwAAAACC'
    'dSQ+Gw2WXtYHIwfVhHo80bGqrJrZwrQWtbFbREQHbQkUJySEoIlhAUBEljoY06WeQYMAGeTVcOfkIAwWQOg4DK0QYbssJFEiIVIL'
    'Kw02iY3AYbNeKBZeqIKmS7MGETiIu1QIUCAkQANjMk8oETQdGgdFaACk7ylPDUSnQMsMVPR4ClixaGtRtUeoCRDPSIIMDSd0cmQY'
    'ar1t9lZFR+90yNpyZcb/B18F0Xpuo1Bx4gZCx0MZZLa0FIu8PMVYI1ZTLIwewAYAXluGtMa0JS6qt4V6UrwtY1Zi21IX1VOTpp5M'
    '3qRSHYXIADZbzBFn2SqWiZG0vJaGAQAAAFQVYztdtJdaJPJiYDo3NyU73ah1rK1tg1i30G6J90gECuXukgEINYYwSqMAAzYBYDXh'
    'oAwBEgJjEJgqwLpMTAR8OCBAxEMjQErbKAx8SQGkjUmFkADqBmpF4JhG8WiBjGTR2UIqkOKmAwgDQk82xFFXF6SQBiuGNDkiMgBe'
    '6ugNAEhCEStiXEIUCAk5IOYHNZEnp/12Y0Oy8MiSFEUAQL01e/9wdrSsP+jRYFA0kARg+W+adf8PHaEgipgbC032xYconkumusWK'
    'SX0Ibgv2QEkuWZiSTBzqQ3TAHpjeciM2QLYYxRZbuRITiPL4GgQAAABQTQbTkj0ODrEYCUIxcswwpkZGSyA3mEMbxm+LRom2JmqF'
    'zYSBw8DGTgxtckSg0EYGgQgMDhIvPAapXpAEEACRwZYGvIbl0EKoFy1CgpC3kLwrAqSkQZIpjDAoUpWypa4yocPQSRgibKDBrsTl'
    '6b3258zyVnES2ixMUm7oBbqUKZAkCASMUQJGTJY26GRLhX6nJtyZCEieDZCSMMIF8tZEorbxcBs81aNTo2KcsWC+YnDh9+vQGeSV'
    'MSLtS5IkBaGFkSxZEN5IAB4rBiwm42AV3YjsAZPYMRIpuThYcYM9VPKRqaIeSU5lQATKGStl2HIVyqlKLCFKoV0AAAAAiIhY3aiW'
    '+3WVWu29yfFljSUIqYjdUqfFKmpBjkgjbKcJUWDUAUhIkm0QAltkD1FsgDYQIAAwJnBsBEgmtJQ2HRM6XLSMWJXQWib2DNXdRTWB'
    'VUJcH5WZAoJ2zxpACJw2RabAQXtxGWEUCjACqHEpjBzEgUWUYBmQaGsUN/TggWqIhxKlJDzSU4a4RgYZIar72gZnYsDnrFxQ36rX'
    'dlat2E65th1RQGjtt3kkISy0YxdYbv48EOAAy+uKyRPJIz/dJ/liiAFeW4ayJvOJB95gD5TUmrEsyfzgwhvsAdNvAACIPmuqmSqx'
    'xRKD1OwCAAAAACgAEupBJhJ5osX1hGKrCy+hGqpjecW6au/P7SawSFaZyXqt+xwGkUotsWZWIYgDCisUGGUomwFPkHklbQmricBl'
    'wSxCJUstkELZm1siQtBggDYtdTCXkGASkTPyI715bXrHBTIjZUiazNZi21LhYZVaBZPBGLezxat7AvraUhC3MwMrASYEDE5QFThX'
    'UAAITdGAKtgbi+ZGkoQkIUAjpg2giTjm5+dtoUo/uc7G+SR7e7pg5fvo9mvIcq5AXQAZWQYh3BUAAChqSY0/tIyMqmS8ETDPn6zs'
    'HQDeKxa6xMTEQ7TN2AX4O9Y6JYmDBRvsgcnNxi4ww0ZXrqpRg5EEzRsAAACAmqaaiSFixrIwU92cgTuRebNjrjpumql7S1+KlTFx'
    'wEhTqGosuhv2RC0iOMiTK6XvJEbUfAmjBnAIDTBCOxlhEAkuRTPYUdASMqDKjihjQTqmSbK7HWVFbSdJMdDdkwa4x5Xz0stYYOux'
    'H+5VpX1gWCczgE02LAoJUM+MAAQEBpBpDDhAACzM2gWAAzPjbHVlO2POjRKNNQiBu/WqUSySihOD35MZmYpPdLlqGzFfYl39xCPY'
    '6nY8ECAA8GoUIDnSCQEA7F/8LCqoqtx9sRAajIJ93/rBjQH+Wxapx9C4cGTM2MNir5n5HsNixVMZe2jygaxOhPmuDclCHjmtiAMu'
    'BmSmGIYppgIvGEUTAAAAQK2xsi/Y83n7iGt3ZPihL5Z06Q/EosjputX0IpimGNGKmKViirpkCUxkhMCAgEikoQUFTQzjbsi4CLww'
    'Qb48hGWBkgQWI6LKBABQyFHGJK/CgPU8V7eic2yqkmSbrBSlnngkpJnvItqAoTCsRAAAgBipx/D4PMmjLCYLOIahwQCiQUhYIQZI'
    'HNqKbPdjhHiIFcr1P+j6E0fnSBh/1elMXxG/bMkCUCScBsBItqwF7IS/umSQowr9imQEssJbPriALD5bBqKFmviN/GbbQyW5Zaxb'
    'ZEx84gn2wOQj8expUpaCwMqQUTMCG8uOwamRWEIiEvVdAAIBAAD5luh3b3lxr27pK7FyMn3sV6a3XbeeFjVnLCtDsdhaWGGYPdhb'
    '18SmJJPMkxe2kNqW5RBu7pJWNAdoQuM2snfYAtsgwqDDtNFKYWNkAFAXW/REIAnQ5GC//C0qafb2cK7F4sbcAdooosyokoIOmnTk'
    'HmIKg51ibehGwwIDBOTwTs1AigQNAeua0BL4xcWb+w9DE4CQDNF9BEnVECvtr5l2RurCWIsFgH3TxjDYbRRI0TayDZKILebkOgC4'
    'saTHN6ArFpKvKMj1neVKBRGeyF5VOXnIJpMiYAAeXJaxxtbEJaWnhXoyDS5rX2JjYpHcll1PSm42QoJtM6tiUlWTqRCCYzYIAAAA'
    'gNWSi5NO1uw1vEMXs6F10jLjzdW9IXssqrI26nQYs1fQg0J7h+hRwEZsHGK5qUAsYGxsEEsRAgjXWgIKCrvVAUAsJwCS3cgRCkJi'
    'iRpDqwEZ7HDk3he8LSC0EqFFM3J5tXFMZUwjFjzrUFhUxhk+uMC4DR32u7UsyUmPEKglYvVBhmO18YPqc7eQKwKRDD13osFKgAhZ'
    'YIl4I8UMaE6XuZTp/a2jCIBUpqbBq3W5wZhIN1BgAcagNVxtSw6NARAYQEJvUiDtFd4jR2WF2PgmjG0jSQB+S8amxtbEQ3DM1LPJ'
    'LBmIFOsHl+SYqSclbxlihgKKzAjoBWtVrsFhK7eGGKsFAAAAKBNI187NICF0H+tHeYwvVqeObiTZNNVyiH6WUUkWs1VMXVebKBgC'
    'FGSHZaFQSAZMgzyr06VAFAoLKCQSrBqMw6ANkLQnxnJhs44dSB1wIAAUCmGLBltINIiEGK9Nkd2cYA2DEYnU7MdS7SK59swWWam1'
    '2MQOuwjKhrL00NNuMJ6wwU2GgzOYcQupcjFoAVCOqAKtghpgLYGEhN1FgIUs5CdESHN/pEnIfcGoxWAP1/xLCAgZAJSfRPQWHl7B'
    'utuLZQECYxmQ0WVLRtjGgaQYb9HHs0EsnkumoiaLCaIfA+yhyS5ZsBYpGiu+YI8U3wS1QWYRmTCGrXKlSlVJMlppLQAAAECgW3li'
    '24staIwWgZAtu6ZJYxtcw2JiYDW7p1ZWr5OoAitcQTCInu5OEuvS0KuXgHAV6zo4kamQwQ2skA0YAQSKSmHLCkAQCQTJIlkSIGwU'
    'SQEIaQmE0WLqLAKQycIw9GBaQSvmTtSN49CFFhFEBkpMJXgbIH3tscZTI2WgzKTcCTZxj1MBpoEuNUBgoazRWMBkVOXCgJQZihhy'
    'IZL9As0s/s9CZaMHkEkFQhLIkgk6su2IMERCwgbLissApC+dnoW1DbSRDlXUAJE1giAKtizL3H9A+vZaAL5Lxq7F1mIV/LOPPTDu'
    'kkEaM9aC4c8q9kDxI0LWFpmpkAQQOR1tEXFiB2alyqmqQpg59BgAAADAl7XGO3sbtBubg0D2eTDDGk1fy2JOj/1tKw1RVQNyWVYt'
    'hAhRdhIKm8AhtHEk29iA8A6WQchosSxFQAI2QJTEAC4FHRibzMsUGkmmA8YjxlgrVSNiRFOGBgDZYSTABJ0ZVSSlsVRhpskcYM2k'
    'EXFyocaaakyqG69rx66RvSYoNLliQaoapwGGWHS3AehkKSs2qECJHRsMAApNATQpMLMHOZ6/jULYJTAKHTo0RtAYe9dISCDZEQJj'
    '4Y4t02wABoAMiAKAHI3FFctuubW1oidHYlhdyJOb1k8V5xR+O6YixcShXKqvAfbApHaMdUmuB73obcIeKP0ITEcnW22ZAdHWmp6M'
    'EGZVYnINlpVQ8iYGAAAAyEGTt86Vk45/txxyKesqE96wvg2wLp+xIz5zg0hk0xYGFaVstQ42qsLGGMDGhFKKWsM0KZtCZAkwsVld'
    'gTMUgAGNQgiaBq0ExEpNFhlkKeXdpDkCvtPUDFq7aljaLtzFVihQbiTWCpkU0xOsOAAmQ4wwci9LtohCDaN0RErkCpmnmwMMlBRD'
    'AxPePifuUBoctjHIWGzo5qqF6mOZDW7QfDKRQRlZtkBhPDTYPlqyKo8Qb8bjPDJmkItkQA47BhvYFyBtbvdvEbQY/koGMEXGoXzg'
    'CfWs5JUMUAx1KA/Z24I9IPINAICJ5ESA5pxVqao0SPULAAAAAFABMIl2llTnp5tGMWzF9NRzzZwKjh6b+rqKy1rk3L6jq1hWXf4m'
    'cmK9KAetEGLSAaEI5aUOgsR5UyGrecnaBBi04pCAgaqWgLjpVwnY7dUSTAGjcLcoMbWsGgCoXhqQjCMmYZRyrKoaTLrCakRNCMNM'
    'BW3ooCECRVpBoTdHkaQQQjGWGHexQgM2LEZClKZtyI7UMJiMSxpkAIxYJ4khgZysysCEgCRNKW0faVx2vb3B3PqEqumoM6PE+DxY'
    'hSdxoYNAfraQUGCQwZbUkbCAyIquEkv7cxRGomqiurv//ZVx2jyvPgDeW5YmBj/ETzzBHijJJWOTYmoSPwS3BXug5A05HVmGotwJ'
    'MtNeVSkVU8mgZC4AAAAAQs7MMUYjmpw4ZwltlljNO+GwmOTgthGaUdkec/6YG3MkTJ7DUWOUSoqLiIS2psPBAJDJYlZaAkIFCJCt'
    'oshxOi3Fc0HKDk3bC00DOMCIEKQULktSmBIWFNPIEDUFG4cwEeBCxNht5HyKxY+TAiA7Qus0C5gRoKIEnmNxRW6Pbj1uaM86mHio'
    'akmMnBWaMghJAJlSWOqJT0GAT0MbL7WLDNHQEYnztDP69eo/5pKKbxsqnEmvdZeVXHfHCqVACtzxXsm2euO9eyzLQkTHrWQWQfZm'
    'FcUGAD5MjjpFiIkX4clkD02Gyc6X0vpKHrjBHhRvFmCnN7aqqhqJLSmjwNcgAAAAABK3Gj452ZoQjgaTu76ZXXxd3LKx1ssnRq3a'
    't9VeE5owuKhhQZgTjpF6QtHBFqYnAFlYylqGwgiFkE2tGEB4QKu6pK5YZmnG8gQUqbFp1ATyzEgDaUM0zg5VtJ0G9SzlFlga9cCw'
    'JARLCdqwmlxlZGmFS7nDrFBFMj00jVEPNrZAIeTC4/W806sQUapFKBsaxo5MVoMFMF4bXCFgELJGq6412elf/30UYwkbiCAikZKf'
    'ZntRgzHIAoiHTL+lTx6K2v/V5jL9qsOKBEZi503GIKMQnt3vFRZPZ2dTAADA0ggAAAAAAK02kyQNAAAAs55nIUr/Bf8M/wn/B/8D'
    '/wP/BvD/Af8G/wP9/f8B/wD/EPTs9PP1/xH1/wX+/v8L/wD/Dv8A+/z/AP8H+f8N/fX/Ff8O/P8A/wL49f8J+j47hrIlZ+KBDfaw'
    'pHYMRUkWBysO1LPSD5lOT+TM0jwsQRH6TLBV5copsYUSI4K2AAAAACL9hyFL9cYPx6QVy8i/8l125jWziGfKeuBsRR4DikXOClmm'
    '7dD3gB3IyLFiEAlAnC3waoFwCAYspAF5RRkBk0wDOHBohoa1aCg6uKWtBbGEbfAgd5FO4RgmgcgoB7UAwKFzdRpnZuISoUDlqVgC'
    'UnykoXo1wCLTswIy4RNJyzGMv96KWh0DYKB6AcQKMFaCJu6+HQAIwDK2HoQlgBUJ1J0l0Ex32t15XaJ+CkNsWQAYRFJYXUvHcq1q'
    'S17+fTuOA1mRA9uSQ6IQd1z+cKcn5AMA3jpGqEbGJH7igD1SsjomQY31pX7ggD2i5BsAABvGWtVkq4plgwaSOwAAAACggoDiK7do'
    'NbxMLM4JjmZWFYn2CNX231qcD6u1RNxJi6pht5mzN91CFVnk6gpRmcUKBaAIl0ELULiBUIBTqwdAFgxASFvgUBqwZq/6UJ61BWOL'
    'wS6XgizPCCgF0MgOBBpySEU20DnUWiLytEOaTA3K8cISXXNaM0U86QEyimucQUHSuIEajxt7WkDGYmdsUIgIm6yokAcwaH5xaG+h'
    'ZELAMpazfjunzKotldSYYlBb7m3sPB6xI2XsubjR2MpKgdgnCLfrXgHkiMjIdiQ03sfmIaOgs/+NuYe7IDZ2SwIAPksGtCb5xIUD'
    '9VQSS0a0JvnEJbttsQcmb8o04xJlQcLosRZnVK7EpoiQlte3AAAAAFVeXnCC93vHNyVLTa6HywINVc9C3VqtFGS2sMOOESGFkVEN'
    'xYSrLUJwaBlQrkKYBiwhGtcSe5l3BVkjBwNFXNUaMLuRNywbYbAJACgswgGBgCYlYDxkUB1ILccDiIymWNrlbOIMGZaRPWkQQQKU'
    'QAjRGUJhkSEzQIJcVJIrtRCeMyF89ZAILyBn0eUyDEUI/cL7QHrBCkjCCKGf/VaXWedgsk36V/iTXbjQKkAAYHVlvpelZvCQn3cz'
    '5QqMbQXchho7NKIgyDmGCiCS3/T2wnKEm4AgZi4CPlzWvsX44sKBejL+lqUrSbq48AR7YLzZtLvYHbbKxValqhB48s0WAAAAAI3K'
    'VOeUGElmO+g8PGyiUiIzsVqWk1rUmsmSSkflTCLT0Ja5ToTCHQ56L7p9YyCXECTKWHQmk6UFrLAADYwRDGpYUXqEUwZsiQlGRu6y'
    'AQWApUwkYWFh0hBQObsd07shKWkqlAPCgNXM5IQZDQmUArAnSrG2YnvBhcRQMHAcWHRIWOhiOtRJSCaiwWA5bymxykCM5VqmSTmm'
    'oLE7tEFBYOQhBpVKb/shMMVAIKpOECe4IvGmPCSGmfXnqgTuEoAMGEwcGduy8F45ICBw1Mah47IaQsJbkbjBUYUCAB47BqLExsEn'
    'NtgD09gxoCVGJ/kTB+xByUeiblnIUEgESZ5+qgiRs9hiqgaTJMqbLQAAAEC53XvDW1iaRhvakZ21v5ZaaN8Mfe19W9FLJDxvWWE3'
    'VREBIfIuNA2RMCjGAzaDEY4hHblQSL7MJFKQAAISCqxl1gYpVLCkSECB3S6JzN0EgjC6HxZ1UwgWAsBDzqa6VsdSRw0U6uzsbJUV'
    'xtMJEWkEEuSCtYb4JpOUSSBG6QmJzPwk1Svwyg6pEwJFBYvJmnLG6Zikm3lXdhjsbJd/8Mj2DKqnZFX5vSDRt21P+/hyvoXABI6p'
    'pxfaZAOSrA5W6I6F3BhkWVIgqSUklJ4lAN5LlixG1CF94quMPVCSO2YiJemkXLjBHpbcbAqwga0qJtVIxY5ACI9vAQAAAKAqMRkZ'
    'LTlHSZtiVKZp4JPV2OjryGYle81DXub95iLJWYZz01Wj5UWYXgSkts3QjmlFoKUNFgBMCGEFICcG2yApAoCkLA9MGJocCUl9G48d'
    'ATKkFGMcAPmSaVDC4AIDkSfLlhpiQa8EroCILFuTwhMDXdhyWlDJVRgAAOXJkyJWgyjClpPEFjOgcNo2Ry8kGYsxFgYDAdI+BgCA'
    'AIcYHAHQYUIG92scV9qe4ZyrdvAdANMn3EzD6u9+cjqYXv+VSVd+YakrAaCG5I+bmFd7ZSl3EMMDAH4bpiYl6cEHnkjtoUmtGLIS'
    '64f8kD1Nsj00/YAyi8xwUqaEAjPzAGuxVWxVVdCAzi4AAAAAsCCqmq6eT4790sp69x0u49WHOmCPYbasf+D8PNMRUYPGBBastLQ6'
    'sy1wQGiVDQR4GjUc4wFCzCVDJBtSYFkZ2iCMUZkEh4CIAIlsyRBoxYx6pqjMMJ5EqdyGrF2Js0yIQ2RbFgpJqWyKdaVRDAOBMctV'
    'CmBE1ADZU8bQRAEIJQklbC8wiZku1oIS2IjIgBqBNQAIDAE06qC5Cp0Sfv3ybt8LspB+vvcZDP2OSDmrDozAeFUIRgolJCwrkHZg'
    'uQuWrT0xJA2oqSp6ZZ95GGWJAj48NqbGY1JfuMEemgyPjSsRdcgP3GAPTW8ECdnGVlGqqkolUTIbBAAAAEANq2mPbFJZxObVkiWN'
    'opLsGxfYjyX0pGSIaWmzSkSGzBCWKWIDb8Rsmt5ggZsgHKABAUYWmMUNlIbQRoYk2AFCktCyQat9jpKBAHfgV1jDYBoMIgVFhQga'
    'qGwCrBUcgkzhFSQCJ6J7KcIhDQCWsQK0iCoqLYO73DQiEINRK1ADFgobCfFgCETHakA0WCizMbKAAEL1xVQPuWxtpynmH/W9v0+u'
    'u4T1PCouvnszGu+xA48LsEA3WNqJ0IoiWx0kRwSALXiWAV5LBrSFmvjAbcEemtSSAauRsXjhDfZQyYciVWsQRYkAUUZlalJEblWc'
    'VCmxrLYa7wIAAABAYzDWr5grHSHIaZo12+3s37y1LU1V87JlqllqWgEiBi2Y7FlqQ2xbCDvMAkFP2YR2U2khEEsAADAzMq2lhVkt'
    '5QYLokAKbMu2HeJyaBxaqimYTsIJUq6FgJkNOZEaEo3kUdAINV5VvSwFLWtj7sbzRWuwoULQWiN6Js8FXCleapMpMqgiACM6518D'
    '0Q8Z1i5kG2SbxUX3kCeVVe4RlD0ggBAk4rIUJxsbZlNXKctFSu2zsj87JIQN2LFNhj2qiCAqa1BUVVUR5NQjqgB+O8ayRMYkvvAW'
    'GntAuEumpkTWwUPwBHvA5GYjNsEMs1IxVTWKp4TMDQAAACCVZJEyp6ZJcoUjhohajWKxiDlJMKUah0/Bs/ZWd3UNDgOioQOwTCBC'
    'g7FkIgzIZQvLCkEAagIkByEIpPcLDw4VkZUCIpEAQCokAJEluU9J9JZP1y0029VpTaeDMJ1aGcsRAWJwFGErkDWGRCLNksikvAi7'
    'KwIZZFIkg+2CBQCTyzBxRrSWAQwAFVMygkWSDNMraSTbsp1VMRx5aNQnoyMnpcg2/80XvuabDVPP6fNccq/Dz0p31xghFA9svQjV'
    'iYoY0lMY+RAbEOaKZJ8JQUZiLzKiKwAAAAB+S0ZijKzFJXnbYg+B7JaxbJG1WPEFe6jkI4KsESmFTBCYmUGsxVaxVWyMgcjrFwAA'
    'AACUWn6OOWNLQ2xkk4yjz9zUN0HEMmcYNuRb2clIDB0ixBKysKJQgQwCFAskKNKWwmRRBpb3RvjM0rNSGgnD4qUwNrDKapBKxqhM'
    'OQNTUgBxAwWAHZrEgbuRiCA0LgTQ0TQkQkJYDAZHRABBUiFh2oxhDq5ZYXq6sAEwC+6RNCseJUIPJmFlmoB0JE+oAmQCFKIcFEKl'
    'WYbmJKCDx6pvNJIISSzOeRbIr/z1Ch7IwOxSvzESIiTeB8bB6FxiqoqqpiAiwiMno0dJglVRzc8bBAB+S4aix8aSSN4m7FEluWRq'
    'WjJfAjzBHpq8hZR1RJSZJLObzJkqzZGq2sBtxNcgAAAAgNjQDAQ1bxByG/scG0hIGAwndr5WhuK1VidsYzcekAIRS8K0gYWDpV0k'
    'JJHsxIEN8mAGhx0DIxo6QyGGRbLBUpSVllNhiQATkhKWSGThAGkgMUDoypBSZAgbNgOiC2bACkwXITPWItcSQbQUN63YEqGkwAIC'
    'ZBdCSFYkGTkC9QrYLVdOCtyAguq0qBAQJLgXtcECAIhKQhJSaBDgIMWHl+vfW0fGVx+BEIuBQPaCPe6JhxALYQCwfH639imJRZIE'
    'VlfeK4GFwqfds5AA3juGYgxtguE2Uc+mu2Moe7I6oLmhnkxvhAV62FhutGpWqojw+GZuEAAAAABDooTYmms45tHqiRLLiI7kmHVE'
    'jJjpZjENyGIzUg0r+WgZsmfrmZBwNlCxc3NVCnyASGEMYSBV/iSTKUC2lgUAApGNjqHDVWTKaoMAwFqobigaGRs7BsAyCpmUpwG7'
    'w8YCA6DAhAR0YVcAtVMgsy2BIcDGImfUDgRjeTEGXCQqhvFE7ZLrpSQADHE1CCYZAAeAQisUyCDJLAbRBG7VOjBBt+brfuhmIGTI'
    'J6cAA1hygBXHwqCoARsAGYGM2SfGsgQAAHJUAaKjnfoIYAQOfattAD47hqhG1iQg34KpZ6WzZES00CYBnpoEe0TJW6SMOqQySNg+'
    's1JVjZSGBDXkLgAAAACwomK1VNJzDWJ4Qr1ybY5UNqNu0iuMdJt4FbShHO6ELTxBVBUmAWGGDi25CSQhmBBhDBYBCGmCwRD3yO4y'
    'WWgIDTJqywqwBQZAVcGsM2Mwi9rOFAKPS8TA5ZpuwtgZC0Tn0u0ZrWpHQBcmELRS20wW9oQAEAQFSgUGDFAARLhcRQQZ9lqNHE0c'
    '1YCcjgugMYNCKTYJICyEPNcM4l0oBmmO0k7f+vg6BhBYrBIg/wzUiwtvq3rcScvCCQV6MAAAtgGMY3mnkAwRS0M1J4/BXlD+W5au'
    'RNQk/qb6WqgnJr9l6WKoQ/6UHQs1k5uJXUCLWZzEViU2SQI1NwAAAABArarY1NrYkOysWCUXQcwme2yUxnhyJHGa/rb26IIigQOF'
    'UYwJHKzEkryichinAQaBYQlkAwqEFybWyxRYDsIo3pANKYGMgjby5JnOlZ+rgEyL2AHARJZsLaEtaBDuk0NPlMXEynAJ5HUs2SQA'
    'DuVYggwWSUgLIAlgKAZAb0oQeDF3S0ARIEsyRrCKHhh1DAq0FT7PsznR5qSmHzq/YKeCsWIeA+m2fM+5XvtrfCMkOyBuhCD8VdyA'
    'LAUC2zKCNyFQcoio7u63KjdF79+2BHGwbACeSwa6x9QkrZJjLa5HJrlkoGtkO6SHZFtL65nJzYRNoBe2WTWqqrK8tqhBwwAAAAAm'
    'FpuYFkeLxUFT06RmDip1DU2Cxef8NMH+QHZRK4ZQCig0jhFiQiQzxgHei0AsAAMiSiAbViRAGBmlQ6eaMHAkI1sYyQCRXJYUGEKT'
    'wGoYOiJnQSppFRCS6UJAIAgCgZxDdxgmMmQgY8stdxCBXShJu0hPRJSiCWHaxtgCyg2ZHSCGCcwyMqgZDAox0AOUlikMAAwLCb2E'
    '6NpGzkwRGgSiX9a0UBn7GVEoMBIAFsUA2CsgwAhsCUALUOphBCCzIcAxnx10ZduPPd7CqMIAEcteBMgCAKiIqbkRI/evL6oAnkuW'
    'LMbowQt/UM9KdslG+AqH/MIf2AMlFxOw5TxyqsQyyuvYIwAAAABUTTFivQSJ2RqsqtnMQDEtrNol29m2W7EXJZeXOUabZlISguCw'
    'bQIrCOSMEzAGVYhkA4QImxCZ2AyAoQkNYyRDGCpClCAHJ4Yo4QCGcJGhCwxgJRIV2SMJECqUyttI9yolS5hFBaMpjyogdUMigRXs'
    'YUFlGqCwKBaIG4TbQNuVYq8CkXSAt8kgQhgDFmXQ3nsuhHwgpRQxpir6We3QE+Q6qbQz0t/DD6BJCyEI2EnCXHFyyDOtp8tyRJa6'
    'EWsL5BCBqCggaHYHexUDAB5MNqnE+OLCP6hnJcFkE0uMLxbRfzP2cORmwibYZIupqlmpEs/QcQIAAAAAJobFMA2xeltyY5OAqaih'
    'sZLVgshoA4ywMMvGUJEGWYE2W1F3ZEcqsJGMBkcaFwNBCDMSCAAkhCQQK2PkgEAGWjZ2CUwMpm0wTRJZBSoAcIhDYpAFmIDKLn2j'
    'YRIWUcCO6UESGSNFixYSGwCJTrolBRHQVKuMqQypbYwAA5AAsQCmQQjBgnEhj2HIopBn6bCNE6cUA+ki2awviUauPumsbas2jADA'
    '7GwzRYx38vffjeAz7DfAR70AsFATxwDoVhoJvmuWMsX6xIIfI+qZya6Z6hpbBwQ/FuqZ6VuipiCUBJhkTjZXjcTESAKPr8cAAAAA'
    'iDZRKyYHx4paRVXFYlidNEJjMg3ENDGje4gqBC01XRQaNWETbSxjk1UQl1rhAkV6ayCQrCC5KchGDQYvIZZRYgujRlZJQUymw6iN'
    'jSwUgxoDgMAQ2CQUAAoL26saq2znTIQKwARg6LXDREGbbVaQQWDjIZVIgsbhHGGTF+aUinGh0FkUqOTQxqudk6bgjArFudmZ54Oe'
    'g88Qs5mEMAPl96zWrGaMGpT9wgJ6BPgAIYgNkmwH2DYWAE+mqqaKoKnIWh0UAH5bxrpG+uLCF+yBcbcsXIoVixe+YA+KHymcFrlT'
    'NTMjQaQZlYk800pIlZhRKdEJvECRzFUAAAAA8g7LutfQuBzvlDeopORZwbzmkw2qeIJhWbGaeFJ6ZAoiamFzKgAnFkbASQah4LWX'
    'whXKQBpgcNSxQRZECCIjYEGETiIqO31uYgPiiCWTCYxK1sNgL+0EYghqJgQJaFimnR6iCQwICAzIuEEo8ML0ADS0zxRClC8BRDRU'
    'kNm2SLEeYr0htsvDs1SNoT+I2IMTpM9sZguogCyZ5rI98oqZxGAbAoEVledIwFS9y9IqWxIGK64WAREJWw4BAF5LhrhH+BI/cIM9'
    'MLklM1wiWbxkb7BHGF+QNZFBIrZimyynUipJkJoCAAAAUKLVK1ux35tYmheaZjNKbabdLDYmYhGIZzWtWBhhDIpsyK1X0u+NSLPA'
    'YAWLLRkw0BE1ZQeBMzWkkCAKqYMQ2lgUJtwBJdiFL+HdWnTD+JHwYjCduARex17XilrM3kTXyrQwYbnkzOwxiZMQ3AuQSQEtOQcs'
    'YEFpiXXYU7AVQTsaS4gc3+VCaueAoUqLhc1oZLAFEMTlWsU+T8ymY/sncpJfAFnrNvs7zVRCteQw3hoAiIBOD1gW2LAvNUYR72MD'
    'shzG4rsvNUIBvkomUIrVQ3kQD6s9KEklE0SKZSkv0Y3AHiH8BgCAXosTrYQxMlupqojKmwsAAAAAggKAW6ya+4ZjUmz0+V4aidY1'
    '6poaiZSMuJloLTYbRxr6sbauXoyBdyVyGC+TOAyplgEQ4U4IGWNUIwTRZIUKkricAGgEtk0UoLaHghUsI1gsiBjZ4RK0cDzIxr61'
    'AFgXQPfE2TCrb+8COlVl7IBVriqsWj0NSRgMDFmmdN6lCoxCOhuDMa4gUoYdIVyeyOpVxTRgRpBcZqJmgGbCsgaMEO0AAiEAyYvr'
    'cvzWiZXrVJrv8Q/5Xhft3Cq3jbTw6QpEOgnsJMpIEsIh7hVLN4E2bAAAMPLVXlXZ1XVnzs9QsACeS8a6R2vxCwfsgdJcMhUt6pPw'
    'GzbYA6VvgpoUlJUA+j0mN1NMnpVSUMKNdgEAAABg0NJubdaWu/3R9KLaiDTOOX2yUTOMpt+gIkF4TpgVSKEDmdZRAIcQs7dRgJQ4'
    'M55FeCBIKYlrlsjchEHIDuS2JdPVmLYYBRTLeBH0tBpDeOIGS5gwAgOYhYMoZKUwEJF24NXsgqme6bSlSQlg3NHYrbWNK8GDx2Aw'
    'HbcAgVgAa1IyL9rxConAikJkz0g+kXKUacKyFHHHX5zgq9HM7Mhc8Kmkxc3MXmXSwD8AgLAdyKtN59ULBJgwsKQoEiAKpqFYjlJT'
    'AH4rpiLF1sELXxXsEaa1Y8hSsnaIF97K2CNM3oSoTENWsgCbad0Gw+FUqqTckvgCAAAAoKIT7JBf7sIaurheMAxL1VRprTG1Siok'
    '+YxptJimktcJOIOK8Uh24NEoIpiDKqkiFkMKDBMRdghElwFjY8OSKyAXlr47BoiuSHgvA8KBSECyPF64uxRa1tHAjS3n5AIFLICO'
    'W2iCDHBhakKqIEOkdrWIRI6mUGTLntwo5nOXKhRZUI6BQW4N4SBB2Em7cIwLoFVcZJDcdS0YcalUWI98tvs9TfxBHwlrERjZMNOa'
    'ZuOHbNk9easfAiwJBYHtd1E1VRVlR0eLmAiqIoPKiAMhoggAPisGLMXWxYUD9kBprRgzn1QXq2qbqEemb0E4RaGcJbG9YXBzMpsH'
    'y9IRDaSdXQAAAACgzRqWVrU3eLpkI5RkaqP2+odThrdsh8K+EwmCDjFoQrCSJUJhYUOczq/vc1m2TVOMI3SeCCkFLuJgLDATKETN'
    'EnqZTK9+AEfYMD0EeEqAiEAN0SIDISQDrBCAHQSSQ8fVKMvQLLmJp5ZFBigYSUAlIAEhRgMwcpKY0I6TyZX3ngHaWBBCLkm72fGG'
    'fB8T/tmUZ52rlXSbcQNGsYyQlZ//dH5TwNI5oqUJbSE6IQAYgWNmARB2KHXZbEctHIb6dYBtSTOQY+vMiahhAAB+SyZMT5oT8LVP'
    'PSu5JSPZkrUJeNtSz0w+AlGvCFmEBILy1ElocuuwFFuDKVaDxrsAAAAAwKoRni3tNXbNJp3g7Qhv2Vu7yWt6VPajcoYaIooCgYCy'
    'iOxZ9LuQpUhobHotlZXMmQeJ60VGhEFoEVhL7a18rYzQkuM2mkAEOSdQg7pIwlGhXmJyXWLoRAYimBgG0ELZxCptS/3ooPUOA2kB'
    'EEJhH3AVMsASHB7YHqPKwkOGMHRVoagbJisOfelEkImsALDRwnLRzRe6i9KFp35L+Q1jv5ulG++lcm1Rp/jxJXQDAASWWYUxYlhm'
    'UlVVg8dZGquUzNmoWOjx6MRUAF5LJuOcvBqr5G1VZA8Va8lEnJJHYxXcVrFHGD8iKeuVIWtCSkCNmhRxEaC4ByePVKUEjdkbBAAA'
    'APAYRNQYFcWKNVuDtl45WHHbHn2CrRAXiTu7XoQsGIqhoJpYh2g22Fg2gQWGAiBEWBnO1TB9ARtKVitohMC24zZGNJJYFgmwJaJy'
    'UyYLkqklcm37k4kdtsC2ekJBC+BdSkKpnSHBIiBLDgZKUhIkOBlFzGSC5r4mNyIFrDJGIdNjBkNFjQdJTUHJPGrHBlTTwhBaWC++'
    'n4e41KrNtJqOGLRuezKo033JNrHdCwIjkACBQFoCAEP+n3rHoKCoKKqsb6KitlBVgxFqiNoAwvFOEAoD/lvWvsZ4033iDfbApLcs'
    'TWmsT6F+4qmMPVD6AeVJyCyLAAFqogxiVq5UxabSEAhfCwAAAEC0at3Tu9va1xha9F0T+Wu7bKjeOnasPhqz9aZpIEXA6u4ABw6k'
    'pbGNAyFiKgsAJwYFgIN1sMZAYwjt1QeWww7IoZFGxYJwmhAtAQSw4BW1ygghd4sUK4U/NwqEBpiaypCJRaFKSAala2AdVLZogpWx'
    'EmAAmXmf5ouojUiWHkA5bYkSK6CW+VWBhwmAQfEANQRMAzIWEiYJq9SiF99lQcLmiCuRq0YSX2qHcA0mtXI3HvrSBLFPJSk4iw5N'
    'zGcscCtj27aN9gM/2wYf/mtmugQOoEE9Euk1Y1OSxQTRsJbWo+KbzCgnJVogZIutZrFVbGIkcpO+gwEAAIBool0/Ot7q9/ILEUni'
    'jcGYU6NJojibGZBlr+TpCIra8XRX6ld0L9XLLaEdPKHWwIuNC7FAgxUUNoqWCmRnQkKTJFQbt7CFAYRBZFTOGIAsFSji8argKipy'
    'FQgoMwxVFdkZEVNGJC4bFgEA0BNT4QhEEkHSdBaZegDdgcjCHaFGgAERd2lS5pqaJHX1DSOQbr/6FGSum2ZfzNY3iL79jvb/DCOO'
    '3lMyMeqbMAxhB5CwxCIj2+5SATCxEmyrVyCFfvYeA2H16syiYmHxRmQ3/LUVl/Y7753dk3Wb8OgaAwaeG4aihrhYFNOCPVDSK8a6'
    'RdTBZXgqYw+I3EiAXWZOVTXYhBoIcbYAAAAAaJNZ7KmBzTQcmoMxjiIRw0zNqeko3gC2oxpitKslNE3UJRobRxlvdogNIDQibbCo'
    'ZUVt0GCBjNecdNrE4kbILBQJpJTCUEikI0EKFK5Q6zJg0ZCxJzTldmlIsFIjQYRGFG7kQmU1kVm08UfXbjI+mcSRKxu1ZTH+JruX'
    'upwYBhoo1lEt08Z47LgnFWxD00pJ/OsyIgMsDCBZVHqaxnjmU2dm0n9/yz/XBdnh6V3SLj2KT8WDwoBBQjgIFcpubtXbzb7xzeUm'
    'aGUZC33duYnfYnXkDAC+O2a6xMakPfAH9sDYOxayJMWk9fgBe2C82QSMGXtVqlwp0eERXrBfAAAAANBQL1Kv1ZqwNEamI6nFqGH4'
    'JsuUObY3oYB5gDnCA1NNRUcjgqgZqkoCBgDFgYMQGwkRCogMBowI0wYACJ0OGVULADkwkJll514TCJIkwOOgEQlEtjHIAhWSXIbV'
    'Za8LqySN2FxRT1gAbdEpBCk3FTIISdVWNiECVqfORHdXc7IisCshAK8lrZFcsPK6mV3WZ+dzMAoxD1rGLCRVfBnRwLKX0fLLeJ9h'
    'VpN3zwvbKkPP+8IAbr1v7yMQHSWGiCL2imRCWNGclTzD1rXKGlEFAN5bFrJG+uKBL9gDYy9ZyBJ84oUfsAdKbjYNMEs/alQalSoy'
    'SGhdAAAAAJQ62BpKvEqWkOTaxUBKXHFwTI7bLGolhppozJhBrIYlwqvU2rsyKlDyaBhko7KiWACBBGpsLGxGBhwaCYQspHCxg4DN'
    'RRp5IrJaA10OCZGFEhpIBwMgYDDubgibBJCIADppZQaWXCLJBEOSWnEE43K32zSrAmN7ESxQWkWBKUoA2F2TgiWVgLeiExFLIQhg'
    'lEJQjQOAQIBgMTZgwCz4/kw045KOm67p5Ayr/tEhNzA+MZ2zvemvc1zEwKr+daK7GCqwSkevSXUFFUHF8pErrlU0AR5c1q5FeOOB'
    't8Swh8XfsjA11MQLTxkL9sDkZtsmQBtbsZVGMyUmUES+2SAAAAAApptKYrSL96r+SI6jk4l3dq0jUTHo132TYSYHrH6J7cYmk72m'
    'orLZEqaQwr2h0hYAAsW2jElhUDgyvMSQkwuEgIW8IAOOYDUUxFYyQ5FgMTGWClGhwEysxIyIiIDA3cJlkoRcbMSEcYed0BXUDmgD'
    'jMK/UpAalYBwMEZAxkafnuoC4BErAs8jBZ1yrJTPefpH2gSEXJllbhl+UK758uQyCJABeJZIQsRBsB/McNHphclBmMTUSkgYZFk7'
    '7wCwAMTVCp9syWq8YbkL5v2Kr63ZB747hqYnmxMEbxP2wCSXDGUpbDtYKE+oZyUvQlanJSHSPujKqQZbKfA0hq8LAAAAgJxOZ3gt'
    'S0+c5g/ActzNEUtj5OgDDhh7bDKWxNp1DnWUqU6tqCYSLgwDo3KC5HoQ0PfgfrdAAAopjENJnwdXzNPMNU+yjZDoKMdmvAO1CgWY'
    'XEbEKlBPUW4tp6V1g4Rj5OzCnjZAC5bVZRKtjO4C5Lv6hGZbgdZABHTF946FNiQJlmdpqRiEXZBx6DmkOnDISg1TA4CIMCINRHwS'
    'IgnXvTVkOIIVKwkOgyYdyDKfcKMq10hy2PwtywKbWDY2/MUo6gEAvO99Xbru5T1YVGSfqqjNPkMyVADea6amJWsTRE+wh0puzUC3'
    'ZDUBT7CHSt4EkzMoyCyAyLUNthJaI9EJhEi4WwAAAICUAqLTHJObM4MRiTOUlJRelP5YN8weXZZr8nxdGZqChgGGiAgqyDAaw7Fk'
    'nEyzcEyZMkAs1ARJjIhm+JJOJDsQNtkDTsgIm5FtpJarHVFVgsGmt4ICUHKB6oYXL562DhjWhcA0gbTgtnDsHkTFY9FqLJmgrF13'
    'VS2FJGthYSDJsEMBIGZCJi1gMlKyXWHw1VXWu2ah3o0cFl63cpuE5W7enoPkTTkt4WRu5SRcmbpvyA3lyzaUqODanlEokEIsTGz7'
    'tjeMupaRhAI+K4YmJvOLFw7YA6KzYiBjbF289G5b6pnoByJrCxknW2QIEHXGITpnMqBqjFSpKqh8/QIAAABAMftmdNuYdLJML80B'
    'bVn97qMNHkeHdsRuL7GCEAQtZzQEECFt4Eg2gRtAJMYqCFDTqVBCmHSidAkytJCFZaDLttYOiaUJHYBAZnVYMEKrBUzCLoQxMOMu'
    'kQlpKw4rERHKZVCeRORESYwjAemiwYQDRoFE4SZyW41HoOXphAKwcAeKITHpaEIsL5OxAUgLQKENCbLBAKEvl0iurYqfkfhMvrvP'
    '1yachYukxN5afuzfDR2B8U7qJRsjsDGB9ukEIiLXxkbQswinH1GVh8dfIEbOfHhrgCoAPjsGuISYxBVvsAdKYskEaCEmCL6I7AGT'
    'dwgxPYMkFwFtYc/cMWxVYthgkHsuAAAAABKW8L5qUnew8rOYps1SNPlIG6rKN43GYIR2Sm4wiXxNQWvIz6YL+wxfExEGkGxiQJjQ'
    'YAgU8fIilgMNnkAAgGsFYxQWANHv0MzIlJRIBiBHoRpJRBJUGaeBQIFMAzgNq0XcUgN0GQnhnGnwQjMBjZWmY5cNop54tjslhmPU'
    'Ta67jMAkQIBUwBg7RBLyX30nloOzP6tMJzLFWnFZ9TchMp7Gh9GiSA2YLxpWLASBZQmkvWpobITDWLaN1dr2jSzIp5zYffBIW5aM'
    '1oUoAN5L1jrG+KGuuKGelfSWpY4xcagXbqinkhtpgWmxFZurUmJK5YXcIAAAAACGWI2EBEs8XvOmVpIAklUbEh2bTHFW7dTIt6um'
    'auZbJo2hwiztAhE1oNDKANSmZSMsacCKjCxF1F0yG4w6RIACB8bdgCGgHA62Qmxw9lEvsC3J9mBqhTKiHaYKaBKqFbhsGLy0PYkw'
    'FRLDtAwYMl2SIuG2lkgDQASNVTzd4dapcDd/YBBYLyfcDcAK3XjopEgU2BgptEbq157Aqz+/lkQ9p9NFBR/7BX/K4Gtthux+8ES/'
    'O29mcRjIYEmWIwgjX2U+tAnAX0aB7W8Hvkumpkb2xSV722IPTXLL1JTQlu4X3mAPlXxEiHKGiFSFhNjtmFFZDexpDKZGk01BIjoX'
    'AAAAAOJYVTN86+2ueNI8ZUKf79/jpZZuJjLcdmr0QIZaiIGKGLhEO6aJyGhqkYf2CrA6K4lEWGMjG3aeAQEspFoalBYLbNyJgmnG'
    'riKKwxRdxujMc8Ve5XlXdna6g6FaC7Irl/IoqNUyS65F+lJtZ1sIkyGaQgkQVAJ7oTT3hHZhFPdHcrajdNUSG3NEAhavKOPsLCgX'
    'ug42wD4QScjsKICYrf7l351T5flTLyF0rmum9JGzWkiqYqYRqf78BMBEAmOB2W5sCQAQciTYo9DSraC4yDBlR/bvWl5n2lUjjzQA'
    'vktmokXGxIUn2CNAfsvM1aRawBfsoeJNLy3QHrZRqWqkZg4xITg3AAAAAIzKaJqze7s3kiM3ZgmmRFjXcs/BwW6USI2t5vdaS+nR'
    'I6pzOaWwGlaAyy3xTgMZ3LDvhDLYghYeQtbuCrwiixYWAKgCcFqwYkVJKIIFs9pAntLIJA5wgrAKJwAwAEZXdpHVeILJtz0rLHII'
    'DrWAEk0VW9MdeSFIBWqtXVQrwLWupj0ejULPRVlkxuApA6jErqYctT0mGIVqWKDbQy7NDiNJtjJeJOLWqwcjFkAAIKSpW1z9GobU'
    '8NxpLyEVxv+YVpTEdEZt26CYNgAA6EdxZCPJRsgftRZDNN2KnFdVHAAAAAC+O8a6xraDXnJbYw9Nc8dAtJg2sUqONfZg5GbTBugH'
    'ZwZMttgqpioYNKYFAAAAAGtD1U/QxKLGiC1Y63jMKT87d3ITqVE1+pI86Fyi1FBDqFRNhnZnQRuK3exIDQIjGVkAg7xzQ4IbkPJg'
    'sErGDlBUkF4lZDJlYA3AQCiZsEN3My+6QmxcE3RCJlQDEKRFe5qFEaLBNIVCjRtD2FghaXmtZMI2ARWRiyHnpnfaZAJ/HKDAgDAo'
    '3YKRwSYHIgpXo056pZ2006EDgWTyY5RSiJS//W3SsK1sMZ2P0k0eXMrfYhfL7aSRTipti3ABgyRJb+LrenDHtrG6hJZbBwCeW2as'
    'RtD4wAF7MPw1S9kiWHzgQD2bvAXKU4gdNLDYqophUypWKugcGAAAAKT35O+dkuhpOb5S+cqG87pllKT5WjzV3VA/l9Wtm5KCYVkd'
    'E0jGtRy0CkrJCs0SgBDIyChUOzYQxMaaTplehWWYgCIAShRGSCtKFjm0VhnhAJMlAZuRki+nqiWBn+PlvgOrgMi2DGg8K0MIwvJJ'
    'MPxG0lUENlh4scwQNvdgAMc0AECUAhUoxBzv6ygpS4LCBmNjhDdoawz68ZCFQ0xgsHfXBL2SPuSXlO3Pk5qZyhkGT7QobBFuQoFs'
    'Yjl00LGxZINDGcvuSru9MQIFIQbJqzEyAgC+O2a0JOLghYNazyW5YwhboiYeeJtVe6DkYpOwDpZ75GYzsYEqSRYAAACgiHq7Q6hS'
    '4uaIxWJpU7A08nPWNrYOZGTKdQySnzfasEjtQ1gOFmspIKNiPGWzNzQ4JBQL4QY0orQ6MLgEEokSBMSxcyoMgMyv7LSMRFZN5hCN'
    'BjYvmL7DiCHdo5iBaoTwFKFTvWTRVyo0TAW+CQA7tmGRRRWlVCBTlSayEBJghWJ5IdPwAipIQAIQLNBj8poCyohbCQsMFtjSrdZJ'
    'ZhWyy7NXkQAgDB1qH0ChsLxYsgzAgpEAqG9+a8eQC3V1xeFrSSS0ClCw2LZNiNCt9i3quBx+p8ykAr5LlqxG6OKFN9gjRHLJjNaE'
    'T3ziCfZQyc1m7oLJvtmsiqmZmCIkiPYYAAAAoIQGZhyG6GLiMLAx2xBEa5rGgqWYVoeYkXGRMW6C3nswba82ZVkyM7s+hA2MogoJ'
    'AYou0gfCI8AeIUIYTMWhjSAEYpcF2AgjUu5MyUFHmjLS2F6xKjvjJHwgBmIBBAwOUBlYJGzJZbQQ3azNCqrpGBARSwSDJohlhEGW'
    'kpQN6XpAzk8bKcIguphq01LCitFCW7IQiKDuOwNMwCS+YNMTd4K9bcRke6vxxlUv8ehWY2MjrBWFgVcj7D2hFMYJX3SkulaQhaWI'
    'qjFSVR0APkx2pkT44oUb7AFjcdmbFHTiwg31RORik7QVm1MxDFuBqH0XAAAAAGA2mclO2kRoMupWrcaIJAt6YOtR9lkM0USNA1kw'
    'aoQbKiIUUpTZsbDHkChAYSRJcQBAgJzggAoIZJCzgSyDkSu94oRpsrWAvNBuZZsOQGsAwhEUk8FSxk0QN35QgU0Z8XTY3YZ2Dqwj'
    'm2RAllW9QsqFOVfVOy8xj5fcRMpFMkIi47MYUAlQFiBnAsheGjWTxhIhBvcMAagwqJKaTznhbilSH+QQKptSj2Rxal+W2X8+M9Y2'
    'jhuFQdd0jfL0RNIMu0lFwTDVvLbOhFhgAgCeS4auxdbihRvqmclvmaWWrCbhhQP2gMnNph0Qycay3FVVVXZ4gY/WBQAAAAB+uvjD'
    'ic0xjSU3NMl+ag194nXTOhmlKQ9RtSn+QnsrJhmpmolY1KI8QWIpiIZhTUxkWQChLDBGignlgcBLDzZoWXGlhHpgSIwXeRJMSIKC'
    'WI2xwIAYEGbAxI1gZRoao6jKrMjEPkiVE6bjoAM0gjiWDGmwcRQCXosbW8KrNTTGW1QO0AnARHJD2CSosVsSjvAgkay5JNXEEsYy'
    '9sd8uAgIDCCgA1TYc+ncP0nmtJAY05CVa83tKwRyx0gGBTjoCqmNXRSvlqqoiJX9g6rs2dFFnkXmzKas0XF7MRFeXDaxR3XxoD3B'
    'HiopJptYozrxIr3BHhK52cwFFltm0siVEmuI5PFrEAAAAEBRtTiMUmtMCCkOIdIsmJZ6LO2liVVNJWvl249uNSbD83SFPJPShNq0'
    'I0MxNkAoAowlBKnEkYACkUlq6oOomUcKjxuG6UgIuT51XqltphIKE2J3REj3GJTYSGpaCwsCAI8TWuJKaKckChRXT1bkxqGNSUBd'
    'M4QIFW0E0URZPwuqnABGrN1lBMYEPmdeeC6pGyxniQCwDN4mvQq4NQ9OF18bboMYI2QhYa2HtrquVxtjnAyn8MQ0v7aS86GLETRf'
    'EhXFyHQOkiHcdOxYsrFlT2dnUwAAwI4JAAAAAACtNpMkDgAAAIFgkK9D/f8L+PH+/wLx7/v5/wvz9vz1/wP6/wj/Cfn/B/T/Dvn/'
    'Av8F/v8e/f8G+fj/Av709/8A/wb/BP39+P8G/wP/BPT/B15clm4ObUHytGCPKA0uSz3G+oLiCfZQyYW07KOa7KyUWImEzC4xAAAA'
    'AMBrUIekzmLt1NlwkDI2dZ9KXFFtblYh00Bqnw2GhVqbVrE0MEQMG2O0DqUo5ApKbRBTNcMKEnXI2GDUGpsA2RaxY8AiBLAHwEia'
    'lZKHhsUoise9WZQdgU07leTTBoEPFCVYARoEgLKaiSzOsdtcdhICNJnrOUgZARBKRAwtg0cdKnGA0bLk2lgiffIJ0DAD2F5N4Z18'
    'ckFboSSx9im0IGMRGnlpudWQ0JHVjKu8vvxhkBeC3y1f+x0kH+NIZeCerbuQARQ6tEW4Q5JDPRl821Wh9wXeSgYgxfrBh84Be6C0'
    'lYxAifXFh+xpxh5h/AYAQE6ycWrUmCOVpGM0uQoAAAAAVEgIdWupxxrtbjTrrI0oflSXau5pB9mI94JKkMgxxFamfKytYgQ5BCY0'
    'DmgjoORKGfgwgyBgCaJhIgQGEBjiLLANioemWGvGPdYYOqqQQKVMt5AttBpSXeRkRRIGDUgoZ63Fwh0g9IIh0IIGFrP22IRQKogv'
    'Deyv3qHTNXdfyBtKmqDP9DZlVCTQISSGaTRCAAt4evIuZBE7psBpyitEMQiBAHbCZFl/IW1qrpOifiYKyRbETQ+KM6EhMr5faMkc'
    'X4gsgwTAMrMEbDv0DcISKNSukS3HamU5VfVgAP5b9jJG5cRvpBvsgclu2cgYWOKHzm3CHhbfRCinQ8pIYIJtzkrsSCnxpIworgIA'
    'AACQQqr5BnJO2owVCRXOcVvSirUYkmCGmFasMGS1NxkEhxBhYkhRh0qJpgUmrhWwEISOUtgMypghKhbAIowYSPCS2QVY5NBa8ApS'
    '0zIQejWexQILuyBXgezVBbeTQAj3pEcmEaQxoDJGKAXZGdkaSSYmoRIMDIFCGLCMDRBQXWNL3gAQZ06RjTQ/cgSOEMaQhETChafS'
    'yj7VA28EE6Nsbpc/c9q9QRcEyAjwz+jHRatWltFiCWzQTFVh/vquJklGthz2jmk8VrgJXjuGPiWrQ3jhBnug5HaMXYqNQ3rhBnuo'
    '5EPIPJ3IrAghE05iNiRn2qAqJsXkYpIUjwQ+rgIAAACgZZpqUNf9o33pCi2jWR27jWYtL26wltSwYoI3VPR9V/RyGMESRphwnQEQ'
    'tAAEhCYlxyAIAjDGGIRYsGHUGinQIliNniFByJYIUaUwZfAJH8eIhA4gIdizHPEKm15kC4wVQtDFM7TCgb0YwBIAIAJymjDAJs0R'
    'AnEMdfI4IhQGRwY3bVDeixyg6FXa5IkXyQZhiGMLZGRQ3byt6QPNvkIWTcLVhSO86csxIRJpSzahFewlsKZfWy/eAJ5LxqJG1CR9'
    'yp5m7BEmuWTIaqIm4RfeZuyh4s1mCLDBaUkoFmVyFcvIx5PMLgAAAABccVA/5SjzdhqaXBlK62qaRqqOyYne2wzqyaoy1QZbFGVB'
    'Y7SCEAkthewgDUwIgxmEpSTtQCkjrhdIwWokKiAEIW8OuwIvhICxA4QiiE345BMamwMKXTgYNauw+x7UhlZ3Qg9qTK74ScrCvKKU'
    '9SQQ2EMgoWoLGAGRwS2KQMdV+Iy4BphlYRAUnjGVR3llsnkm8cN5X9jQQFY/ogcJjMHCXdI5oY0LPogbW0Ur1qP9KQhWy0YAG8vh'
    'HrOLGwmBo9rjuMN8e1ERUbERyUABXmvGuMW9aS98wR4Oa82Y1lBNu/BmsofFt4iU9WpjIsFOcGIMBveoXImpyGCYXQAAAABkiUL2'
    '9X0wl8+2MlVjDUmDttY+1NjVwPTBtCSUqlCJVqEJCS3CqiIyGyFMEMUehDBEJUQpV6SZSbjasSMQrM0IAZbBtFFQ2IkA1EgBjjA2'
    'kbo8lZBBYhAYxgYnhlRFguXBtYHipWxWgjglNwUh2DFqC7IybWOHZQBBkhUgGVIxGL4TtPcYprLTIJMQtZRNUNg2SNgKDYBBXkJZ'
    'AglhOfv11HxDPrWZpWHovGwMJudAkgn3bZACLIsA432keIht1IuORWOi+Yal2O/RNUb+AQBeS4a0RmOSfuGGeiq9JUNRI2LiE0+w'
    'ByZvQUQtmVGAMa2erVgOW5USXUEeIbNBAAAAABUTerzBFdtNi2YxpUoKWWyOjg0OdgrBjVE6JJGPGhIQhnJv7EgQOAEGacECGUyY'
    'MmtImsaXpAfXwqSLOC0g+a3EIyyxogBCQABBkvIJQgABMo0hlUarAAAYh+uAFGYPLGHQXdNYjKMysuhQJmCBFCYsgHRZCqSHgmgY'
    'M4OASTBnEHAsI4ngDumoYJ6czWtJegAZqNvo6ioml3GYqqzDBBjyWqeCSXLm1ykBjrsR2tSgoNNLoA1ix5Y3y/u2jIwx3jsWpiYx'
    'seKAPWKyO2amJHGw4gZ7lMkb5HQgIiMgjbWKZdiU2CKE6GwQAAAAALHdO69sU6M5hITivYtKrk9J1dRFyUhGt7W9pTEKURGQRg6r'
    'QwcgghSoZAwhIAFyd7hKAokVgREhwEjCyMCKripJVxIKAQYMpF59mQK8OIW0B6SosYfuBUYMQRfgChOMlBhDhd213SkjStgQQChF'
    'QwHFRm6pgCvlUaJGUWjJTQsLw0DcIKgOAAwCGec2ppExXKXjS/KNJ57278+EQUPyHs1k0QEVtzBq1vbAoEDIGO8TYjoi0D1ojBHa'
    'x0ZSXO2tHQBeS8awxjCJD2ywh0pzy4yVZGKSLhywB0reIiKyFikl6Aezii2miqUrUhJyFwAAAAC5xp7cW+IOthmjliwW06icXRWr'
    'tGLEZ8KKGSvU3GrCkkKISiF2sMkTCcvKFYQxwiaN7DAyQZVtT0kA2AIwxouwF7idyVeHUoAsxcQxgipi7PTQVWlKCoBEia0k9d0U'
    'Hk1ccQUopimnnpj4bgkRu4vpApdQaYZSNAUGIxwxot2dYqkV1SDHNAAsC+lz22AkNLxx7yCwBGgBWG+vJH8r9zuEvkt1QuhbWPIz'
    'UGEHJiEVVjojbCkgsIhtHCEkSbppQwBAzGzsTRV7VdmqAv5KJkCNjKU+8IR6NqklQ1yDL/mBJ9gDJW+ROGOecIwQ0Ev6wRaTR0op'
    'ECWjQQAAAIDmVqm/byeEQe+gppuWLM4J846N1gSpkpED7Y0Z4pJCS8UjbAJRw4Uc2EKiGwAgArucAMMKgRTNIfCBiagVhRZIwlgw'
    'hgBCQoEIyiESTp3LFSMSSBjidgFX99hpDUHbY7pKLZdoMgxaR5TaR4ssQyukaAClOyURSCB1EWDTwG8mRADJqgHvrZbbUZQQ1IAa'
    'KCc1mkiCdNUsKg5SMcbZ5KiehL/JiGxG6uKfXllmy3ubr3YFWdjGoYS6EKLQWJKFFEUCwcPCfxUqFH5aJnFPzpI/cIM9ZJJaJlhN'
    'xuITT7AHRH4AAEjRiKyNoJ+IhKpq1mCrlE/XFgAAAABoQkpOb6L9vXCG2bOMsSiN4qUlwchxZ6uYSmJQaR9mnRGXyy3cgsY1xnJI'
    'gMCYgErZWoFQEoojN4IG0RpiM4ISKAxisBFDKLkUC8DC0GLxBGV7QFm76geR4EXBtamxRXS5YkuJBcaiwEGIHEagyIhptGUAwo6V'
    'QAtyaHdmI1oyWlZMdQ4YNDEAyNNgmwhAYJalEXYiNGIRTIMhAAvjpF0kxUf5vt30TnCBU25TikjCRkgSlUqt01mmL2LIxXK8A2hW'
    'EzVHKqKmCtusoSQjLQEAHz4p/OD7ybYC/ks2MiVi8dB5gz0o+S0bWdJ04qXzRWoPlVxs2rR1imtpDK6lIcXTyVUAAAAARK3qYBWz'
    'KVucq7iCWppWshiZDBtBzWRVaGppS+yNjgzSnGImsJAjYcBANDQWLizB9FsPzwg0QOHQHgpkiwBZyOsPmJF4KTQYm8CSRYK8bPmi'
    'WjZnY5GVJugikyyibAswKJr9BlZIgjoXHDAuQqmD3ZlAAUIqiY3TUWa5pVZTIAXHkCRbwkUu2AbYlUOwkAGk9Xcim9eoDq0msMFx'
    'kMEuhVmgqrd7zqZDuMDWsP693esS+0iyjBXGw3jcjQk65gW6JRoOu5AtfjumrsTqJP3CDfZASS6ZxZTML+EDtxDsAdNnMmVtiihL'
    'AgBgK2pGaVSxdoJ8k6sAAAAAiJut6QhefNcAoATQSlDxbpWF/BgbhCSmrOg66zkoqSsC6sCiG4pADi3sMWBCYRsgCTBYGDTmUxOI'
    'IAjUlUWAsCIghQiFQsIuYcUFgEzKUAGotrERunIAMgaEYyH5WC/EigOJCBBBhAIACiVSDGAIbACQIKMGBGiIkdq0bUACGklmBSek'
    'AhHFSQOARYhabpkDJwx0QAZwEid9bRS2bjy+0Pr2TPQiYqGpCCgiC0xoHEEgSR1ZJvCuCQ24iy96j5Q6eU8C3kumpoY2SS/FE+wh'
    'Y2+ZmhbTJh6KG+whk5tNC7SDMwK4UzPlGpWIPPlGFwAAAABgT1CfkJg2aKy4FsOKqcGw2JwbtCpmpGmF9+aCDRPfGMQbVRQvjKE2'
    'SQqTbSYNICOBAzEgYS8IAKRU0ksp8AxWxDYEts8CN/PECgBKxkAYIYyvUrcRC0tItQUEgJFlUCewCCzFLLJRVezQiMyFSAmTRLHC'
    'HImBJrYAKm7A4BBisABHopHxJFZVHEMBSgcylEVyET7r2ktVLmCIhCJfVQSTuZP+b8LCqUwzcjb/UJdhDgYZQCIIbaK2JWHtFFgA'
    'EUbYAEIwTTOraaCWhpgq3jtmvsbowSLZYA+J/pKFaRF6sOKAPcr0waYFyIxdiQy2Yumiq1i26LQSKapBAAAAADUrtdRGtWjMqKnV'
    'DAFtOctL5yG9YaamWtiIhR1YKkpGadB0pliyGzAOhHHQIcJSyqsiMQ1RFYFIqxgIVhOMAWHJjUx41/fp6SsA7ya/QUKQ5MCEnWoI'
    'U2OjdWUsRp5VC4mzoTVSGiG7MEsGUUk2cx14lVkgSEVjAJchDmFiQawBAouRAHzYp2dUkl3iwBJ9SIBuEL5f6hMahCkVdkf/8rNF'
    'dToBeVWTnZ3uEgKw/GyZUCjEvPI3dowQKcAAYGLLTWubfWMePDa+xsbihSfYAyXBZOdKMl28RF+wB0puNq2B7YWt2JRGpUpBCY9a'
    'AAAAAEhlZosTo1vcpuLGDHFUMcmpzg497FYG1NWKOWzlWy/H7HmVE6B20gSCvieAdVkHgwwKUp2AhMEOg5NTuT7WtRyAQ1rIiIFV'
    'ShubIBivJEWaC8ChRVINCflElqu0IKGEFppFZ+mFgEirHaI43UIoIWwmfttoUERGpggjZhlwKBaT1I5yROnWJIkoQWnMEtowOZFG'
    'ZVAsTAHYSD7kIkgCXy6yB0yrSzP11cjN9fhZYZ1baH95mB34ijO9Jhgc7YDO721HTddg7xF3YRBDMyPn7H3XnlWXoAC+SxaiRuri'
    'whfsoWIumYkaqUt4ib4m7IGSN0FtSYQoJHaDnTOLrVFsjAYJ1SAAAAAAwWqf0/vsrWM7GkWGs5EdZNrRl0pV7CVvrR6IVRahYuqg'
    '0aK46sjR6kY+UamvFIhBsCTQcjfALsAlADoQJ7QwToxAWCJcXArGdgBIpCRkibjMoJ2ABMu9YBYsMTPRYHJKEDo1isgKRBsQTrdt'
    'BCfdFQUipga9OZRcIWKNGYCEWNgAUBIoeO+buBMJWhTNQBqYAZY4k955T5HqdWTDR/7KeLHXRhlu4GQ1aPTl3WgYn6Kn6Wu4fDuX'
    'VRlJUQWSJEW0M2BhP+29zcgC/jtmuoU4eAmeZuwBk14xMykyLj7wBHvA9GaHANFL28gj5dFkWCmefLlBAAAAAFUHM7JYk7wZaZeQ'
    'ldKVhFhSP8I+OByyZEgydhYrtsWiFKRjJzetBKi3M4iEBsAGGwBAUpjZQSNAWFHaLcwY8PMCxGgtr5EEIbCiDAIiFSoSqIWWCBgA'
    'Gffi6eee7GSI7DBycNnoUn46XaFM+ZiJKsjlxCqoElWKgBZuZr8/ekNTC0Th4MPu3UDB3moXNpdAeN8vkgQytplBGBQYNFT4qtBP'
    'rbLWCYOR2CEQKDMbV/hWbgLDiunsYEInfREAUSSDZCC4LCyBAj3Ju716+WPfRL3z7lt2GFpIlgA+XC4xJpNL/N3qjcAeYewlR+0b'
    'K7cpgMsN9ojJg0VIkBSnkrBxrTKbRhWdoDq7AAAAABAxzAZNLYlWE0erjXy89dklX7HEhh5IpnUnQzqkTdMRjQspDEASUkM9tSB8'
    'IQjkMXMStkXiRmAZEskxBgTB6sDyoMCywXQZsbRAxZTr3h1RdhylFoCaqTnt0guF47XkLHUp81CsNlvUPLFtY6RxxyV3rmqvCUxF'
    'aQpF7oGpgWUt7DyGMFBdiRVPEFq1qdEwrAJ65slcCtqnv74TEx7Gb/8q6jBGem9a3Nv+7GhyiMmVazf4/T2eZGQZKeyqEwSy/BlY'
    '95hqHj1S5MaVqePs2LPX7uNBRAG+W8amxcbiIXkjZA+V5JaxbpG+xJfgjZA9JHwLqTYEUcmEdj/Txs2hopzYSgaeJN4gAAAAACqS'
    'nRZjWWwzUtxKvU8eSdYEiSGagWDYaaeaalIp2kZooSMbwAQbn0NjClbJgAY5FwpKwjUGKao+BGAV7Rq5RQQQsLIYgLTSCBY5azhe'
    'coCBGGwnCMBpT7rioSYwPalqFjIaH+XwzcdDBIMgNtyErKnIAqVBZQwmxmAoIZoARjLM4iLxkDK4ZzQikNTSw871iR2gaDMDXJAa'
    'uUIgKqKgz6VVPNrg3G9N6n51KwJAICvAIIlYRVmTExURJLkJ+ltjS7HijQB+O2Y6xugk/cIT7CFjLZlKn+SH+KF6WmZ7wOQjkupU'
    'SlGkgBBZRG3AU5DHZwRAcarYlFgOMRCqbxAAAACAYMSs36KRi8y9sjfqs5F42dRE/wlP0r5CCr2rgPc6AAiNSoGMq1vYDo0MMohR'
    'B6HwNUmaQAQ3AgKMvFha0yZA8rpIIGOKUIaAtBECIAPZHkyxCEh0bHVlX2loywAFEy+OIglkIq0iupVQ1OAx7ZBVRJCtltxQK1nb'
    'GoHSR8jqpozTFZiwaiS1AJsbDISBpeZvMw46w5CnDi9v6wVBZiB7L81cBGzN3L3S6yRijAKEhOSIiVqEkkwYGFTzLRFBDENHGYKF'
    '1UCn44sAXlzWvgadgK8Ze5RJctn5GljAE+wRk5sNehiDJTA5KxWTimEkPClagwAAAAA5NU2rQ4XFFFtTIpIJab2B2rTh2pNdLCoY'
    'tZgG1ESrxhQLRkvm9d4xLCZL26lUbWJigsNACIeEhAJHAIUCII0wiGUFsQJawQBoDTRjKFDuTe5NVJYUIkOTALg7wLYksIoIM7xG'
    'uUghWQR0icbCaEQiroQA0hFuAgsXAeARABRgXmOSKO4RSuK1WahERiTuSrwrP092u4/Q1abAEE/kVU6QE5OZRO/xtMPsh/by1nUA'
    'CIykcBemGxU1DEUQRXSUJWpLgRQ874x8N947FqVk8IMLN9gjRG/HuKRctAl6txH2UMkzbdr1sxUmRiQAgG1UZmuwxUpI4M78BQAA'
    'AFAZhb6G71TdJQUIpYIQxy410tpG/iSuI0yNUOIjctYjJX9URNN0FUDQmqo2zOaWm0qD27ZxWnGqYhshk8JOkJEBRyAGNBBosdXN'
    'wjoWwrZY2QR7qHDB5nSkeDFxuUpQSU7GYEo4gXZHSlZEDClyyZssVDpxGTKywotwZ84QSVA4l43IQgqRKOXQBjImYR1BjtzJdApP'
    'IKAEXRntuVCLRYAAYat0RPFtg5O6u8VpJtwbVG50uuvtFNz3krlgkgzWxghhoyAGBQKBiA0YvKexnrqyAwnhZV0sS0YGfjuGtEXU'
    'xCr4GmGPEr0lQ9Ei42DF2wh7lOmLlGqSKEh7cThVM7FDNGgvAAAAAGqs0SGhM4mIsVDTQDLbG7asWupawrBUa8MQB5NSbcmXsrFI'
    'AA1R8SCFG2MILGMRD8aBUUkscjxgRbfQhOM0w0iCTbCRRLCTUAUYAzAYXGsEI0xMCbsGPCUGMCs4kLyGgG3jsRrUfZo9WcNmL2F2'
    'obFqkr6XmZa8TDYUvim8GyCEu9Ecmj6w6MFaQcAOYFGwWcZ0BggjBCbHbjlly5OjFpZjJAmk0D2X+Vefkhtu335avoEpKd0J2yoI'
    'CYkiI2NUVU1AxoUD70EdDBQAHmzWukV441PwRdgeFoPNRtfgTXhJvkjaw+KNAJhgS7mYPKqKEAOhGgQAAABQE4vpmIjNubI1Boc6'
    'Kq5hc6PUSVdTTVDDIrWw6muKnKmomDldoUAoiokdhjYAkiBMQiIl63oBQBIYCGg3HXmF2A0BMEkNNE7bUVOh0qHdIorEmo7pNE88'
    'RQojLTgO1YQYOvAYuPb1mCupIL7JYUVYBcrYKrmHMQy4wmGJIU6QIjXItQ5JYzCqTgCYeBi1mdQYWloEgIVaRl7AHgct4wAAy3jN'
    'r3AoJM/z8e0QBBCtmvfdFA3/wIgpkrZs25+BoVcTUAx01nEMKLjpFerJtLYVx74JjQS+WxauRYom/sIb7OFwtyxMi9L4hSfYQ8WX'
    'RFkjMgohz2lBVS5OscUS0glodQEAAAAgRozIJZ2ecureQTVO15Jk5mQ0XvZm3RoTo7MXiz0nFkOeCW0NTSbhFsQbhwJjFRaAARtq'
    'pIpN7JbBoSkLGQeCIggGJI1AsoxhMZFaDhYIDCBaybpYDCsILEbSpAkXYplSkBAUBGZtq9/JTC60EQW4ssxSjMuyRgiRSvrmOABY'
    'm4IBEABaDdCASx1qICWS90TzVVWsxgJkMO5/kJ4UaBU/UdjJPcI7IYQAGXLid4U4AybJfIlvJciA5IjYEgLZNrpCQcgiS0LYgQJM'
    'SkaWPBl2ZI+KCd5rpn5MtSV+CDbU80huGboWr8Un4TDV08iHIGtEZIFIMslUp5DiTAo02cTWaBYbDJLRAgAAACDeWL9btGa3iup9'
    'eqJ/5a29clWoMxjObWXTbd7RQKghhiAWoUDaE+kllRaMGS+fp7ykr8yDdG/mTzQY4wAw9qLBIgyhLWWQB4W5xDAQQXEGe2kMuLBn'
    'NeYxuAFLfrMgynWdAdNPighahHbTMzCqJqOpVLchjpcWoHFZQiG8DJPMCvaWSlCpEiCiKISXqEEhyg4AsI0IYoyMEJoWQiS8RRqV'
    'uA4S/GODkbsQbWQ9+1F0Dx2GBmNv6hDIUoTBkmUDRB1igsCSJNAAPmsGMkXGxAtHIOqZyawZmZQUExcO1BORbwAAZAtnMmBUsXlU'
    'MVJBdJ8YAAAAQBYIiIn43B+ORlb+R87mVNNQqKY3dOFqq140ELldBq7AM19oZRiMJlp3uWOStLs+wN1YrJXqADC91kICkYCEWAAE'
    'ZhQ6NgKMGVAAAjA4xURuXE2pHKYybmF43JT6CgBQ28Y9C1AMwYW7Jl230jZrnFyeNmih4Pner4P3c9WjeQTES0OosiaycgA8ORM3'
    'hbCwB4KeaiVAth2pwqE1sZhAWIDaEz4sDiMqAGEvVPm1DRAqwTIgoCvLDjJ2upzyWq9FLEI+ftsgIyMMjpAUUUZlYKGSl2HqbiYs'
    '91qorBEFBcHaEcOwu9uNjZEcWgrYBSAAnluGrsW0iZfiCfWsJLeMfY+txgMH6rnkLaSyjiIURQH0km2wLDsqFROUULkFAAAAiA7R'
    'OoshwLTNIEgcWxg23bmRiZEImAZZ7VMvNURZQTQBS6HQuDCYJh6SOKWSRVAm1tqxl8e7JAw1Y0JhQSdxyLLSUcbpxlAsEpbKxMN7'
    'GzW5ClAOLRBYruzahtkENXGiJOjtZFIkTkJnT0kxjSwWBNCYkpMAJSoJMl/UiWkCA1MgoHGSREYDxa2xwptjqIZI+CQT0mE1JwRm'
    'TXubWdRzziz/OwbNXRtjZw8wQxdYQmB2xgYpiJFkwPj5RY9NIEDd0BsPyVihnp67z9KTBF47BqLF1CQ/cMiB7RGT2zEQY4wvVhyw'
    'Rxg/pMiZgoisBKTMzJqAtYqtGsWUEqk5AAAAANTkVjXFlRTUdKu9QjPN9e121VpVtVf7rNkVDMlQUwxjASISDgJjmgCHCBUgGhZQ'
    'AIxZAyPGI0YAyIJwhcEkXHfM3Y3BExCgMLQAspxeMTaC8YoZ0QP20A0Q4SWqAaYoR/Fa0xpf9uN2x66y7QQRl6pNUEaiFiwAFEjl'
    'bhYAUYgRij4IkkySsJcjQYcs0iRJKxcCbHAA7tDqoSOdbZG0emLlxdn+6lbsnJOnpB6ImA5dByJEXYQswMjugE1wq0GhQdpCh+o8'
    'CdnyjQ0NHRwJAAAAAB5cNinFioMPvMEeAg0m65SSxMQLb6hnIBci2mEWW8XNMgzLk8cj/QQAAADwYhdTLWqqg9XRMPE0yYxgebud'
    'Fm2XkSKE2jFBTEcIFPE0TW+zUhJECSIMBEaLQICwZK22BMGhkB27PpkVrdjCWKiK1TkByCgUQROGDi1HYBYQBhAB4JYYsAjESpwh'
    'g8UgBcAsA1JG5E8b7DMCu4veQKqkYdvlWtMi7I6EOCafcq28PGKsFxfwwg8Jlo0JJSY0JZE9ENAzJ41RzSxuT8QEs0z2DDX0fYDQ'
    'HatFbJIvU9HAtgX7bQCxLdDzOi5q68bKDsIWQCAAmZt9AQAAAJ5bxqbFxqR+4An1VLJLxq5F1pI/cKCej3xIWc7MpAgJCJVyQgZz'
    'sJWqio1Eg9QQAwAAgJKNO0YjIf2WkRJv4rfc4+ux+1IbxO7ECIJGhsYRasIwdMja2QRtFEBYxgplhAFkry2s8AFZ7oId4EKENiAk'
    '4UDYjMqYIBTgMAQoHBaSofDTs8zGeE3KixByepTrCnF1HJjQTdsoElY4NoWGFqYcg40hgsYYVw7hGOgOwBJela3VnkAYLHA0SZiU'
    'jQUY++zB4MLozWR7JRU8AIMNEUKgOWw5V5NF25ndtbvkHGCQ3EUyxhbIXQn2mlCSCIBQxo9jhVAKHwcA/joGokbqpH5iQz2btpIR'
    'Lkl6sGJAPZX+AAAI2ZuMyiDZm2xKY1QqgyTwtQAAAABAgQiEbvUeX3Nbt3UFcXkI7wGzxMxkQs2kHpQMUyxHaJp/R9NkuIM2AXoA'
    'io6U8pRdGppSYglYj5yIuBlCiJS7NpTwaJGNTcmEEYhwaWrtlIKsiijGq8tBkxGMgFFX8kOQRuoiRogM0gNQEk1tLrAQbLvQExHQ'
    'oKIRoXvFBTUCWgCE000ZCixwFuA0Id5LmOkZxwaPB5jVZoUQ2wa43PP983WWUXF0AyF/xj9neSbfNu3CiKjpJ6lSj98qrl4GxeBT'
    'yubJUtehAhtAEgDebWB9tBr+Wxa6hjrEDxyoZx/BZW1K8MUHbqhnxQth2JDJV+xki2UDCXJ3dgwAAAClmFZHh5q9JtlOk+tNMcKw'
    '1DyLbI31lpVSEKnMWexlREbjYQoBVig3EyoIw256617A1XmsFuFMd4J2CsrIsADAiCJSEy24g/aCFMAA6ok4+bVxIDtMgCnDglyz'
    'QkhHvDTN6t0HixZFB7vzAITyggAQRTKl2BZQEqRBQIigBQZXwgUcdmXL0JiFoSpQGnQ0bRlkWx7uFUUqc8ZDR8nqhzfAvErC9Ylx'
    'OSIju4A7ievIAAAAACCFXW3q7kvlDbuyECXTGKbBjujINZioAMO5ZB9Ivu4KAJ4rFrpm4GBFA3ugdFcsdEmmBwsG2AOlNxO9gTHD'
    '2kErVU5VqjEVAAAAADAVNWvS5FAv1lpTDh501mKxjy3O8UQsWNYoSx2TVcVCGBQRSwpFENoGxShwhEYArYKZmBW1TxUAXeEamDDE'
    'eEWjFDkWmMBjQhOYmQIEBQgCBBrtDgmyJywmMymQsLATA4o8CSiDRIlLrEUVtTDEq6tJYAEqRgUfRcbGA1wt1mDGhmqD5K4WxKAh'
    'AuUAzdLLGDkgBGRDz23sjFNUjTs8/+fk2/Tw/md0Y9A/CKUiARGrwQFmxpHx20aWQQrCwBEOFQaGFRAeRiStjQD+W9amxOik/sIN'
    '9lBJcFm7EuOT/Ikn2AOiDyZaAJFlZiUi5cY1TrPGSMUENZotAAAAAGoahqHWpjrSJA2E6LWcli8TbTJEVTNn1cxiVIUqldsh07YO'
    'HZFEGGF6vMlFFxO8OOHxAuhnC2OmgRATYIYKotiYzUJmIkhLAQAE0CSJulwkFCvpdoGhpcEQTZQLGBSrTRKPCI2FSGhwgIVzqCYz'
    'IhREwwAmJ3dAJnDhcjWo4ZIBygVVYcESN0AL6Hopcp/PHO6He6/PrQHxCpPG5Xip6q6vsPcHW2aAG8sGCSmbtxrYNuooVjew5JgB'
    'spswIkAAAAAIdQQA3lumZoysJb/wtGCPmASXWRxjYvEQfC1Se0TJzSDBBlvlSjVGJSU6BQAAAMBUNaYarZZ6Qz8xTaaiKhoSk6q9'
    'NqGota+mORz0jCEZmkEZqaxugG0mIwpFGIYCqADAAsB4ZMxiBltoKWMZbApwGDXh1ggwiIEyxAhbQOMQOUJdOfQACaI1SWHWAS9M'
    '3Wm5o5rSqhwPFDKkpNtUmwnLwpkwC+1242BwahSXAMkkWgHAzJoBqS6tAGQrnsA9jYCksUoD1gW4S9aRwLsyCY3+jaey1St2fK/M'
    'z/Z7acscYu+pv7d0xQp57CwvLdK5KTFGHeliKa4rcSt4loS7xlKDyQcAPkw2sUVq40MOT6PJHhz5LQvXY3Rx4Qn2sORmEBCBdXCK'
    'zTlVVkPgawEQAABQotQmK8NmNhxmrTYjJVKj8kPGwjXHPqmt1uratkeTOSw8H3EFcQjGZQlnVC1AEMIEXkhyK1xAIYp1BsnpGRjY'
    'LSBwdAmFgKBcuAXCjVYLBJCQRoaFIBtAuOJkqjMFqVzQXnlVSRB0WwWMy1tmKRqNafvs4hXRL7VRsECmbzJbQ2mSokJNGrahcIQG'
    'u9VGQ5emm1oGvABQ3XK1Kz2IJ4QAx/cbs5W/tT+OOdG5q77yUfx6PfrZZHiI7A0ik6McBe78va5gst0uKQi860MkyZIfunZkA7as'
    'gAMAvkvGZoyJJj4UT0fGHprslqEcE7HEh+YJ9lDJWwqVJFORgGDP7KiqJsMGEnTyFwAAAECaUVrsTYw6eghmierVnKTGKHYHS5xU'
    'rIy0Rctg4Wa4hCal6DlgjxmZEnuDgQC8YpC8BLDDEhUVK/NYCGENV60kFgJwCOQyYdzlpKMuioyBqbANNUiQE8DgFSiIQQASIqyA'
    'oDuo5UnBQKJIU1HT6+SCCZJmDB3MLO4czUaQuK1k9gfiVoVcOyjREof4RbVjJU2FP8E2Ps1S2xAJZNBoFJDesN3Wf7V1StNCQm9n'
    'Rn+usvr/zTWXW0xlUa+E9mXbIGg6oS9IOGJjd/teFsbgP7IFBv47pqknbwdwTNRzye+Ylp68DmBbqGelN7P0YGfYBltp5JRYNaCz'
    'BQAAAEAMtaujTdNYnh5u8kOYcR9yqrrXC71cxDAlZ3dWTezbMgEDbxN451bhFlp2uDWCVrnJEdkI2ZaICxxUbK6WKymIURBYFhKY'
    'SKKhIYDqMYQWEDRhAkBgBACblBCNJYneeEfdsR1VuAxZFKzqFiKUeoXAw/Ry0xUodCaTgUuWBjwJWTlskSgUhW4mFLbw8orjKF0j'
    'hbi7GlmBFRAW4FWu1eI+k/uaO+qqLi6SzSI0fwQ2IMKoqi5mtoKQAYglYwsj7MAdbAGhMAoscatsDAI+wtpsQAAeW4asRPriIXgb'
    'Uc/F2jKVJYbFA2+o55IXmHl6IvMot5FmqkpMIijPlpoAAAAA0kTYgxOtmnvFOMJnN8zMeyLbz2RXtCwycjDajh3VTGJhYoaJ5xp6'
    'm9bIVKiqUCDFTSURSmjXqEuCcEVelsWNp0DEFXmQACMFXgiIeFmwkwUI2y15GUDgSCkAkbrsbq8Ol95zenOCl3ZoCwqMEPbqOLEr'
    'EJi2DKyyoQwIxEJBiBtOMotuSGYAljmx6AVhDwCYuGIlyftYYHCgsNN5NoYFQIyMwB5BeU40ybvJsOrBurpJRAABGPTBETlx2KGQ'
    'hA07AWgv4K5bLt4HkGy0jxoAflyOtQZtwBPquZhcjqkGXVDcUM+PDybJzICUT0FcsOjp1GiyxaZAeMprMQAAACBmpaXRbEi2RAvN'
    'NVpaB8ktXNv4+iab3qra1Cjc4htAZFSeIxa2suRMDycTjo3T6YCCvSFQlqNxglbMQYRl74oq/TFaz1hMWakIcKgYmBEAQqQAUGTz'
    '2BJKtZamuzGDMSMAoHsUWVxJ0R/yaAr7YwTHRjkpvHosCRBLoyUiF0hDDeEklMsJsS9kNPaAM1PkStICbCNig8HLnA8F4wUT+7UB'
    'knoyx7nAjsOJnIjPBNHpK3C+4mu0ho/TTO/sck/vGCGCAOE4OGR/FHD+W9YyxsYhXfgBe6Cktyy1j41DeoneKiJ7YHIzKdrAFbaY'
    'KnaMNGKChGS+BQAAAICo1ZVLiXJCPD1v0knUj9ZrqFslLf9t1qOR1blByzaklZHkRap4Lcd6MsiRIFSIAQpJzgbPzh+MwB5WF9kg'
    'deFecWBZFiwIlWxEiFksQ4CjaacpBIie2cFEGEQpZDQ4F11UqZwexhiFEIjFabNaouplDK0YRvINIFzQtAirqBS2k1bN5NU50xkk'
    'IISSRJhgGkoFRQPVhmLJufgnDkxvZ6qw+DSt25m44RZIEvercsyiL2PsxwwgWUiIVUiIZ4Flgd9WamYQD0DRUOpimYgg7EdFRG+a'
    'GQC+S2YixYjDvHCDPVBSO8Y0Jvmlrbq8rbc9UPomQ/0UQUYAfbZUqXJVkyUaqNwCAAAAqEpSNX95keB/VLEE11I5OD5Go/dsoewr'
    'T9Ky7SZofoiuoCsFdqmIOHEAlNtJIDxJlHFFb0QiBgMYoRwXiRasHiw3dDirZ10criLwue8Xrm1VgBCmBCJ2AQNRAWBYsHHCoOww'
    'pOOraC3Tkw5budpylLm4IBkCkLuqIKKREVhCIKiYgYICl5cl5qZiVU5fIYaq2vokqrEEsiRfdDYPybvDEkzVwARdib18/dYcmMRs'
    'T6j/vIxQKAXYfpaRbCGZGAPCbbizkMLNAGAiEblLiAI7agD+W5YiReikfeIN9UzYaxYsRvUQfuEN9pDIW6aYapEhA+Rm2kZV8TUT'
    'U0FC0LzAAAAAQIzZuh8bVbT3bLiqyZVDUCdkMLlyg1Jj6iUjzTZVExbBTTepJrTC0FghAnU8udAC4SZOI1gbMFYswwgDYwIIJIEb'
    'AcVqZC9hRGraGOQYoJsQhDwMUjOCsmsiOnFA2np6WBCHIGSWWvnCDNJEVrq33yB4MliYLCOsEBiZNlK7RZ+G98L4AQJ/mzjKyaFB'
    'GIMpA4RGOP58OS9iw5mPe+hyVqT69agKPmXa2tb3LUbt6jtMESRBJGRhmcCsANyRDHuCEGwpMACoZIiugT13kczgAAgAvvulskTq'
    'wadctpl6ZpILxrLG+MGnbJqxB0wOgEjTZSRWbk5xKtNJdFpRwhsUAAAAgKDlNS2R6XpDJANLM1uSLSuDTdac5krFMotVw77sNn1n'
    'aDEWGTeSWAIrNGTwdRACQkxhAq6XSpYZjFCHDAwAoDikBEjGCZQEigA8SOFGIEHEPXYCCAGMQpxBEIKNkKgKC4c2s4IIl2ZoRbdw'
    'YmMgSydxLJz6dNQDAHBom0Z6KallQcgII8SGpd+HCWywcdcmD5K62I5JXO3bbYdkWDHGwsbUzkGS5iPDVaonCrL6gAw2shQJwCEG'
    'gb0qUG1/3N6XAAAAAF4rxqzE+MQHbqgnxloxpSlSD+kTB+whkzcRVKTIigiQXPRBrqpcxXKkQtSZAQAAACCozWoeQbsbEkYUdXYs'
    'DSXRajdwzYgEYwEHzHEQEBPJU7DORzBKVCUBIYUuEFJEyKEbk0YJ2JAgYrKFQikwRkNUEoWQiEgsFjkqKGKLTGMIlqIjCnCMzCqg'
    'EkhPupcGcFoyVHt9kYvYNZVb1XEFZqwBQxjDqpnQABOHiaQGQw1BSgDZNNDZly4yIQNeAdOtMlwpNRGQISCUIgpRtG1Icc19LDBC'
    'wE7qAhhjwqzaGzwsAgAbA2IGA5CQCQnVNU/R8oZpbEvYdLzbg6Wga8nQfdpAAQBUDwBPZ2dTAADASgoAAAAAAK02kyQPAAAABnY1'
    '7EX9/wH5+f8Z/wL+/wn/C/8E/wn/Auz9/PL57v8C/w33/wz/APb7/wH/C/j3/wD6/wH/DPL4+ff/Evv/Bf8F/w3/AvP4/v3+axax'
    'RtTEJ95Qz0p+zSLVSJ/4ENyo9WTyhixrZCorgFayxXAqVxVbwWAnBwAAAAC1RgUltCajN/SNLLa0brWu1WreGPdG5wbTrpmtLFQx'
    'pMMwezF7BmxDxEhEDi2MRZM9ISVv4H2s11IgHF0gCiM7jVGAZclmJFyOEQnGDgFgqMRYKgjJuY2NMoZRkx1OPn5dFk2FNegJFSro'
    'Za1lzdJ4raYiDwys4MbQCISDZFkRIA1Meq3vbSVhSxY00HEC5W4ANSjuCIQEGAfuE8wYChOfrrNSocQ3MMmXybcjdIWN2hRGGMBI'
    'Vtzgb1mEASEsARdmp8CSgWfUEydB/RMAfntmskTW4qH3NlPPJrdmqGvMnLh03rbUs8lbhCzrCSFDgHamJ0nUpgBwc7irmqOKBOWm'
    'BAAAADC2W3FHWjov2S+IixlL03atF29WH7PGZJFswRqsZ3M6TJLQJU80Cr/gDkwDNgEhFS15bm6tHpsgCIMIlgQYYrONwHGcQJl0'
    'AhCTMJBUlzE9ghRPhGhi9RqiyEtoSGLblC0IOyRNGIcwdiCg1BKW2N0BXchyO/u1IhjQCu6ErqyYgsEoGpcTBWHbUDEUA5A1g0DE'
    'JO1cQQZhvFPtV4rbm3gR8yVXT3cGfDobbz0saK17D+JBVg+IkAAZhDfj+mOMLAyWOqFlpy9OAJ5rZj4lj8ULf1DPirll5mLymHjh'
    'B+rJ5CNklnVkiKoIAlSrp2RysgmKU1XNSikQA9kEAAAAwAXT7ywarOlVOaWA2vo5ejdKq8C5Emtd7VCpWfUCoQ3GAQ6QBHYArQYn'
    'QIQ6Mh5kOCxiRQkbyUbLuyi9KLREgbBjBcICGwnCMcZgLFs03EpNQQ+GinBBQSFgxQAT4gQRFF3THoUTh1BrWkji5VPsAoAloEmv'
    'IAwJGIMGux2bSDgFiIgPfBmMgdB2YrQlgZf8LsOz77vcQgUbzrxLpkHS3L46ryGL8LJQ+UB0PKp6AFEVQ0FGa85QyXEiTet9SX5q'
    'fHACAB48Nj4l04MFP2CPEAkmC1eS6oDga8EeALnZADCsg51sHk225GnoMQAAAIAYqqnEXcPaZDYEq8bB0pt2ricnWCeWWqi5BZod'
    'W1ixsIJISWHGgQniCEMtNaITJ910TJsKBCyAtIJ8ylLbRhCDnXSAiCGpYaC3LNMFzBKAowZ5tBJ54/QMCBP0YgBsYrRCFNJBo1Ud'
    'mwIyABm8XDVsK9re5GpbBBgi7QyCzDUGLPAS/JVeBMotXWVUQAIYjAGsGAZDqSUbrEAyufbNs8wN5zdkZtqqX3E6pN2zBH/U5fwZ'
    'ny/2VEKXZ8ci7FuM9gWBAz3c2FYFWSArqpoGAN471qbEsqQVT7CHTHbLTKdkfigwoVZysy1gzbKtuSqPYhkpNN7y2wAAAAA0VmG5'
    'aJ6tmxI31BbFQulZkytrahjjYjItFhnjxwfGZteryA1VVWT20SBmeCMoUw5GC8HHJkE1BiQAaqFzaWCQWBtjy0IBs7oAI9cKLA6E'
    'QLQYhYk9xmDQghDSBNAgEIaOBAzJUqyxR+qczWFWaWHBzq0tYNazmOjKoUETKwJkKcuLM1tN4YwAGGBGZCphhM3OqAjVUC1sTrQr'
    'wiRqlCzP+e1jtcgP3pT2jAGQLVA89Wz8D5GFwQiIBYbYMmBbRM6oCKDjiD56AzcygFoML7HdexDDzYHz+wxVIR8RBUR2uHWSKvLL'
    'gS/CNwAAAAD+axa6xXpTiJ5G1BOT3zPVNdQEydNgraeSF2RZCUQZzMFWqlFM8VEE5eO1AAAAACKW5g3BNB27KCr55pjMTFnHtJKE'
    '0VLbC7dBG9277pCd0L2aCUfxbOJg9x2xgxLGQWFlYJiezsWE4IuhywImWOLFksECHMgCTCFAMjILCCGcAAJYhBdRkqwGsGSnqUjB'
    '0DmZ9CnB7BaaPhRFgWHAgWY6iO2BLqE3LNMbAFwCQ1YRJIalmpGnsvUpx5kUmRhsok73IACEAlrN0lMGPckGbCycwRhEj4GgW2nP'
    'ehjpM1TaB2BBGAQiBN6t+zMS1vMmOwzEfFEAvIt/I8ayZLBs/cTCB35rprLG+uLCF+yhSa6Z6RrriwtfsIcmb1A9jcyspkBrkrPt'
    'g6rBpJzYFEiE8lEBAAAAQA3SZcB413XdoG5WzX4kWCpbRWQVleIw3Etw8Jh1BR9HECLA4cZIhV0ORKmAxBYQEkAj2yypbFG4IePu'
    'tUAqpCr3RACPEGBZNDBuAnXL7VGwhI+JQKYkUNUa07hMKMmQzcJPdShFkcNstTTCKidbkKj1gsgiksXxGpXsBCGSTZDHU4GglVAI'
    'SkPTDZAZQjUAUSZhJPhcMiSPGalYA2qZVNwgwSKwiS0bReMDKyt8ANtgLcYo4+38SFuAo+xMGAAKEIAAzCVqCmJcfQkA/kvWqcT6'
    '4oE32EMgvWThS6RPXPiCPULkwfYAyFCnQnARAcXmVIMdFRwSqgsAAAAAVMVRjUFN6/FKHdzWFWyypnboNvfUakROOfQcA0IUIjGy'
    'kHQY0kCGoGGwVgKswUCLxGYVYEKFF+8JSBgDi5CNxFJaYR0aEXqz6MICAYmBxvIYCOQfHiGkYPAyykCAC0osqE2EmGx3VsaXuoZU'
    'cA+SedA0KwEBgnaBQW46ANHNDEikVgfPQqopvDomoZBW05Cw4kAEsLYtC5BXjMtJzUWwV2plzllWGoT09CQhyWhBABjZdiXW+UPE'
    'Lcrvyy9YXb3YL5MV/BKJBU0cAAtNzNy5H5CHwPlTD68AXhyWpSbrl0R0W7AHSorDJpXYuqRVNi3YQyYXu7Pso4qtwaTiyYvkaxAA'
    'AAAAQytrtiWTZCYaIspIVc+3trYtObGxkepIkjFVNoZY2gMmzeC1XwxzV3YFz3XZYHiRrNwBDrVYjS21a7BFjC3LgyUWu8iRAJBC'
    'YQsRroAsKxVaviBFGJBYjHCFvdVxdw6ihFDNziXWjp/lBCJ4r44rp+8obre1aTAO0NJagIRuSTK+6WIpCGo8dZfXwESUyV+LlfV0'
    'qEhYFjlGSVkBgDtXWxgw3Gliwu4ktNq7wb/e1XskQRIdIx8eABYwQlhKt8pGmTxTW4e+VHQxBziMWzgMQ9uSrf+fbhS5/h+8R2w+'
    'K4bUx/jBhRvsAZHaMaUx6CG8cMAeKPmAajWzlBVABFlWA7FWrqqqSsGAUrNBAAAAAMSo9tzU4LtiTVTf1Up1W1sUYxqwwapZJqaq'
    'DmvUDh2GwWpLDgxg2WGAJxjTAtyWIlADIdkQGCigkFCYirCWcNBAgwCscKBAQELRDr0aa4aSiMq0pucGSJA0VCN3LpgKBjGFbCoX'
    'eVVlvJShCcTIA4KWSt0OGUEiwC1nwfQsFIAwsSvTiSiIYIoCHHcDVWKImaIcDyDJVA7Himmda9kiveGbFvU+Jx1M2/pZxgKAAQmx'
    'OJfj5k0oY2x3JQsRB/N40o+E1EtP2Hp+RqFkAJCkN0kA/ks2JiZx8AsH6lnJL9m5mIxD/IUbuZ6V3HKTAD0MTq5iqxiWxx2cuQsA'
    'AAAAwUGs4oSDRoY0aMwUUGuo7Gej2dpBNXKEFTt01HIM5KCJTehJx/aEgQMGuY+LtAIDLDxNBJgEHDiNbYxHVpStEdgADgqPIwFt'
    'AAZBXFQTFXEfLtpVik8OMYKOTdJqRMLR9JlPkx1yJ85StmlQEKJJ6HhYoVDOjilJC2S2UaYYYU40UCSlKqXAJwEqx02+IGLjWIXI'
    'e1ogVgAFhB4RJ8A9Ac+9diJL2JEFOJTzyjK9wnnHNOvW1AGBDIaIbSwjA447FBaWEVeEFSqWOhbc6PnbPwhlHD2zPC1Kkh4rflx2'
    'cYyNAtEP2CMmx2aTxiRvwD+wB4cXm7CNqlS5qiJbSY8BEAAA4F01rWIRq4Gj3W5kVF2tZrWTM1ay6cjXlPw8O3o7crAcEAwMdAdn'
    'lL5bNEH2JtyzA3qHAZ6QDgeJSRkaY9orAiQZSU5h0DLWAAFDaIgkuyBIABkAelli0wJY3PzUloyhoTUOQQaK6iyvncBa1NqVwRTr'
    'eAK5phmW+y0K2WkbwBGUANwIYRYFGMDDmrSSpBZVFTMYMI2YMtkQgkZYxmCzGBsWMBY4rx3yb+l766ByIGknEBirs1L7VUbZ6Vu4'
    'VPGyijEVhgCOhNq/u7dlVVkl9oIopj5/myoBBQAePJa6xX3ihS/YQyK/YyFbNCblhScie6BkX+kqlqlRKUl48rUAAAAAoJgYVm3s'
    '7bTMbKdpmCmmJoiFmrYz2SEWIhlonpSvY5FaCaGxgnVVrkvKQkGGK3LiWadC7yYjASFExoYKoIyEAoRPCeHGfYzjjCcSUZzdKMBo'
    '6XKLIpfeY7eBwPYSxQNZFKqJWyqHyS3C4K2R5ClFY2hQpCS2EW1ISjYAg5Bwxi5wAagghFR0qSKKGhUgZGcum3ASkNFmn3b1P7M0'
    'oz6NIH5DEPJWOQMgO2e5TsiyCRX0pIMsdyxjYTnoSGDEC+Ftjtf/DT5M9iZFsoSL8jRhD4zDZGNqpC9pFTytsYeKN5O0YDc40QaV'
    'q2pUKkkQLQwAAAAgYsVwNBqsIurYpFiJosgwZlKzXncIaS9XpSSrldRnVUXkDMIgIFKtmsBipMGrNLJlS6FGYGFDKAqEqDIGUdFg'
    'LQ8yEBqFiAlJDISppIoQGWQBQGLoGEt0RxEkZvFEDHY3qqEzwyXO+aqh8s0e/ehuTVSaqT5ZSgjKQwAgekWChapuGAAgxDZgAIzB'
    'a14l6KFEVbOCRjWIbIgTLBtAFe1r+03rNyN7Le7W4MNKa2+OKzFkc0FjFgcvaghfAxKWA2FZKIxiCYdaZBtbipHFCAu+W6auFaYO'
    'LhwL9kDpbpm6FuMTL9GxFttDJh8yI2plRAYkSLVRlWKNianKzcRWkCc1GgQAAABQxGi71SUbKwrZ5OZjjF69FeMTLEaOOXsrAkol'
    'SKiIMApwiFqtxQBeCQkMVoroRwZCJHCnPWPVey0jIaQVTDlAMrYaAIoicgxJx4hyl20xmJB6BUw7GTUFOcvxXkkqtwnljVWr27T9'
    'rCIQKEKRVawlMFTPQqeiOh9SXAgRpCH8Oorb0hQQFm0ApDKgUBhCKAuQBNBbxgY6hgWIhKR5vC5wMiEoLlA7qn/83QFPEWTZDsEo'
    'tLEl4caYqOTFxiEAAOryLRwEIQDeW5ayBJ34xA32kEhvWcoUqRMv3GAPmFzINdZJF/eoVCwbQis6GgQAAABATYvYHE2rg2E62i0o'
    'iNXEtMxONqkdYhgKpmWaxYqA2aZaCKtw2OmQMRZxYWOEAwphIEEI4ukOiSfnY+af/k/3l33tWFiyYaEAMIE7EkB6AdskuHBB2p1U'
    'wygwhKjJLjsFrAjiEYSFB2XRsd2yDGCJJ6EiEGAhEB7iNPJmp4QMITNaDEM3yEQXKTzCaQUGsBx4nNtZaHJAgCdT9hoBWLIdt6C3'
    'OTog3wRPvG5/AjiyIAiDAATIhEIgEXdgL6GMhRQFknEXRYwkAf5KJkANvoRL8TRTzyaxZIRrhC8eiqcZe2DyFQBgS8U9ajAMK8XT'
    '2SAAAAAAUAEgzRU0taMaaJIV+DI0JMEiI8OKrREZ2Q+Q2Gct05blYIoAENFAmxrkaEioIDKA7TDEAoCEd4+5pQBhGEkDhAAVCtm2'
    '5qJP/IKAdGpQ0iIL08XqF0DIWLkATiYWDcaGGicBWAQEhmIBAIpoI6lWoeWgaTANKtEsxi7hyznmCJ4sSEjWFcgptuhFIUWJ1amM'
    'EkwIIFC4rvp2YNk5SIyNZYAuGDTOvKFhrHEu3XrhLra2tep5OIsBIxR4D2FoWyjA2JidgiiWImGoJ0IFBj5cjq5Emkl+4YZ6Nh0u'
    'J5di5JI/VAfq2eRGWjATjOKwLFvF0CEkyOPDAAAAAGA1bDYRu2OpWbUTUUFKa3dcSfLWXHNFzO6t00ejGrNrGnWAQ2WGYdBBsmhB'
    'BVpMqwwtRaPAQsTkV85zDeUUoXeRoADhzU2xrvRBmA0AAIQ+OD0NOoqmA5ClYjGRIbyWr7MMoHhgVJXW1GK6lRDgKQ2xTa4GZKCa'
    'UEYCCqARgckskluF8II8jVxD1iWTWJQZN7ztFKWobBTMRsTKgChw5ledzdHLlxO2JpWkdvOpTTn2vDHxrIOiHAphK5S811pXygIe'
    'TDapJvlixRvsobGXLHzN4BMET7AHJjeTY2C0wpkBYxSbKxUbeMqbDQIAAABgxi1mN2CNnBhnZzFTJG0eh7Xd8ty2mTBb5qgV6lVT'
    'cnBDRshRCcWMtkmoAjpxQRvHGtyACzkmF5SU6bIKkAVrBIRu44BqnIbClrMbJoOGhEYCCBTSdQU5XhWzAKYknBOpEZ5gmlkTMqh0'
    'D0jsRoGSZV3b1bsMbUoMysrUigWQigALWmKR1kMAGGrkWY8dgA1GuEmG6wXGlawYsBQGDE8kTX1gzKTEAR+e3u37LJ+4pz1kKGVE'
    'SzhWM30n0vsFO0DgQHHCpx07Y73ZCMuSX9jhTlIHIV5LxiLF6CF+4gZ7SHSWDFmJ1SV+YIM9YPKmoJixLFIB6AezqqqqqimFSs0F'
    'AAAAgJAU+6zg4NicB03qYb6zO0ROjRgl7gnb256J3dptCxt7E0QQ8YSyTKgElxSCVoPKFDjBE1hSRIAAJ7BIncqo16CGAkOaFhKq'
    'KHQoImOVUAGGQtCR5EY4PSvZ0ywCUrHokmnaMZRcgI0zICAETwLSFbKadUIKb8ZB5Ew0SmZaaUMMlNPIkLZABleyDGRlARADwq4O'
    'BrcmKSIg+Uzml+40ODdQIIqNhSWMzoxHhBUACENkSm2sHHqJ9rxOYMDyJknep+OOFehD60kvn7qOIsexZABQQ0flEPOmiMooUQD+'
    'OzamxLJ44QZ7wKR3rE1KYuKhxpu1nk1uJk1g9bEWJ9dIVXSCkWRGAAAAAGKxGcTjcTBKXa2VCqnZKJY1sjXZKHisyRudJ9m05muY'
    'eYFjUQpGwpIQdljCyDYGIZuOWYRklTJHSgkHomc3w2B7NatlAsDqh2GHYMcAAw5AqEp46BHEFG0EYsAe2RDBAoQsQi3AaiwIWUAJ'
    '8Wka0g56GNYEySsLhLFBBU0Z50A5aRwNSgdVKZIyTVkhBN6q3KlrOfOK41tdoPPJ96sZLbIIwUbCsyznt7G4uhv81ZYVDzWKnlCW'
    'HNp6iqB3BQ4NO0u2ZCS45QjLBuEAPjumLCWx+MQT7EFxdkx1TNJD+A1vsAdMPwLqLWUURQAyt+lMg62qWM5IxRA0MswFAAAAgG1Y'
    'WNO4rhMlNtGkktnqDEMbo5fU3t5+vdIsfW6gReIANyEVDXuHGwFGcqcDLEbD0EAGKhcARvaisEgmCEpMaAkAyiDSdEEFmIyEPG2I'
    'B5m7yXf6EoUyi7JXe1Iee17L0iiT6QnM1Ao6krACwikWQ0duwWphcNmqVmJ5Oh7YRmI7hTRWGDCUMxbBwjgzBrkREo91RGNzbQOf'
    'SFHb17OYixKfURAWEgSCyKwAWAZjYT5oQutEaVYn/Z6q6ypjtZZQ5xbLNrJDoagBsIis/mY5LrkRV+axoAoA3ls2MgZfPGQ/iO2B'
    'yW6ZyhpqcYl+rErtgckbImsjZMgIiOE0NqHYUblS0RVUNHcBAAAAIGCRwTogolY9Ag4ibcLsOCJtwtE31wddR188Zkl9EwV0EWMC'
    'BWUJJC2AQSGMWQx2oAmpXZ8xGRHpIooQlgJsQGx4DbgDnkAFhQCBXbaNA5oGEiRUFRAJVsEUFgymw4UlTHREhGYpFGokoMbQPYEE'
    'HpgIIO3GMSug8HgjyW7hAcphk6AGxWCAEAyVBmWy+EPsILCLwpL1IIX7pJP2mXH9n/j1FXNSbM9a+W8M2A5EwGqwsaMoBgAAsNUj'
    'KdwRxJKoWhn93Pb44fEVMdQU3ksWskbqYsUb6omxl8x0ixWLFW/V2CPGi03DWixbVSzLcEsovikAAAAANqxqc7SJjUpNU6WJzDZZ'
    '2rR79WgGMVUtJastC6sZlnmGaL7nuiiiaS8EFbYXLFk2iEECbEIRVBjiisTJktuMCSCRMR7wCBNYKBQIZFoCMQBEGKXBtACztGQA'
    'obJqwoGMgl4n6QIrG5JOeUX0OipIl5OEJS1pvXuiAmMhELQuVt5pZBKR0iAAhJDgcsVrj8f1Xn5BMfsZQDEWILDH1W+5pfRS+46h'
    'SWfbTlEDCACg332KzAAgYQtLfhHo2QJsAOybqF8tHFjRiCN2gAMAHkwWsSWLpj0EX/vYIyO/ZBFLspi0l+THFnvE5GaTBK1hq2IT'
    'O6oY5UkmfwEAAAC8qMUInbNYsNniCYIpiF1GmpyIb2ZJXUzRdUnkrNKpikKjIJ4EEpawEbEIQwMFGCiFhIBcSzg4AiyVID0AQTyG'
    'DDJAmhS6roxkCiJCGzAG7FotkEDy55WkVKFi52S6KuUhcY5DxQOEXCx7mtUp306BEGvi5mqsSBVOYNbUjCkKGrClIlIXQQpjNKmK'
    'Q8PKRC9TNtU/vPc5AW0QnZPXkdYEK2MBFvdfyhEhZuFro1XF67L5JXbmHF/YdoBDyQqjtglkuk++1YHkGBBgGwDeG47OJXGInzhQ'
    'z4y9YW9MrLjEDxywh0oOgIg8FRFYi2Ur52alQIjR7AIAAAAAieQayw4Jjd6ApZFvYyWLrWGMGOuBxMSzyAjK3oqoDAjEK2EsCwIJ'
    'g6wAr8sYtYBikCDAIZ3t5OGKmMCQyJrAQYxbzsV0UyUCiIVpqmExAALnFHIABtwN2LUGUG6sKTRsou+ycDlAE3sNwVjDWwDYYiW1'
    '+rULuwXZbmMM2CRx8OglaDeKBkKTBtAok7LXGdciurJzMcq4DCNFnh0fzMDjphV+IICBvlwakUmS0O0Mx67gscGLhLDkcBoxWFt2'
    'gI3BYnfxs8MAaQMAE1FVtRglKmoovlsWpkR9yZ84UM+Pu2VpSoRY/MIBe1D8ELKsKERkZgQQ6tYP2MbMbFUVt0RC0MlfAAAAUGww'
    'tonbK7UoyZYVm/JqfoBukMxZVnsehoWlodgPdQ+pZUdXGEzACiMAasJ0YSAqTCEQRkqxFvSiBLvR5jarI0EcAAAZtSwcREwILLtY'
    'WcunvAwWwyoAMGSNHCvo0TpSNhnbjrOqYjmSphy5p4xAKERgyypaiVaQBRiGtCwATARIGSJDCNnQGoSXGqTCS0PCpfdYgMGSA7v2'
    'vPfFNoj1hcjQCdPEn3+w7erPboOdkPEwXqY3uprNXHou50Y/sgPwewsACCUs2ej5ljgAgF+goOsdiwAAAAC+SiZAjawl/oYn2AOT'
    'VjICJcTiN9xQzyXfAACwyTo4xdQYVcEgKQEAAACAAiQ2YlYXs9EQo8G0qmhIILRJVmAnbycb769LkEjWbIlhdmYT9ZIIETqEYQgk'
    'WUibY3tZGKgACxA2USKZwHURZXYFBDKbK8QIgTRqBChuQjE0ClYycwKSuUnYrmyDYEG2hQlXy5GMQhyQrlzr5glN3CswYTxbUjeC'
    'aVssBrq2yCQa00BjJyyNes2zSBYMbWowaO0egAAAoNp40GIjAKNnTu8k4QdQdHZ2hZhzieWXbUVpc4ydWfvTQo995MtGBtsWWhQK'
    'BZZlaXWA8njwDv5L1rpG1pI+RF+wh0p+yVqXSF/SB95gD5hcCJjcbMvmwXJyJCrfwAAAAAAIphoO4uDgbGuwCwaEvVXJPGLMlnnJ'
    '6V1zIEanrx0rGs1gr1mkbJkdllQIv75MGIJthJQm81BK5AawYEUGYYiIFF5YYSXX/SWZu9JeSXVACxDQTWbCEi4KRhLhTmtbhBi2'
    'ZQFoyQSR1FqSQz/dgoYW0m98g0QaFLSgoGn0nmEjcVYQrg1UDNUFyqGIoFtdOJ4GeTOhwcYLEBoAcK/5FOEM30JzfRUhWBE2KAC8'
    'UucGX9Az6AMGCVldQcNNgOIWfnIQS8FOF7YBZPlaFQAePDamJPnBigP2QGnw2OmUpBMrvmAPlNxMALST2aliRtWYrTEob2IAAAAA'
    'DNOsWU27iKM6ipgqkqpUpkGs0Y1lbLfEDIjuIkpbEwnDsJbTPatBEhRRLAW2xCheFDEAXhANZQoylDGEAmYwGAvWVIjVizCSpn3T'
    'zcTpFRXNVENucZ6Mmb4Sx5vCeGVkry9uAqczBaDGLASsOag6XihKmI5Sqsk9jgBsxrlGEkoWN8na2s3MgIGCWtQxAiZzTT+OLFbB'
    'SUZAWGBjqytbBgNwIf0vA16LNyAQloxjLMbiuPKiqxEjFAA2lsKMhbqjxKxDC7tjWxZSQGxsCbRFiR3bAgC+Wxa6JuniwhvsESa5'
    'Zax7bCweeFtjD4i8RYoaGZQigWRUFcuOqjbwDLy+CwAAAACSI3bIwSBSEo2Iqao257Rut2ZSW8RhrJgRYogYoaxJxgrQBBlYyKxg'
    'cCjLNnggxDSDhAjLlgCYCERbZGCBaChC2YgVA+AUERagLEu5zDsfIADIsmaJ7UgwGQlsgWyxWKtRFgWrd0gTAUiHEayBVMKBZWQZ'
    'iG0oEJjYgCwAyXjmzo4R2WAQGGzVmB2TkNU1sz/2qUk+tdQlMBMwoMJh/jDtY0/2sgGIEV934sjXmTrklRRgO8TGiouZac+OiGhO'
    'LLPYiwiKgHDjeVUFfltmrIZoPHDAHgxvy4zVyGg8cEuinocfUtSklCUEBFGbAWulqqpimzwStaRaAAAAgNCkaXulSbxYMRbxYpvY'
    'hrHWGAuxSPINC8MyqwpIhw2qwIpwSGgBdmDLDZKQtWBLSDjQyCowBozApuXl0JGKLgBEymhw2tABQBsjZa4zczAxQBkT0w4Q9BpH'
    'YdCUCWhPNEIKsREGY68ik4IeZQ6xJFlESfdQNkwbD22w4wZ/50NQ3gJQdkwuGEAwbY2WAp7Wa58lfC7HgZwMRUiHv3S/2/kEmRgr'
    'sgAhmKpqguNgAEmIi2WneWaXiypQBMKBbUsYKTaWbFkWiEC9saMmkLX5LZ5LFjrFiEn9xA31VHJLFixGioMXbqhnJS+SSpnIENZU'
    'xaliWAYVlZo9BgAAANSlbbeVhJCNxjwCsRyROWxW27YYHVgSGdleNawiLFsGwZbXOCQMIgWx1sBAhLFTkn0mc0+nd0ywrqjk6hIF'
    'KIDBmApW2gQuiQDkIZTobAqCQLjHmsQgUUJEUlVoHENDT8zQQxvZDQQxgh5CZTzYYVdjIDEtzApkdy6kXVwXN5Xd7RX9gxRqUREk'
    'ayVBOk1EPEV1q3bxeJJv6S0AeMFGDrCyv1ebQoj51Kw6kQFjZEAxIYSVZt+XvVqLuIwgEBIyCtTFtpDdaWMjgBAAgCfZgLGRVACx'
    'N9eKrF6lFqq0Pt47djJGiImH6pixByO7ZCNihJi4VMeMPTS5mbQBtNgoNqdciS15lLyBAQAAAETsxMKAWIkamwxUUFF1BecoweZr'
    'hqnWIw0x2sJCERV2iiQOaVs5DK3UUHjFJsGYhBUR2iOyJABhmQVACIMtF9jUGrVCQhCAIZUGFAnNiC6Usk10s2YhxYYy7WDIrQs1'
    'mkxZYENE1TNdEYqjohjAwiyUHZBgbNTMECzAI007uSulaSArgFgWoksE0kRAkB0jA2A5MOfuk7g0Hr7OycK3uyvFIioLYYO8DKNo'
    'Lu0kY+9H+PX8FcROYDZsIysESQoBsNGiyeYd/ls2rsaIJV74YbVHifyWpWnJdAFfsEeYXExatg6b2RqJTVaQNzEAAAAAYoqt3oCt'
    'QRotaV0QFVEj+7C2bZNvk2+hptX8EYwyZEAhD7Tt3LVKhlsbYt1iILFkC713MTPe2wBDkgYcRguA0CJQMIuFrJVQOwOQBAaYHHHR'
    'aIRMAl6TFE1qEWnAODC2e0WOCYhFeoWBKVZWadKqsdCACbBkLFMxoE2sTEkL2tJ4xPRcYpQAgNcF09Arngxp5DzkM0/gKt7sKh01'
    'IsYgMABCYEFkGZS1659N1UJf3hDVsO2B0zcSdOIjdfFedl3rQ8syu/iTJCTvnvpHIAB+K5bMxMhD+MCTZw9NcsVC+BgO4YE3zx6Y'
    'vEmiNkQ4iIDEmQCDrWIrFavBMAEAAADAk1vIl20229l9yEbR5Ixl1KqWNuhAgsVejNbAuRbRK4LQKlCfAThmNCBk2oVxFAgkAMhx'
    'KGMIxSkfT3/sGkkrCNViL0C31WHAoMWiuyRCPEhkeRbAwAhRuIKWvKacvPDARaDV9IKy1kbdvRYppVJqkTHymMTAwKKJhgoZrFdl'
    'cDcSqhIwA1qanqgw5IgsZSl5lQOu6tBgMPLPr+2Glkxe/Iqh5LEl28zd8mfoE8C2bjl9RfaiiKl1Zd6WhSyi6gRujcCyUbA5vgFe'
    'O2bUBHHxSbxZ69mkdiywCfKSPvEEe1D6EoTakBnIrSpVVSVOIEH5GgQAAAAw1trymhTXYiW6ioaFYdesY+RfutGGFbW77c42KINB'
    'JnyW2STHyDBmo7EBCgUKFBiAAIDVZrBLdARTGLBhcGixKlBgEB6VFNgYF9fllMspcC2NC4DECCCCorBLrZ5IeBxEM3bICpTkhRyP'
    'kkAGEIYASKAaZSAYVSMAG7oBmkVq1BJrQWFocO86Htz2MqGgYY1PILAtPWHbEGhqJr2yjfA/QzbInMAVYxyttWH5QOV8YWFO1baz'
    '8dPJGPiujaEEigvbBkDyTRjskSUbXmvGuiT5xIon1DOTWjM2JbkvVjyhngj/AAAAAHuUJ5tHpQoSQvoWAAAAAKgAAFIBaLTCTNO2'
    'oXAqfMd6820cdcWGSBlbN3+8OWHEFoaVsfZBWJq7OVclL0/FE4H1kaZVScvrdDFqL5Yw5rdtEIFlkGoktOWibYgYscECQwQEqQwi'
    'Qggvky5KoZWJPstguQqaJXZlLIiseGijQW2wwBYhkUS4WLlWHvGJW6GwcRIwJL12CCzZhTrLATlyQha0AYqkAceaKGhlsYbWizSG'
    'AhOBYaYFgbGMXkUK288yZdMhel0zn+fzDEmZhGIGA5OgOvf02TPS697YOFbYylFj/SAVy8yojIsMKtb2YpCeZdn6J1kBXlumoKZr'
    'kT/xB/V0pNbMYE2JJn7iH9Tz8CWgXmQREdbBqSo2McnAjZIpAAAAQAzWqK5gjbhBe0s712WZkdnSJlvrxsQ0sMAikwXW9nlYcS0D'
    'sDpYJMggpCQs0kHEgAHLGMJaJIXoBJOXjdwHckV6JGqJiFcAokk1noXAqwkwakRDBsaTGBkgQaaXBg8pxoMuGOKBKlAiQQrRaf1y'
    'YAChFRjVwNidil0CSCphI8ONaJLqbsKBRx+lCKFAVFWCOQWI5INFNa+rca912q64geZdoxSAbC0AMojSGiwGW7ZkS962WpKuBkoh'
    'dEMALEuEsbCNQlk3+9rFPXHOBgAeS0ayJNOJT9Eb2R4wxpYxjZE6K4Pqi9QeGD+ipKx3KBREBCkytZ8TIm1VVTknhpG08pEGAQAA'
    'ACT4mtj3LCnq3bvd7QUxwZWwk8mio/JyFnZYdVPaw0iCtSGDg4Ah6LYMrhYWAYYGE5GSZYxwohIx4UARoiFgADse8KgQlixBZgDg'
    '6XK5MoEdyY2gm6JIjMRZuj1eJCKBKtyVbYFmbLswGTQKlCaL5LqDzWLIsRR1e0O4Sgpm0lkSu3rSClfXLVLagihxQvvR6e8pXkKK'
    'PJfCxbiaW7fSatHqU30cvRgs43BnsH00lGPgKk2OE8UlQslGPc/GGo3RJ5+dew8ThrZBe3RjbJ4bxiKFuPgQHDP2gOhtmGmXTFx8'
    '4IA9YPImZVYjsm1CB9eyVY2cK6XSVl5uAQAAABCv2+zB7qyxRjQeRZZac1q+a69og/d5phX7sLZExMuky9FcjULKCqydBIjAKiwD'
    'xmhUITHJiHQv2KZBhlk0hjEWleCIBhnYEIalHEK7RwAVkUhOCkMAAGjbQWFAG3x1mnwijMAQFIYVhkRoBXpaVisI14c3odxlq2FN'
    'udxIg91tL9eMnpy1EgGNs2SlBw+AMJAiBjc9AglDyBizYjEvXaa/+m0zkX84ji0MEmL9Do1m0ushn/MOiQilnY8dGywEABg5RFZM'
    'AJBv+/DZr/EQ3cRwR5oBXktmJsaKiZfsjdQeKqktY5didJI/8AV7YPKGsm7dyBAF4Gqli7QYuXKqZrFKApkNAgAAAKBKcJwUPU7Z'
    'UKGeQ7o34Lz658SVzYc8k5rZwWYm6gkm0qK91FYdFd5NYoWVbVcADgTpENtYMoJA04AsFIwMHhfLEhEUAvasVJwYRmgABjU4aVbU'
    'U7MWyTMhcFglSIgSrhUCNKrJDCIPcUJC5HPk02jvdylWLgB4s70Ups9oSsPA0ARaWbpbHy+vpADO2ultkS4gRPQMTQFiaXuXkjGA'
    'RID20us/M+flxVWz9/fWn6dh5zYwkGmjIcy68SLRnbd0MZSDuJMlCwDACl8Di7cA0THGTyiweEKyAd5r1rJGtfEbfsAeFnvNWpQ4'
    'TfyFJ9Rz8WYTsIuZ2WLzTInhGQjFWwAAAABkrFazQcStao1uXYtbx8x2NWrZEsWn+/Yg3JtbdPY48gxJ+LziZNs0Aa1aEa6BARkK'
    'sLXSMjCICKTUTf4iVCwkChdA8qRyxDqAl3VZxILUoUzJiB33ZjJBIBDUANllmFfTjUtzlrhva2BW55itnTUZz0WiqQFUcrBtg1ki'
    'YrSEAwVOxlqLNgsptSFx9oiIXqF0gEwSCU5Vzc+bfpaCBBsM9mDjEPO3u6h8i7v6fIok3I+d9BL4lmaN/mX8YLEFQsbq2ogJVsA6'
    'EueVEJ4V2Nl8ZuYhumsAXlvGoiTFxIUn1LOS2TKmJdIXL7yhnotvMrMuRSkE2F6brVi6ULaqkpEkoroAAAAAwEsyR4zd8sUun6MQ'
    'kn3aOD8fM5OIKUPW/Bhtn00bLb4qqQCkKCyEA4fCAi0hULKFBWgoiCIHy3rpN37aWOtgqyFE3+RjpRuOs74KZ7Ii01MkbUUINV8s'
    'hMReC8BBOnGHFXTLKI0gtJEYGAxaBgAKl0AmQUARCQCyHA4CemAaygaIm6aipgfiAUfSKk5ACm7s7iqYpAkLAECsDCpqm83K8OrJ'
    'fkyziaDUZ8ChAK0gRsvmRUt+YcclgbGxrYIKKrr7HKgCPjxOMsVZvPAGe8hkeOx1jOrEC0+oZ5MlbJstpkblXInDCwENUwAAAIDU'
    'JaiRUBfXeQQ144iZip0WFpbWlqMtbQ2lFoiMMTKzCaAiUeOSJBxaL4wXAEKHY0MUKJgBD2IRKABY5AUKAskOaGGxEVFAiMGz2iAF'
    'Cz1j2ywAhmGyU6bWwYZmpBJFArAgZSCF6hKaBXLosJCFMKkqDUJjwnDndV0dG6gZwAZwKA1kAyDZhDiNhyiw4oxyZCte6ZKCXdQg'
    'BMSdvJye0wDigyES/oZ3HcnKY5R0lFS1ADKyDY5xjTvhpThfFiw7arpPjjuKxd4Qe3PHxg6AiwI+O2Y6Bp/U33WeYA9MYsdYmoi6'
    '9L/pbANqpd8AANjoMzPFMHmwKQUSqMGHAAAAAAAKCPRQNUMtHHZRc8KMLYCh3sCvUVSZTxu1ikYsYgZ7j3jbNn23hyAjizB7FA+m'
    'D11UAqERWjBY4GVA3pv208NbSxTjEgJyVFZKiESSGy82EVKn5UAzmSBLYgBTnW8HkoIoJNUhQQoKx/vBKStEsbsbbSEvq8ogqYgM'
    '5LnGG1gAxgWikcdrdiEthvRsQ+mssb0gBjD4eTxlCTAMYV6E9t47GLiyE92PlboJvlpblQhYdABusAMJGfD1FrFv5MgYIgBbMh62'
    'xZYiEk/IwQ48AN5KRqAGn9TfcIM9KGklA5AixST+whPsgck3AABihpMAqoqtQRdLJ/ACIZMbAwAAAFAAmGr6nNwwYB1151i8LUh0'
    'kpEQc9VUXKshoJrqEaaq6o/byEynxSjskS21AsoCQ4cEIRISpg0yhApTyJRsEAqyKGITYQBDh2BbFogoSAPg9gRgSAUJHkH32gLa'
    'iS1gWYwEBhUxpt1rO84EU4uZDayICBbcMguAkrFZEK8rgoLM9Cj6uS6OeyyzABohmibhIS6J2tVQSbR8KKISgpiMYnpCEcxlpRVW'
    'RJMChYyE40fP7PtjcGJkCRQSt8MbE9uyQj9LNAQAMAIACxwolgBPZ2dTAADABgsAAAAAAK02kyQQAAAAM5CB3Uf4/wLz7fj6/xLz'
    '/vX99/8A/f8D+PT7/xD/Dvv5+P8P/xf0/wT4/wX/B/8A/xb/Cv8F/wT/Bvv/BPn7/wP/AP8K/f8L/wf/Bn4rprJk8Cmgeppkezhy'
    'K5YiJolDvPQO2MPSF5kRNYIQbFU18qgqjYJ8GAAAAAArChOr9FSx8lXzrctCMmdrpFUjtU9Mc1ozyiqpWEgqqQotBLt4s/G0ob47'
    '4GVYkRxisVpKJwrjUiQbwDICKsQS4GCRQwDjLocEmElh0ErTtgGA2wAAYxiQPTJ2RIIalQwRWDSkhKygRBspcMa9CYFJiCDAJhjJ'
    'gnAJgggAwIMDbAGTFJbiAuEEJFRjBOMYyCQlZKqwY+EVAANg/a+/9Im9QVC3ypXOPpJjY9nggPaKph08fMfNL4ONVVI6U9f0voTg'
    'Tg/YspD/mb8V/jv2OibpIb/0nojtgUnwOOoYKw5eem9ke0TJfiJBccdUnpXZNgSdCwAAAABlSL2pZjGovIqBqmnFLtkrYmWMMVm1'
    '2GspiuYxYjDtzrDIH8QRmsAqhcqgkJ2SoS0IF0ehMAzCNlWle2FBGKSRAqkkG2yZNXQr2EFY7ahhpEI9UCtTGChsWGUKWBuK0AHJ'
    'KBoyg21IImKgAYfdIAOwdzDLxEdBimQEq3HKkKtUgEhDtEoSAoOQaS2SWQ6ISkK+kck7SYRl2TEhEAdAgEJo4qCCFSkLwKAbk1Nx'
    'rr+UuNXitKnTIlXdvh1jKS58YxlJuj8RykEktMGimnUdRRORwSYPUQB+W4a0hpoge4M9NLktY1yivrjwVIA9MHlD1IgMZALBNmqg'
    'NZqJrkCU8DUIAAAAENRSkqxYq9YbY+RKaWgwbN7JRI1M1wqmWqtpYQqdIWi8Y0IItn4Wvo2ucO9t84I9A1i0VgADgsACGwmVMQiM'
    'I0OCjANTxpIjYHdkAIMRY6IlQAawFmCE1iVojQOHgDA0GQessLlrIzzZtgHIlTiUlgo3y7ItRLxRKNC0zG9FhgyEAgOJJ4JiQOiM'
    'BmhLL9hMpPyGPGyzbF8lmEUVSMCnXblc3321GT03BNliKaFmj+ilevU29sZSLMmSILQD72xbezooggT+S9auBiblF55gjygJJhuX'
    'IvTQflGeUM9KbiYtsJhcqxRDhy2G4REls0EAAAAA1GrRItDgYFhsyZh2FVMMa6hrktgMCWij7BwrEvQr3Ew0iEMYCjlsooAmFs8m'
    'Tvj84U4AEGYA4QAQgseBCQmETBKh0CKRAxlIiSgAEJgCaEOy5bq0FORxVOn+DfzJbBByQkERZ3bGhMR4VGAqWQUBeKi0E8poTylW'
    'ZkII78N4yaRWN3H3RrokQf+mep/JuwMA4f0D0cvbgQthfrP18FM3oWm5yKHro/8DOAwDudMhtO0msACsRtZO5knuhnRiYAk+O0a0'
    'JcUEvduqZg+Y1o4BbTG+WHVuq5o9YPImqdSmKDIzIQTbyNyVR0pZnvImBgAAAEAF+tgsagwmmWqC2eRohGxq3RRLMxIrmbLJBjVd'
    'QEVvQoXFRsDOGwhjutg7g1glGUIIbExhAADWyGLslLAlBNXmwUYgCUGDRBO4LAjRgLE8hpiyIcBg0ggmkmzWxupaxdAuCTwruzXN'
    'crkdLgygHBMRyUJtgTR00EnnHoAabADFaXl/3VJj0xzAjAiTSUKA3k9G2MbbattCVys68y9TZKe7CbG9aaD2+K7DeG4sKPly+D0Z'
    '399jG4e4MRHaIBAyAJKJhHYZAN5bhnoK1YTV8LTGHhZ7y1iPEbFYFU9b7KGSi+nDVpxcuRJbwUh0YgAAAABFsai10S6m1bSZRRUR'
    'U6xmzo51FkVNy5GWVrLmGYKIaQkmQZBE5EDaoAJBIRESA3ZIIQwQmtCCkvT1egViITxOqjsA1RoL6IzsZImUITLIVQRQclN2AwbE'
    'xEUW2IBMaGNq4qpZggFAQSaMpIA+akMq7WpoTEStToERY6D9UCbwt/rh4VtBiQ3AChJjEga7IsWEJmIBjOTQ0kfYBW4BO2XVP9bE'
    'ABlDFNpSIPr8LQyaWwbqw+VIWCkQoAgbEYZGFnYXdwy2rQbckXDsThAziAGeO2Y6Rtsl/BIdCzWluWTBfCImfhdtqBF+ZFLUplSm'
    'BMh0WhmR9mJnqskkugLp8LV9gwAAAABqhCrjragRLSvqu9hWneT0QazkJN8Gs8iUK1fMZBjVeYDkINSKhNg47tWyMLYiIDZWtA6l'
    'IYUhbWx58cDYSLCWkJTSsGICUQdaLkEhENgoALCrGFJZJlXeaNwshlCDRYeghrCdpBWgFytps6uc3VOOkww6TTir6c60HZHRXgqN'
    'Cl6EAFYAMBZOyZo8mcQ4yCgyrPS/Rk8E2YOsiBPIMf7ABiEIhBxlxyi8tpmMPQQhMBC1QsXZCduIMODh0At33d5rN44Jgp8XgG62'
    'aiOKmuPZWqXsWsELK1B8Dwa+SxayJPnEhQP1dGSXLESJ1cWFA/Vs8iZTVAVlStDusRU3d2JHSmwIxKgaBAAAAMCKMZpAcqtYFQmB'
    'RkPH9uRaE140N3rIZW8OJKKIqVKoOIMEaqOUEIOH2MjtWGYSNVrMkFAoFJaCwlkYqHztv8lxQOMwhATZTrCErUA23q676sSKkkHI'
    'UkAIs5QTK8DDCpkVkpHAs1jEBpABHAIxlAYLXAQpiZTT84pgEAIEVfR8MY8F6QUFScgYGUKECEQaytU0BxrAe4b7G/HvRxEIpQqC'
    'V2izhGJJhMZyEv7XEERYIcgKsYMwlgPFIgwsX2xFI1YoGwDeSxa6RtYh/qY6yPXMdJcsRImMg1+ijbie6biYtGyZHWlMtpgQEzlH'
    'gwAAAAA+wSQKcWKaxlKHyDkPTWnDlPy8MVlNLA3JEyuV1bCXwdRANSphyWGaAEclsBiww8YSBpkEh0RSKoMoJ4mQoCglNGjJJuIF'
    'IZKoMlhiFQ0GmilHCNb2PkOxE0mNo43MEsIIOyOFLZlAIbIcgZ0AoEQQ2okliAolc0sSVtxIgACMGslADADAxEYKGUikyD1jEPfk'
    '3otP0fmpuicWAEQQGQRAxs4XwfIKGADYNxfrWzHgrsXBxmCMkYFw1wSWuXEXGyz5iScJ0CKwpdAAQCeQENhGAH5bpr4k88WFN2s9'
    'M7ktM18yiMVFeUI9mXzIjJq6ZCERUlCorSOEU+qDNqVKg2HoCiTI1+kCAAAAQKw0VVPZpG669BResIFsVA3Gqg0bqaUJ00QVkRYh'
    'YTmw4rbDCCCIBJgRuLYBwhMZIQCXT8nnYcQwBrwSo8CxXynZbJ5sh24AgADAAAA2C0YREEirjUPMfTvMkZCAaPVe6rMB1ZKpzio7'
    'VXa9IuXS2zjh4SH3ZGIo/N1keeSQhQFJOfYjaqIU5FIZCwgMn5GV16DKPXrMHnjdAbvB5gEXp8EGaYcDjAIQxHLYOHSL+6+toeII'
    'kFNDZfemypAD/lomUY9ojQfe1tjDYmyZQD2iNVY8rbEHxm8AAOgJa2WWrUrVVElMxgAAAAAgKgiIgKO9ybGpISnPJ9QqaSjjKfeP'
    '1EV1vRyXS2u0av7owjInguZBVxiuBGAqCE1gS4kAECHYjCGQEVaoAcAJEgSNUUDHS6jKtAnmdhdihsHWGJM2h3utRwYFclGWMIYA'
    'IRFqCjI6qGemG4uKkEfqdkVOophSAvLqNC4tmKRQQTw08yCxE5gVcMoJ1ZEAKFYKNBh5JuM9Lk4jd5PI8+2Q5XXXdXvakUFqXZJf'
    '7T7VY00TdGEcxxdjwMQWFsJIzg+wZAJJwnIUYsuYeNjV41YBGb5LZrJE65A+8Qf1rKSXLGQKNUkv/EE9KXnJFFEliaAfKVWllCpI'
    'SU0AAAAAwBix0jXY0KxFREysaGZjTGmPbeSN5/UxlPE2hsJ4qQxttA6jFCESEyJiEQgAQgGygMDYQNoWmLINMUjvbgSuwWVCGVoj'
    'uUTCBwBrsxhnI0jsEFlgMBN4oVZ6BAxdpUk7SqxSDBvShmRVaK+F50sSbeUSR6bTKlLmJ7yOpiGoshnTDhtkwbd8ynugrR6ZQAIx'
    'QAjGIcodJsy9HNmmqj+uHuhq2CZqsAWyQGF9w2Z2QT922NsLIcAG2IW2JFt6tsECYvexomY/sKVYtgC+W8ayR7RmrHiDPaK4a8ay'
    'R7SlLHibsQdK3ohCbWYogoBJtlGjqooZGuSe/AUAAABAxS6zTLOFJJNEK42SLbZ4wk7mrHh7chv7HjHmzCYJbgiB7QARKJAco40J'
    'GEJA0KLWIAB5YmOFFEYGgGQcSRAAIMOSdgo2FUUoQHicToFAgBqWwEDAJEAoDZlTASYsOV1qYNxguSZ1QdRhMY0GqQXuiZR2rl0D'
    'SWBJ7lSbYYwUNek2ITLJkPSscnmusyQuGEMOTBcwzRiBhB3SZUFcWIbttlc9/zpbsOLVYHjr8ThIROIQkhK2UCALWauxAdvIukF0'
    'PvoGtBficYcIsdoSIAweTGa6hT6xCr7WIntAGEwWokT0i4fkaaae6biQrLU4VWNUDVW+XgAAAABUbRabWkVNsyE5ZmgulxPx7I2D'
    'yFkZ6YOQE8MOa82z7E6SVqhAKAiBCIciAkEgg4VtERoKO3IAPrGXjNHR7QkKLSR5gIUQteOxAhk0yBWCMNB4bXrAQGIsE5FJh4Vr'
    'tUwTBafSJAEjiFA0anEku8MsGHvFdo3B6g6h17CEaEcNCJBqLQQAHY9AU4MkLEYAjdUDYWuIALXAzhYYQAhAwVbNIDpUxWNmJcJm'
    '9PDIBn/IPzVqg1mt56I+gQRgIfsWZNGCeHphAltaCqCqWTAsyVAJNAEAXisGtMa2S4Ib7KHSWjGiJaZdwNOMPWT6liKiNiNlStBL'
    'zrTByma2xmCHGqi8AAAAAFCjIVljQmuIlZzkJas05YbQZNpDSpZacs1pRy0KQUXDIXSkCTwlPCTGKMAC9SRPDBUDikMRA2s7oO+h'
    'IE2hSFSUQDfVcmsxEErQSTCDsZcAglz6iJq1DAgDhlwcOhSADZ0ilABVL8H0dnWXN7FGrNNFCQEsgESi6MBAsBAyhVkmJ3ERgTcC'
    'GTyNwUirFhLQI9s7gbUK2SEYOp93y+jjrLlR2DFT3TbJKi93DITAFWLp9NHAMpKRoKtQhtjCEjaWpNCEviWMgZCgCqoZY9hkIIoA'
    'viuWJmXQS1wxwR4w7RULV5L7Ia6kqUw9E73RF2ANW3GKqcFmjkEDX4MAAAAAWsdQZycarVSJCRYzBMSQ1HBbb+nPxK2EalbDxkJF'
    'KVwE25GIEPYOSwgIkORIJAUGukKVSOHXM5fWeEN2F+2RWWMAlCysKryGCiSPQBOCLiWZoLh8OnVuPOHqWiJFwDgW2KZoWV7r614Z'
    'F1BsmwFXZyQLsFGqjijSd1pSKwMDgJmslZmYamxw1AOslgBghdJzN4A2JLEMuIPYWPmM0eWkywlDW9h+7PfFr1IX5QI/a2WhAUcF'
    '2elEu6GC9qxOEISxZccVGAAH6NkWFmBebHauRtaSXuQ32x6UDJu16ZGxtAu3GXtgcjEJW6eK5VSTYSIlvB4DAAAAeHWVeIhbsNhs'
    'tpqpIoPlSAsbw8bWFEZoWYy5t7uSZDVwFJpQDgmCDjEch6U4gAgCwKP0phymUIY2Nkm6ASIbUKmNZVhCgawlgFxGuHBrFRzTXAQw'
    'EeA4s2iEnZWyh6HsenBFuYfDQoIY7NSINGEaYUEETXYwqxEgd+TCktxuZeeb+Wv0sn1SBMpfPEVjEGBzkUlwjW3HFgYDT6lJhYEP'
    '/l5RrEvjgh/IPYa6cFdoHDMSdRGf7lBG3tnsZBnTPJ8Tw1RTLbKgIwQO/ms2rgZd6ie+YI8o2TVLWSPFkj/wBntEyZtgqpoZIgEb'
    'jFE5VaXEBkKIk78AAAAA2ID8aUzCq1oxkmJRDsUMFodkrKYxbQw6nZhh/BFFO4fgABEQqOQJqS4DtF6BCAwQIDBppBaNJUEx4Yg4'
    'pi06SGzMpLFsQaCJ9MaELAhoTSMkhHCuI/8IkY0gMu00eNZElhwhJaGwWUJJRqGEJweMJBmDJlYJoBSrkjEmd/PUfQRbsGjFCCei'
    'tRLGA0ehJd4dQRmFgI2eyXBK42ldZRYjcGvdVCV/quiWR6FFJ2ADJrH3FoI9dil1BEhPrRTKUYxEEJX0jPc+BgAAgwCeS6ashDik'
    'S3Kz2kMiuWXGSqQuLtxgjzDeTAJisTVHrppMKg3y9V0AAAAAgEFs0dFu4tiQNFtJiEehPpvUpE7brWauWjKMfAs7zZGEMQLC2zC+'
    '0ZJrNo0Ju4Bxv8GUIMttSRS6tIBMp/HSLNeEaFUyqlEjwFijMSsmIkGRQQlhCQFBqyFFKjPdBaA6CmGFBVe7WKUuJ9iRsSaeDBXN'
    'tWmto65tuMKOwvVYMktTY4ak/woZ/yqNi8maQY3IMR1XOSqKdxHBxupuML2stCcFLEaSO7z8T/di/4tZhdjAEAnkzeaqttsACG1n'
    'p75qAGQjbMTOvbyFkkxUslTz96umqVgeGyoquhTNv/4g+exo5gwFnksW1KT0UH8TxtOIeiLMJTMWo36In3gbYQ+YviGiNkqRZQCC'
    'rThVVSmVKhkNAgAAABwjXU/oDo5pvcRQ9dk71oZ91GAmmhYVVeUAK1K5XIaZk35VeRqzHBASsWnLrCgASQsKU6qKakjF5q71FNMU'
    'DloqEpSAEGDSIcIAdjcBKzB4UgZNjiI8w5AUtRRU9SR0E3anWUBF5KxqNK4lk4alovLJZR472WQ7XDwzQ3O6NZkdFzlDz1mVAGmg'
    'DXHT0BDiZNfDFKFwhSS0YZK2IQTLDrwaGtr7bYF0X1F3bWnSJnIV47x6YtLuqc3xLdEuyXzeEzsIscEKH45p2YosSZJjPR6X4K+t'
    '28L9D1/DZwCeW2a6xOjECzfUE5PbMpUlRhcvvKGeGT9CRM5ARBkBgehR1AqsoyqxqRKjgdhHAAAAAARvleopka12NKo04SvdOrk0'
    'z7EyWI5Vh7y2JA9RQEHMwoQhKDZuSXuAxKGFAAXFuBpQSjjAYFCAbCxRqDAAIbJFR8IGnBAoAIrKmrZDVqmGg48+CY30bKWoW62k'
    'rGqVCJHIBiULYtrVvds72NZd0RTAYMygAQMgSiFY6qykq2Lg7UvPEuR4CtL3lpHSReRyeH7NpD+S+4wGqpZV+RW9hn1cR1T4KglL'
    'T3RDtb9920YdCcs2+3vs7fer7skTUfuNrlYBlpF1xYHtAF4rpi4mj4sHDthDJrdi4XwGDi7cYA+VPIuMVBtCXZkAALYxBluDYZig'
    'hPQCAAAAiFJNMYK5vfQAQAlAiVEN+1d6O9Z1mCNV7SgjggzTlqEmimao3wgZwWpwBEcksCRZogEo5EGhpbiFSGsAgY1ZQWIFGQA2'
    'WCaz2120g9rWVCECT/VuxIscWQNjVgamqxkPBrEsMCuYnG5Z0WiA2Q2w+hIo1bCC6CaxxSiByQ4iUILYoVds9N7wva5YslyrShGG'
    'AnnJEORi8E8SjmXZSbkhNbsbI3phJ7aEQEhyapgH0dSws4rerUYCI1s2UhRVc1ijaiGaSM449qAZAD481r5ExsFLsM3Us0nx2MQS'
    'GRMvwTZTz4oXm7AVS1eaI7EMsZXMFgAAAABRq9UmhprYLZFRtyKGIrIn22ONrPZGpAyaOZOtDiwsjZIcFUihgG2zcUeoG6ohNI4U'
    'YEQBOBR4pJScLIwyoGSl6K1ykDiBwugKrMIZzLREAnPmiWqwC1ELQ6rbwKEOCgokYXA3w0r6WUhQUFEVARNDtKjsAA8OkqliWoIx'
    '+lUaK81Q6oAYDSgxLLdsRZLeTUqQpI//rlEIXwaT6npZtEQgdbAENjYAvKXN2TEL3b35iqNMXlvgwIQOu9aNUGf3sBHuhAp7YdOV'
    '7dARbAUA3lsWrsbGUle8rWIPlfSahakxsdRL8LZgD5TcbFsLzCZrVa5UxVbHIDUXAAAAAIhpWhsqe6ma6qlbSRohhhHqtYamkmh6'
    'IS8/X63zc+lgmCII2QTBGAKLqQmNaIdYgoAgEqlEYGxSOASSLpbAC4CksYGerFppAmEtKSmCEgwC20BApsQyQ2WxWkgjg6CKssfl'
    'rjD0QPfdU2w5n5yAiTsjo7umKDWtWkgkRQ5n1A2qogrWLBDgalNkCdGcvpC08ZArEEF30lnC0CwtIbANMnQAZCyMgUnFsIB1o3pQ'
    '6n9lRnAH7Uh3Zhn/vxeAAWOBO9uGkMXDutrvRJrAIWrtD2xjVTXfp1n2rjaef//wsYgCvlsW0kW2S/ggPHFcK7ktMxYj6pA+RU8T'
    '9Why200DUpszk1A5V07FlEb9nC0AAACAOJuDJASHBEiyWhGxmsU7NBpNCY1ZAnHBSDKccDZE1ROIMGua2DtZoRHCEjjAwRRCi9Uy'
    'TmHFFTGWZACDVio+TQ4MbKyAA7IUrmRrt3qzEAaxQU81oi2CQYECUhiw1bgTDBE1dO9VK5Byqgq1t94EYqGI5YAcEM3gHKRWQ7R9'
    'LawmM1RpFLtpyYUT4lRp0Jdkxd0AnibAQFIMUcaWHQLYzM1XmKWv2Z8p2LNgEAZwyKJayksDPNmAgQ0BAdg/qAoolg3fCgSSwTYf'
    'CgM2/rafLgoxAnCgZ0sKTKO4pa5D2QEh7n5kFADeWxaiRvjEL9kTqT0w+S1LWeO+xF+iL7I9KF4s0lopZbZSJUXlUQ0CAAAAUMNU'
    'q6ODWJMsDlrp3jDcUo3EDtPSlhVDEQNLybc2EAtDgCkPgeQwwBEI5UAYhKQkEMhKAlOYEMBpAAFk/phhhRNWFKpdjsMwkNIikwt4'
    'IM4AAEIHVUQtQK2BkwwExVlk8IloPGLRhlIjABuiAAMoR9k4Uo6gYA1UYfS+T3MCYtBQRcKCDNld2Zh3UqKh8Hg1Lv8uBG4mRShu'
    'ZH78lhfWEmwGQcbss+IQIQQyWy+mXrXumkVM0GRhuIBpFhACGytiO7SQ3O6VLfcSvivGvidvEwS3BXug5HdM05isJgietthDk4tN'
    '07aNzF15smzxCJ9kNggAAABADTGmkz22ppnkUUNyRqi9Fdy0NpLUUjWDpDONStwUo80QCBzgCCsSRRDtWDYLI4UOIw7cACYSYRkQ'
    'hQoAFlNrCCKjFiOS6bGG38gOUQFggR1gjHCrViVN0SDFzWikuG0ENBOm7rmme+RcgS2KKWBDjAFAXVMJ1ZW2i7khtmDBWQVTuG5u'
    'V6zOr1EAhYs2GVM1JNGAkbMLCxmBCSG7qQc6m/AebIG4+B3EJmqYRAJZiA6AJKyu4FO5V0XtmggqsNzYdscKhB252RMYcDSQgID9'
    'WGbft0jsZP5Llq6GmFjxBnvI5JcsTI2sxYob7IHxYtOkrXKlqmJjVMNsAQAAAIKrakZOlnpqc4xJKVgYYpXBbjtCDTvXtDFozu08'
    'ALF0Q/MpiCC6EyBvssOUlgDAWKEx0LCMaDsEwWoGCQxmdSEkDEEIBMOCHGAgTAkMEiT20MLIsCB5N5ANqARYiioLx1UxEdRI8oRA'
    'GsvgJKAIhIgFodvdaiF1WGgwBEFgQnsMAKguhI8jBWgJXMKSbDnB0MomBEiHwbJOl5hx13zdxgjadr7u/8/b22j9La8bU6pioItO'
    'qG13CLAU2kSDLoS+Y9nytnPo53iAw5aIw743URAA/jsWsUbUxIUn2AOTXjKLJaIOXniCPTC52IQ15aoag6lIniQvAAAAALyhOTvl'
    'lGGxqsVhwLBYsbYiWSCrZSbM0db5mo621s6ULbVigTAkvcRlWysKHMpLoMWALAAsXZG8zSAAUxLY0KFK4D6E7EpGoW0vMghiaSg3'
    'dJkMMMLJJA4aBkxXxUoAbEpeMGYWgxvbFTfTOWcRhqiU02zQt7DO0tpx5/BIO4LG9EG4JEkPCIQoTSxWi6RShue0hl+eAAZEMVh4'
    'MZMCIBAQykIoBgwAxXrS82ZdTmpiMIIxHTXkSetHyJvdk3/0M3IKYQAQsHYdRCyCm9YI2zBklOgexbTIsCqmKgBeXNZxTFYLOFDP'
    'QIbL0vdkbQFPsAdMLjYNc7BVM1VOhpjAF18AAAAAkK2qOA/WEkuzJllraiWSPAs7UxmZWvUO3Vo6ex3ZVGq8l6AH0WAaOlYQiQAC'
    'Y2wkD4GNh2EWAomU0lULC4RSSygB4DReMSC7FDBLKaLEIAABgGNALmcDrM5uG8LprsSVa1mkH2ADOfFtMVHE4mVyUST6FAeuz6Mm'
    'QpkNMNGCwJhmCW1DCNOOIaECJOgKUS6YZU/BCAYiOm4EuST7+Aa/49StE5Q0bLe8xqAF2YBNCmK8Rp8ZZniGBOokBFvADkvChMYg'
    'AxY3whh9XhA5NkAFwcgsu2p1RSzlYNFERpIGvltmrkT4JHxI5alxqCeT3DJzJcYnPnCgnkY+ZGZtKVIgBElRTsscYo6qNIthyqCB'
    '6gAAAAD4atZZA3ZIXkJI1r60ZDrR1Iw3aSkau1/Pj9yDTdzq2fqSXVGFjgIRQCGaZWRAIAjcDj0kAVRiGql7ZWHIuF24y2JBYw2J'
    'MnQDcWpAGACXoQUOyWCJkHelX7iBBHbOwizCvkUk0IddCyanWYnTWWuuMG5Qsw6iLV/JZ2YpWx/tJKq8mbAjI1ZtZAonLCEcQ5gF'
    'lhUJAMASIyquXPfkY4c0EwbtXKrzCcFV7Nmt6U07jJ/sMzpt2AlA4C7aZBOAjRwGO3yxBHxD744AHltmMsaIZf0NT6gnxdYyhjHo'
    'Un+JjiHq0eQbAAAkW65KVYlhJYFMWg8AAAAAKgB9U6gZydWM+ReX+HQaRCMaP5srvm0R9ZOaja9pVQxzVJ69iWViaR85tg0vRLjo'
    'gw6hHQA4RQsjDWCG7CogUQMAOGN5SLOUXAw4DnEZ5hmmZ0HTrILCpJxhD5YBYpAyukeLJgJjT6jIBVO5xBIQj1VSbYgaF5nMkpKC'
    '0WAsKEdMDlEENDUx+BoSqtaCLXuGCAukT7VPVhKU3NjKirFDQGB131Rfzv59jC5DjBlCyhklN2kkHMsPQJJNIoQAjNRFdCXtAitA'
    'wrPE/M8Y8k1lo7croqLI2M8839z9hD8KLRHV5cq7xIAVEJ5LFiwm1SFcsrcZe8AklyyYj9WLFzbU4+jNBgGmz6iqqlGVNBAyVwAA'
    'AAA1UUmyz0UNycmV0SBSVZhYo6PSK3WVUN7bdbQmpk0g1GEQWHIIQWBUaEG1grEB1CoTMIVaMdBeMfYMI3dswClBLCuKHEnxRGEo'
    'BiOwQEsZckUy2CPhym4m4wFXjzxVpVHYLIMmJDssoMwoVwUz2qlHBsJNXnplsq0WNbz0bCErB9IxFNUMM2+jNQHRtBsjAAOmITNi'
    'oJFEeaHDP5Pk4nMxLUtiZeDcCh36uf4svl4z6Y+knm3OqhpSeW6CokfW39iyEXbXsrHUGxx2AQARS/uNSiqqNzOyV8tYWA5uIQMe'
    'LNa6RNQkvHCDPTD5FWuWojppDzzBHiguYfqMyixTc7ClPHmTGwAAACCYFMNtaihOL3zkS19VZRhh25axtLfMaoeRxYy4b7tb0JH6'
    'XLGjgR3aHcqNhmWNRIgJRRImYFAAVoMUA1IpApzGFshqzJg4coVwkzxabNZgcTBg2sVMAPhHySKN+mW3pYZw4oeqqgW46ZDRZPYL'
    'ti2cIFnaoJqZZ6Ca8jZdUQzFBqrseQKEzdRKRWVCSUJQJWAa4nYl2akFh7YhDYh4kIUxMlY2VELKDH4PtYv400aOby4tAX2onVVY'
    'hCmiJD7T+0/xjW7sXWgZDCAr7JgQ+eY56ogAyCdYAQAAAN5bNtpF28Gnzm1ErWS3LI2PjEP+DTfUSm82ZIDJdEbAqFG1VrES0pl8'
    'GAAAAEDVlmXpYKv75mrR0RBxqxIJJWisaVjikcXRrJuUxk0ELUok0Uf3QaT2qkgLmZFldRcrAxqvY4EoEI1HBgU1QSFlLIXSJksJ'
    '9j4TplFIDnGvCAGgJBIeKABaDGOtZK4zEixFC/doLVHukUWsSU1X53KU0sNoSmsDr0DGXWqZBSQ8ZK92FgXYxSLWEhYjVoBiiIaE'
    'QYA8reI5wqNpYqHQGCHalskJW+l5bk4h96o7W44YTdzLxiiOMSjEIU/EaBc4dCgkY8dtYsl2CAGE4jcAAB2wsEK7AzQ+S8Y6Jfkk'
    'fuAN9azklsycj41D/sQb6knpmxCnTgspazDQZovmYGtUpUCUygIAAAAIrhnFV3lvevChmi+11KeTfnI67ahWI4u5N/JHpp6Rs9QS'
    '+yLiNR33jXMaDKstFBhWh3j/xismANEBW7KULexCQoQCCYF2IAkqhMaxGZNdfcKjn+bRRUMAEeoZVUPHpruXpE+Zda5c08Y0niUI'
    'HEYCncuiDpEdtaegNSJLS7KgomwZ8EwiFfV4MsV4gUCwcwaZPiWGgfJqkysqHhDdvKpPUiaocOgMUfO3cmxTkXe3w2sJ6byE1jgX'
    '/P/tn6XUDQMLYaRWRrIFth0bCT/bDoXV7bEBCwB+O4YmJbVL+hR9EdsDordkKFNsO6RP2RdRPQH5EEGdKCIiRAiksnTGKENsPDQz'
    'NRMTQwghVN8CAAAAIGBoWW23BmvpVsn8K1z36IqL5Iu1tmCBYQKB7UjUyHIAlNOtYmG4XkXqLWZrZUtItoMRjQVusEIFRE1oFnKY'
    'yLYgSKNmLlSJt2RkoHX1lEPahEorDNJYVkhks3tYKldDKMnuBWuPTWDiZTS4ZIVwAaNFQ3QsgIyPBAlEuRLigRiFQDI9ir3E4/kd'
    '16oxBVP8waykJ+ycPPARB8C+TJCGZEsGEas1wa3IDghv+taWu5amymhB7M2ReSh5EQAAACAKAH5bFqBEaFNeOm/UelbSWkZcicaS'
    'XnhDPZt8BQCYo0ZxajAVJKSzCQAAAAD0ANh2yTWGyUOKCxEp7EvxyPfMZliqWB2LRb4hFuLIHkW6BDHTaBOhwwBBNxQh7hFocMTA'
    'CEkgYIKVSVaBGDwGEEiEFFFCqpMqtw1EkTTBIislwB7chRrctmnrVdzCJlUxzNxMM2JVCgPiVkmp0hokplpaCkBmlUEzAjxRppil'
    '6Y62HEYxk0PLJey4M9aV+RFeUwBxBgADEJHglZZljBwqksduz/t+5CU31r28M/vANSQx4VwMWs26EWDtBNiBDa1nlWqo5KMriKXK'
    'vhGGcHSv1duW5RcCeAC+W5a6xrB44A32gEkuWegUqxMXnmAPiL6RihqhjJAQemxVqRLLsIyEh5K9BQAAAECMkbjE62AHjNi9KUG7'
    'JKrW5k0samGtRjaKdRBYNpsgCLthgFRunQICWxJIoelB4NDIyJBWyhIBMCAgWSVZBQYiWOSKvUofynMPpCKlMYmBCiEGsClThACI'
    'TgBEZtHPGaW8eEf4likC7FbCWCZFhK/aiHlKBFIjkHjZtwiBMM7AjPTHyUBgNa4M8PLxKgnr8fAZCtVTdhgEh/skieYHdpYWBGBW'
    'BCIMU+UBRU6XQ1URQdhB1EKzZtplPyb2im5FVACBZEWebPWqAgAebNa6xvhSFzwFUc8mv2UhS1JMMjw1Buqp5GbCAou9ch4clinW'
    'KEiNFgAAAABX1OqdiCzFdLAJYmKCY820uJHNZrMqljY6aoQPIqAqIqgYVi1BEsmimlCSHJODSBEXgKVyQDVotQFQIotABJIw0IUx'
    'GHlGawhIknZisQRrhYiIkWwZWovQHjDQQiZfF2bTBCGiC+RIwNaXL5esWPJkg6xISablUb58I1Zmp4BkGgA3E9ItzBBrmEmrlOLX'
    'Zy1YEDLICF5Vggu4NbACEpIEvSNMK3pkfqUSLSHn5cc0p5VSjCCUbHdNaAGBsBQVtgiE7UsSMkZGluXghWRwAD4rpixl8EN4YEI9'
    'lt6KJY3J/OCSbcT1XPIYs7QISYhTIYWt2NnMzSZbGiSTDwAAAECaKvJC1l2DVOHgliiYHrKpjDuW5CpRE0ZYsRzDQFoRWgsim6fZ'
    'QpsQUxpVABhQJRCZQgtGVpNlCYS8msGgrN6EF6FGOezCyWAUemDXrDIAAIoCDXC928M9lWuRMUDH6QF5EcwQ2N0gEVqr7baLsKDy'
    'uNm6K0/fKlIAQArPsiNaOOyfOxO4okISJOSSaRwKCLCh7QY6mYmQTABAS5Bg653T1WewOMXXKSlHg5+NiY670pTu7bd6Spv5gxyq'
    'I7DkfZACSwjvE5g79vfpqB0AADiWAZ5LZrLH+CR/yAZSe1h6O8aihTjED9kEe+jjHpMA/WQWy83kWcWGwDOmGgQAAADISRExY9Uu'
    'aklOLkZIg5rBiGvj1KazK6Zpdybm1nTsJq2ZJnBmpMW9ZHAQAcYKAgC7QjBAYMtmIy0SMBgTEjKDspG/JErAOkJArXP0iTTxwqbW'
    'CAiItJK35dDEJrCl5ZHaKjkq3ECauk+dE/c84RqaE1TYVwvQAJl7D0FK1aSpAWawFlGD1U+XQEmU0HQEymaBJTFICiwJG1ez6hp+'
    'bZDlFSGJP8RmRSlffNZpAekpxuQKFgKQwZEknVJ2HMM4NDJGlo1thGQUSSHIajDYgYMbA/5LpqZHxiStuMEeMOklQ9FDHZAcA+yB'
    'khtpAzKCPbPFDHYUo6ho3wIAAABgiaTYmpIiaUq2S+W9acWS0FgfVat2NlikUsnvA3luGInUQH5EDs2k2K+BTiRmrUjgKBKF6DQJ'
    'Qg7AiBpKkCk/BFYoAQiXB6PMkLEydqXKpaCQK8yeMhIgs6huZPKsjRd03FHARoPJ2FFkSxqh+KC5S9N7JxMIjDEtTBeyzxqtpDrB'
    'nR2GkDlFy0PaxJQgpo1rBBKQ2STREn2M4pMXiweResx9zszNybYzdn9YltliQRBgAFb6Uzj8yyeuMwsLYMvYMuBAQjtjYasII0ep'
    'qi1RRNXC3f4DOyC4TZ09AgCeW2amxPriA2+wh0xuy1SWWF/iJ55Qz4wvMmS9QoiUW0zNymOwbDBI5gIAAAAAY6xtsVvjWAKtGaiS'
    'MSxt25FhJX9ArFhq1jx3FRMcIkhBECge2AFBjegG2UBoJqb1ZIJgMGAcqwsBsyAoAHtCoHCoKB5QJ21W2T0AZnDQ0D0xRsI9mgYS'
    '52OVPMoSGJPdtYGr7GRbNPmUFGOEiqBhyo6MI9qAlZ5lDMQ0wtNeQWCtlyKRAAUowFixiCD3/uleKRAY2wondSorZc36TbbzRZdb'
    'hYIS/nhC9iYuuKHUmxnoVblXHDWxhS1kC2OHPHVt2ejqfRUFEc2AvF3boh4AHmsGrCfTJb2IN9semMSaMa1JYikvvSeqPVDyDQAA'
    '20tn9GHkqlTFciRBMhsEAAAAAFmREjl08RrJ2jAdb3BIUnW9lZr2BtWFHEWG0IS4/S41oUuuZq0mQnUohQ2NRQri6QTicmCrARAo'
    'gRBJQhAhG4wAbe6GDNoDmoGWQISrjR0GjJmEAUgiqmoRiKRaitSgBEzZTATlCREKuBpR3k0RKFekKtZROqZQ4YSoiMJwooknJKkx'
    'CGxJRZyoYZO5RiQawGpYwaY8l9PuFRO6y4Ft9Ug2an9aHlbZz4hQtfRtYPxlZp//q9O2PuFGxofx0R7vr3bTDm0AbMOzb0QQdnRr'
    'h8AhwL6MgTDwjQUeWyZYCzXxQXpCPSupLQMzhlr6T9ltwR4o+QEAADHMuH6KsBZnpDkYJonyjOFrEAAAAABkBYkmTTp9xHy3296D'
    'mFhX81qnFwWc6u7ijTTu9XWkdBbdl2GvSSJRUWAvyFEohTZBaIxaMgMCQCCsMoHbzROATBsLxFqCAo2FFaCBnbSUKTtBAgCxMJ4E'
    'Cus9UpIIDUVcJqR1kybj8vRrNbTJoGYptOatN/0o6iDjHJmcaqZC3OIooJWV8iTYGI0IaKt8WucSE1E4NGhaxj8UM2QmjU8HOfVH'
    '/LlxG0fYlkGCZAnJYdjcy+WPsSADlk1kHFg6Y1qjYAL6TVaI9o2xjIUtm32DFdoIPkzWa8sYEw/ZG7meifSS6dyboU088AZ7oOQo'
    'mwAAcDYRUHkwNQfDBqIUvwYBAAAAcKO4oxSjMaGu47jdDqACmuQWnzpWiEW8GzK00NK5q1dqkVH/LgNAoSSZoDuCAiSlFMiEY4S0'
    'AgZ7lZlVgDoRIIWGuFIqG0hXMeosKMIQCRULxpo2kSsKnHwevalW1WlqhR7qEq6JlmyT4VKQqXro1AOUnVbT4xHVRlsJ5FkiWc1a'
    'ccysRSYrCAE1Nmneo2LTIITmaXNCXeN3hKyVYNtgVAfgVBd+a4swezFDtDqfEtr6fJwfExvtJFUf/cRDWQYbxyVCJ9E6jiGQoWDe'
    'iZBIAAj57QYLT2dnUwAEQFoLAAAAAACtNpMkEQAAABMFtR0f/wH8/Pv/FPT/Afz99fn/BPz/Bf8B+Pjx+f8AMzY+Qn5bhqJF+sQv'
    '2Y+R2B4yqS0D3CJjCR+qt0lsD03eSLVVyCwCyLQNTrGjqioQpSgMAAAAoMY6YTjCS8GM9wGRmchsMBxutSSr2sq0sM5AhRGCqEqg'
    'wFHchAGAsCwZx0MERgIGB6pKMnQhyBvWmwJF6UNwOoESwRIAMEsmhCFgSWgYUvlTMSVgAYNjxHTotC30awmqr+4KJFeFNcYOHDgo'
    '9UWlo8LEE3mxXAWk1hLLiEyURewlQTjsIiHGiCYNFr00MgkUMCMiKDc4E0QjRAgC7HOMuXd2zECXDuyJ70ID1dtmrO9QiyGV/iib'
    'iR4GHGhnS/0WJ7s+40hg6P2Q/GVHiAP+SxauRfjiwhvq2WS4rFOL9MUDP2APSy427TpOqiYSqEpsriq6DNyis0EAAAAAxFRj1JoY'
    '4pyc5BAnGEmpUaFJxRAkESwT35v96sHCVM0Y7ql1wUvspzBdSEKBVVYoDOBhWI0cIuNSkAUYEBCCVSobQFZhUxAiMpERFIdMiUMG'
    'YgwNHjlDaEy9azmNkMOOnXhyIYqhrVUKuQcICGkam3WUtMQshQAlgDXJAwhMRxQGWwg1S5N0LDkFjPQnAS1JkOS6F6ObhocpyWbA'
    '/pd3iz5wWQ4BAchIqwR/PU7d29LzBwDbtmILA4EAjESchl4Wkj/yjQXg/RDFsW9VxADeW5auxniTX/gTgHo2+S0bX2NFkx86X1R7'
    'oOSFVCsiVTPZR41cNZgKGrgnBgAAAADbpFkFLUTapNmUaTYjR26tyOhMntLZ2BhmXs4CkdLQcMiaiTYSC9W0AARxI6QECYjtUgBS'
    'x04NCIGE7QWxrsFozZUFEqIL2DaAJTA2kdIwI0hiy3I0QTIFSNICSYVDSlIQxvEgMLAuYRtPNiEYgBbD1BQLQCHc9EB6nlsYemiF'
    'oKKkWJfkhceWXGAdc1EgxJikDcQjhBFIWDMOhJEqX60NNUCGdPgfpZIVLsh9UBlk1OJJAGRJEtaC5J1eCHWxpJjPhCbE7opYnb0b'
    'aBw+Wway1SwmVrzBHiiZLSPauokpufAEe6DkGwAAen22Yorl1GAzz0DFTAwAAAAAKgB9b+CzNC08t+CcNiIBhlpp1SyimOmdUmCY'
    'yihrq9Z7RM2RpuGKRMJQJglawEAAFVoTWARYZkWyAixQBJknF3F9N/BoP5MAaDE4nSAwmCUCwkGkIry1EwkwHUgEwjMItQi0Rwtr'
    'xMgmC0IblllAsAZChhwKQYGIE46EAWN5WSTjykMOGRWMLA0QYIOxV6AUYXokIoCEJCQDDQBngl50QHV2+WZ6brcJ48vomFwNYADc'
    'MQjJsFqEkkNGv0AdBBC3TbjHNg0dgxQEESwFAJ47xqLE1MQqeEM9KbklQ5oi4+DSPKFmcrNhgRguFhT3qJwTwxIycrsPAAAAAEJC'
    'FR/pkucKDqlhTZbKUBVrtkZGrThbSI1Y5LCQzjqLFI8HKVOxTuwtTFHQ2IMYLNlhQ+KWNRGldBBiLAHINoMcAAB0sm0bGAsiCO4y'
    'QhqMigQbLIgFCM3aoKlsGxQtCKmJWdWdnkTesmkeYbfJKkG4hA3TztJMVBJIS5ggw1g5o2sZnUfNTYCr0YHJkmslDL+QdhmUAmws'
    'oRqR6A9lCOv+EhiF3nGndygwsWOBwQYARzIGQUQMBgw3N27AN8hGCh0nhFBgC+QBgIjmyM/TnHFWRUV2FDVULQd7WWvxDQAAANYC'
    'AAAAXkz2OsXFJHwInmbq6Ulx2cuU0MUH3hbquXizYYFYZhXXuJaLYVkNJPQtAAAAAJhad5OSbYY0WkkBw0gNm62yNDS61EJ0t5F9'
    'xBkNJ5AZWXhPdvAmJ5QrSIdVshE4wYBCmwCnUIGciRxX0raWDid0bOPkihPFowJSJMNcWBKIRNYs2xDQbQzrstutyFXxRQZpACcQ'
    'aFdEJnYOuSBkumuEZPeEimIqZQbxsQpFuVikRDMDABS8J2ULGyFQiJ76ctXhV6sOS8J3XfQ+DguaKLtpVDYTIhjyDd3D/0cxwsah'
    'jYMbUgVZ0RNUyDqO7KvtEAf7cmgBAP4bprKFdkFxQz0z+Q1TXUMd0ByoJ5N9a6JVnEqpjAnyzQ0DAAAAilpktUsmSWyyWuYsc6aB'
    'qqSZxO7sJqYiYtUgz7KtVdVVlUi4EI6uoKIy0U4XIbCFwrFPHmlztyO//QiBqZCgaQojEKvkdmUKC0LAoR1iZ4IgERQecAgCcJCS'
    'KQiRpl9tBFlsEYSC7uy6Fl/PUJMtspGnlqQKikSDCJscb4PLpQiOoDAaSHqIocv60Fkg8AhIr0BTxgKQ1qAVcpy/WyBjxAoBbtKK'
    'kx40Zq+BWyB1+tBWayYm3xQOLWHksBtgMLvABBKWjWW8bwwAqGxVMchQeXzy8roGhAGErQCeO2a+JMXBS3KgHk1zycynWJ34xBfq'
    'ScmLpJwqpAxsKVVVFRuFIJlkAQAAAKDJI8MYUkZza75yg++O3v/SkX7O7pg9zTTkZS0jOUBKE1QlhtieaJsOhHCnM8ISosGZwiep'
    'yQnkFDiAwoD0PhfRiJsl7UCstnAs6K4OMG4smhBo0WrohbLKgzzs9YIwLKprqbJkJ4BBaMEoo5YHLYBBIFi7hBQsg4KkQhgWSd1e'
    'GoEFyEEraR4ypBiSyQEMAIOJkdTlciWhxAvXlVHb4MdjBd6u6Drz51Nv7UlPZA5kRlg2AAYckToYBBjs6n3ikpaXMQKGKYKKiOWo'
    'fEGmcg2+W4ayxPTFKvuzUDu8NQNcQk088Ae14Rtk/R4pM4AWtmKLqUoRI+Hjm1SDAAAAAGJtbo65jkzHxdjUp5I2iNxeNYcGmzWo'
    '9Mg2rE1aJAwxCLtiy24CtpbC1QAlIAZLYIwMXrUiiJQ4wQp2B7YcmQSEFUVynKjwFLgcJwyCc+7T3sNTCHcuGlYihxoQRUTI4GGd'
    'GDrsGU+GIcZr0KQJXLJBBauECSzT9vQYN7vCE1j2QA4QMhjL1RAloNeNBaQXImqCBjnQ/B2Z9oKMXt69Lu8kARgHtolbb8ABIPZl'
    'GcC2FdqEndBgiIAkSZLFrAOkfQTYdvyvQFwt3Vy5fmAAHlsGtCbpJF54Qj0rmS1jmTKIJV94Qz0r+QYAgEm2DjKrxiwmBULk8WsQ'
    'AAAAACiQkC2NObWRpC3SFwxpKOJconnBWGlnq7UXujPn8vPtzjDNRFRAcmX1UkSZipoARwFyiQG3guicb1vJ0j6moCjcHGQLrBo6'
    'kLvLkKYxOCATFCeGAixH2EAOYAARVEW1KC+ARfLYAkASlBxoujuzG1spJCQoVkg5ahlEmwaBJZIAEpeE8DXqJVgIA2MzACBNkARk'
    'QXpmACueBIt5BrdorL18+bEhDvcxtUFY35eNM1r35BdqYr3pREQUFTUNNZ9XUQxgpF9fLAN+S2asBF3CJ95gDxRvy4LGoEv4xA/Y'
    'A8WXjFDUMDITW1WlwTaZREIgeQIAAABA5QSOE+rKMjR0vxHGOIl5oBG2bNSqqvRet2ppV88og8qpplqBCAJ1AoMZwFluFltqEACQ'
    'oW0SRwCWSzQBkqokA4kESzxmdakUBhRLqm0BiEiCKQMA5eQn82RXQO5ykePldq01NSQgjEWgIrHgSocmRbxiJBzi6sAiJSaTpUNx'
    'XGyrBr4IgsdAEFFRQAPEtLTBdQncRf6kHFA5eGLcw+7pT8rKkGO/lw2D4ox7nBjYMghgMQJjicDsWkuWJEsgpDZye6t4YDsM9sUH'
    'l0aeS8aixsSSH6IfsAfGXTIVKTImHvgi17PxTYSikpHhFGCWdVSlyqMYeQZedQEAAADgf69wj8aairGamNJgUJMmGbX32FSZNVcs'
    'V+najAyL1iohnBAmXANrInkkBrtHQU5cKglVMmuEA1iUGGmABEIjUNn2JCDbIlTJdCsGeogNEpAQY4hd4EwQvtxpT6OVJizZjOOg'
    'PWWEzZIlq0CKWVl6WNTTWXckKJG4utD2FEb2QAMR1DAqZugJZNuaBAMgQMksyb2xT45jHRDeyxyWn/a9t5KFJLZy0Ed9NpL+snBm'
    'o0zqkWtHQYIdpvz5GCC0LGJkO8DGsSwHNr4QgKLDht0vbgUAnjtmrET4wYUb7KFp7RiLEvTgQ+e2qPbA5E2EPiVEZiTstNkHZzSr'
    'RrGqJGMAAAAAbE9pHCf2LKnYs6q0eXhNTlxgNDctwT41sdvINogpqebAc5iBloHaoIohYGMnI9OygguwQxlEtqHUn9RyI8GgSM/G'
    'hle/YXclhMpMT6dIMqaqUEoQQNkd+X7n2q4QpTI0EIqBeLAawQMVgSI1xKykO8iaqYm6YDypSrciIJK2YQPUMJhIdJFh0cIWFUks'
    '4IFuZ9FIXPBxlZNKS4EBy8RXcBCal2vpJ098R8ynxX9Yx3dY7lt9MV8l9kXMbBNC8CJJGFBckg0S9n6gHHo2vkvWskSIJX6ovppY'
    'ag+MuWSpU6RPug+dr6YXe8D0TVCZEGQZAWbDHPGqmqkSLyg6MQAAAABJVYcnAUlJA6h4NclD58NOdGZCSjcaI35LRQl24ZZh29Pi'
    'yC7sKhoSQusoLoAejBgcM8bYuZAUTCQDAC4ljmZjAfkh+JDGgLHWYF1YjalZh6RoCWgECVoBFFciNZM5khQa0qQnHrKUkqNJyk3K'
    'KgijmDYEg+0SxmQ8ZcmjAKcwJnFy42PZCIQd1jSNtSaJyBSkQTANQIjcjU8ZiRmH0igCRyYePicppobJM3WXPxfqI0ouRLtbtRUv'
    'JAUyMngV0BrLvlUdjALZsgMF0f8lWwB+S6YyxfiRfOAGe6CkloxFitVJ/MAT6lnxTVCZCqTIhGxxpg9SpTQrVUlaqclfAAAAAFCr'
    '5zLGmlJt2dCYUvo0Oaq9EpW6VafGjWZNvUjkyWU5DAZ1sdS3KBTGNkq56eY+bfJJEkFGSEaQ7S7HgQ1FKEVNByuSCSzHQlRYxyPG'
    'oQvbBjkTyT3I3mJgrdT0tSXnU/xRU4ECVL2dUKQiw/SKwFha3dWesbugRK5QsTPCSDOSsBgDGEVmgCJzhpUBjBZwVwFEJu6RwUbI'
    'gZzyXqxaL1GZN9gumFYIgYVMBxyRhupggVcyspMXWwQ3kiUQIGG7g2WMjOMIusLCsjDYAI8w3ks2LEbqJD7whnom7CVLliJ94sLb'
    'mno23kyQYINR1aaqSoyojq1BAAAAAMQimKg6GGo4GoZYRUzMJseYE1hNsaA2dDcIY3YwgWyJMAhCE0RCnQoRIsRghBoMq0UIrRYG'
    'ySIGMIYkKhBDDyByWUL9HjNcX9u0w8HCxg7wIpehkbTapDNKkm7FoS2QBXS4AIVKtrsDFDGsJpZdDHBBqkBIUdGAgdWgsxcojQQe'
    'suomaCysWNEKpjyGhDzPqDiRtlxh/qkNJgBH2AJ1Sr/m8qRLaLkTCYuyQOCuAGQkAMdgByAWJjIgmCK529X8ABHaclevMhjdFoAx'
    'sgA+Swa4RtYSLtnbTD2XxJYBKKEm5ZJ9LdSTyVtgqr5MiYDFNjh0uCtVYoLBmNkgAAAAQBqise4vIwhYa2ATw7RYHbEIahqZM2mM'
    'dkshp4IhOOowtIUUBm2LEWgjAhjkAhRaoQyFwBXSXwN2CLEUFFhBLrC59KKWWAMP5IRY4MpiXRAhnnQpBOgUqkioRmC8isDT8jgL'
    'Nx0kISjhoziYasLITFtkYgZgsQYETkvlFaN2s/nVCGS28gyKXQ9C5K5zCROHVVrHfnaaW9b8OBTbkW53jDpt1I2wIkBCAPO6w/SI'
    'LXDEIAexcCtFbdugbhQF5u7dXvnmtj0hAJ5LxqYmxcRD8oR6Ntkts1iSx8QleJqwByYvgaKGiCiDmdGKqUpFV5DIyw0CAAAAYLUL'
    'oOq9V4uZkRN70y2zbWmBWJoWakNFYq4VBFvEFhJh0GXoysyySgxkUCs2dlSAZALZkDHvBrCIkaFIA3Jo7JUEYSmG0DaMYALsghob'
    'iDUx7GQiwMTOzLWXIjChFBtXICJjWk65O84ZYphMFQwSM2Mpwka2CcQYSSIWIMcLgAkQMTTIuXQKkPIY/NShqUEMBJQm6VZsI7bz'
    'Da3NKh+mk2oR3JS0DnmOmKCif7ZeAzhwiIxQHGCMIAg6MrZCbMuiKwG+Wxa6JnmTHrihnkp2zVLGJHEoD8aEWukLslIhU2IWXWNU'
    'JSahhDe7UlwFAAAAwKg106DqUaw1sT1m07RUwzBHYWGv222xO0GM7RYTGYSJmiKIqxeyLRBCY0JWgSJUGLpDiQRI2ZnxYqdyJcB4'
    '2dUTIVhkaECyIgBkAUYRpAQGAfFQOQ1rh9M2gRcBocdgC8ViZBcxMDIuBMHYXiWwFAHUZMa6SfyunK8mIW+KnX5oKaXsJs/Aps0C'
    'UCA1wUPy/0jXACSx2haCeeKUpJPQeeWKJOHLHbCkfW5Qa2MQYt+ALHktooCIAgiHRsfIzd5EDntA3gkLhhy/CgdWSlZRTYoJeEM9'
    'mZyWFaLF+ATJDfVU8gMAIMmirJyKgDnYNNjUZFJQYzIGAAAAAFEQURNjXdvaeN2nqVp6jLBolnyHHVUlpq9xnze9alTxPsi9wV6F'
    'mhU43kgJEMbTxAHRcYxdTzdUuCEwHoxXhcYZSUox0pi2IhNjIMGRRINM4FB0erS7A+gxgNNMtEkp7LKmaI33QOpTrbVVp8uOQWGr'
    '1glyBcFMioAva7pFMU4otz2D8MKsKjI3XJFjcIOovRpB0RTOFeLWq0TyQniUH5nObI03G3JMpyv/9yRU0EGvEmS3JGQjWwEswpgg'
    'Yyt7bOQgBmQjKbCMbRHaT9qrDZaUlsflksfeX6l52d7qln4HWLAM8hwQoOroaFetzdZTVOZEEUusyidMFpwaWw52NtYdUADMuv12'
    'egt/t26jn1rT0O8HYLPEAaAGcN5Mqd61QVRUtC0h98QdkXew3aarMzIquUQ4v1fEqQDcrkEZruxTy2bycp2dfFf9zAxi1uIO4JpU'
    'biesVz0h0Zh94o33IZor7bhDo1+vSMYB9i7kdtjdYnsvFp3AAFx6sRqmI34TvRT92IbTHttJy3YOAIuy0JObMBi0Pv58XV7CwPQa'
    'hEHYjca6NR6L0aADBGae+eCRx5xZEQ46gflfLQ=='
)

# som do carro andando (OGG em texto; não precisa mexer)
SOM_RUA = (
    'T2dnUwACAAAAAAAAAADKmIYkAAAAAK3hPrsBHgF2b3JiaXMAAAAAAYC7AAAAAAAAgDgBAAAAAAC4AU9nZ1MAAAAAAAAAAAAAypiG'
    'JAEAAADe9vJeDkD///////////////+BA3ZvcmJpcw0AAABMYXZmNjAuMTYuMTAxAQAAAB8AAABlbmNvZGVyPUxhdmM2MC4zMS4x'
    'MDIgbGlidm9yYmlzAQV2b3JiaXMiQkNWAQBAAAAkcxgqRqVzFoQQGkJQGeMcQs5r7BlCTBGCHDJMW8slc5AhpKBCiFsogdCQVQAA'
    'QAAAh0F4FISKQQghhCU9WJKDJz0IIYSIOXgUhGlBCCGEEEIIIYQQQgghhEU5aJKDJ0EIHYTjMDgMg+U4+ByERTlYEIMnQegghA9C'
    'uJqDrDkIIYQkNUhQgwY56ByEwiwoioLEMLgWhAQ1KIyC5DDI1IMLQoiag0k1+BqEZ0F4FoRpQQghhCRBSJCDBkHIGIRGQViSgwY5'
    'uBSEy0GoGoQqOQgfhCA0ZBUAkAAAoKIoiqIoChAasgoAyAAAEEBRFMdxHMmRHMmxHAsIDVkFAAABAAgAAKBIiqRIjuRIkiRZkiVZ'
    'kiVZkuaJqizLsizLsizLMhAasgoASAAAUFEMRXEUBwgNWQUAZAAACKA4iqVYiqVoiueIjgiEhqwCAIAAAAQAABA0Q1M8R5REz1RV'
    '17Zt27Zt27Zt27Zt27ZtW5ZlGQgNWQUAQAAAENJpZqkGiDADGQZCQ1YBAAgAAIARijDEgNCQVQAAQAAAgBhKDqIJrTnfnOOgWQ6a'
    'SrE5HZxItXmSm4q5Oeecc87J5pwxzjnnnKKcWQyaCa0555zEoFkKmgmtOeecJ7F50JoqrTnnnHHO6WCcEcY555wmrXmQmo21Oeec'
    'Ba1pjppLsTnnnEi5eVKbS7U555xzzjnnnHPOOeec6sXpHJwTzjnnnKi9uZab0MU555xPxunenBDOOeecc84555xzzjnnnCA0ZBUA'
    'AAQAQBCGjWHcKQjS52ggRhFiGjLpQffoMAkag5xC6tHoaKSUOggllXFSSicIDVkFAAACAEAIIYUUUkghhRRSSCGFFGKIIYYYcsop'
    'p6CCSiqpqKKMMssss8wyyyyzzDrsrLMOOwwxxBBDK63EUlNtNdZYa+4555qDtFZaa621UkoppZRSCkJDVgEAIAAABEIGGWSQUUgh'
    'hRRiiCmnnHIKKqiA0JBVAAAgAIAAAAAAT/Ic0REd0REd0REd0REd0fEczxElURIlURIt0zI101NFVXVl15Z1Wbd9W9iFXfd93fd9'
    '3fh1YViWZVmWZVmWZVmWZVmWZVmWIDRkFQAAAgAAIIQQQkghhRRSSCnGGHPMOegklBAIDVkFAAACAAgAAABwFEdxHMmRHEmyJEvS'
    'JM3SLE/zNE8TPVEURdM0VdEVXVE3bVE2ZdM1XVM2XVVWbVeWbVu2dduXZdv3fd/3fd/3fd/3fd/3fV0HQkNWAQASAAA6kiMpkiIp'
    'kuM4jiRJQGjIKgBABgBAAACK4iiO4ziSJEmSJWmSZ3mWqJma6ZmeKqpAaMgqAAAQAEAAAAAAAACKpniKqXiKqHiO6IiSaJmWqKma'
    'K8qm7Lqu67qu67qu67qu67qu67qu67qu67qu67qu67qu67qu67quC4SGrAIAJAAAdCRHciRHUiRFUiRHcoDQkFUAgAwAgAAAHMMx'
    'JEVyLMvSNE/zNE8TPdETPdNTRVd0gdCQVQAAIACAAAAAAAAADMmwFMvRHE0SJdVSLVVTLdVSRdVTVVVVVVVVVVVVVVVVVVVVVVVV'
    'VVVVVVVVVVVVVVVVVVVVTdM0TRMIDVkJAAABANBac8ytl45B6KyXyCikoNdOOeak18wogpznEDFjmMdSMUMMxpZBhJQFQkNWBABR'
    'AACAMcgxxBxyzknqJEXOOSodpcY5R6mj1FFKsaZaO0qltlRr45yj1FHKKKVaS6sdpVRrqrEAAIAABwCAAAuh0JAVAUAUAACBDFIK'
    'KYWUYs4p55BSyjnmHGKKOaecY845KJ2UyjknnZMSKaWcY84p55yUzknmnJPSSSgAACDAAQAgwEIoNGRFABAnAOBwHE2TNE0UJU0T'
    'RU8UXdcTRdWVNM00NVFUVU0UTdVUVVkWTVWWJU0zTU0UVVMTRVUVVVOWTVW1Zc80bdlUVd0WVdW2ZVv2fVeWdd0zTdkWVdW2TVW1'
    'dVeWdV22bd2XNM00NVFUVU0UVddUVds2VdW2NVF0XVFVZVlUVVl2XVnXVVfWfU0UVdVTTdkVVVWWVdnVZVWWdV90Vd1WXdnXVVnW'
    'fdvWhV/WfcKoqrpuyq6uq7Ks+7Iu+7rt65RJ00xTE0VV1URRVU1XtW1TdW1bE0XXFVXVlkVTdWVVln1fdWXZ10TRdUVVlWVRVWVZ'
    'lWVdd2VXt0VV1W1Vdn3fdF1dl3VdWGZb94XTdXVdlWXfV2VZ92Vdx9Z13/dM07ZN19V101V139Z15Zlt2/hFVdV1VZaFX5Vl39eF'
    '4Xlu3ReeUVV13ZRdX1dlWRduXzfavm48r21j2z6yryMMR76wLF3bNrq+TZh13egbQ+E3hjTTtG3TVXXddF1fl3XdaOu6UFRVXVdl'
    '2fdVV/Z9W/eF4fZ93xhV1/dVWRaG1ZadYfd9pe4LlVW2hd/WdeeYbV1YfuPo/L4ydHVbaOu6scy+rjy7cXSGPgIAAAYcAAACTCgD'
    'hYasCADiBAAYhJxDTEGIFIMQQkgphJBSxBiEzDkpGXNSQimphVJSixiDkDkmJXNOSiihpVBKS6GE1kIpsYVSWmyt1ZpaizWE0loo'
    'pbVQSouppRpbazVGjEHInJOSOSellNJaKKW1zDkqnYOUOggppZRaLCnFWDknJYOOSgchpZJKTCWlGEMqsZWUYiwpxdhabLnFmHMo'
    'pcWSSmwlpVhbTDm2GHOOGIOQOSclc05KKKW1UlJrlXNSOggpZQ5KKinFWEpKMXNOSgchpQ5CSiWlGFNKsYVSYisp1VhKarHFmHNL'
    'MdZQUoslpRhLSjG2GHNuseXWQWgtpBJjKCXGFmOurbUaQymxlZRiLCnVFmOtvcWYcyglxpJKjSWlWFuNucYYc06x5ZparLnF2Gtt'
    'ufWac9CptVpTTLm2GHOOuQVZc+69g9BaKKXFUEqMrbVaW4w5h1JiKynVWEqKtcWYc2ux9lBKjCWlWEtKNbYYa4419ppaq7XFmGtq'
    'seaac+8x5thTazW3GGtOseVac+695tZjAQAAAw4AAAEmlIFCQ1YCAFEAAAQhSjEGoUGIMeekNAgx5pyUijHnIKRSMeYchFIy5yCU'
    'klLmHIRSUgqlpJJSa6GUUlJqrQAAgAIHAIAAGzQlFgcoNGQlAJAKAGBwHMvyPFE0Vdl2LMnzRNE0VdW2HcvyPFE0TVW1bcvzRNE0'
    'VdV1dd3yPFE0VVV1XV33RFE1VdV1ZVn3PVE0VVV1XVn2fdNUVdV1ZVm2hV80VVd1XVmWZd9YXdV1ZVm2dVsYVtV1XVmWbVs3hlvX'
    'dd33hWE5Ordu67rv+8LxO8cAAPAEBwCgAhtWRzgpGgssNGQlAJABAEAYg5BBSCGDEFJIIaUQUkoJAAAYcAAACDChDBQashIAiAIA'
    'AAiRUkopjZRSSimlkVJKKaWUEkIIIYQQQgghhBBCCCGEEEIIIYQQQgghhBBCCCGEEEIIBQD4TzgA+D/YoCmxOEChISsBgHAAAMAY'
    'pZhyDDoJKTWMOQahlJRSaq1hjDEIpaTUWkuVcxBKSam12GKsnINQUkqtxRpjByGl1lqssdaaOwgppRZrrDnYHEppLcZYc86995BS'
    'azHWWnPvvZfWYqw159yDEMK0FGOuufbge+8ptlprzT34IIRQsdVac/BBCCGEizH33IPwPQghXIw55x6E8MEHYQAAd4MDAESCjTOs'
    'JJ0VjgYXGrISAAgJACAQYoox55yDEEIIkVKMOecchBBCKCVSijHnnIMOQgglZIw55xyEEEIopZSMMeecgxBCCaWUkjnnHIQQQiil'
    'lFIy56CDEEIJpZRSSucchBBCCKWUUkrpoIMQQgmllFJKKSGEEEIJpZRSSiklhBBCCaWUUkoppYQQSiillFJKKaWUEEIppZRSSiml'
    'lBJCKKWUUkoppZSSQimllFJKKaWUUlIopZRSSimllFJKCaWUUkoppZSUUkkFAAAcOAAABBhBJxlVFmGjCRcegEJDVgIAQAAAFMRW'
    'U4mdQcwxZ6khCDGoqUJKKYYxQ8ogpilTCiGFIXOKIQKhxVZLxQAAABAEAAgICQAwQFAwAwAMDhA+B0EnQHC0AQAIQmSGSDQsBIcH'
    'lQARMRUAJCYo5AJAhcVF2sUFdBnggi7uOhBCEIIQxOIACkjAwQk3PPGGJ9zgBJ2iUgcBAAAAAGAAAA8AAMcFEBHRHEaGxgZHh8cH'
    'SEgAAAAAALgAwAcAwCECREQ0h5GhscHR4fEBEhIAAAAAAAAAAAAEBAQAAAAAAAIAAAAEBE9nZ1MAAMC+AAAAAAAAypiGJAIAAADC'
    'pTjvMiQjtaGmq6impaeopqavp6iqoqylpqmko6uimaumpailqKeiqKilqK2ooqqmqqSqqKmvTOs7pbpbvC0Sh+LUX58HsyY/bj3g'
    'ZnrnFzKWE757ssk5zOkNdPG9Nv/6/SsEnWBB8owfJP99hLiwvSn3GDt7OLWVnR8PSjE6+iWtZ+gKOFBTchu/ctbED5xk3jhGdEdk'
    'yAHImD1GSQzGOveXrvea/oykM3b3kc0oTu/Mxa82GsqIteGMXIrmCW5l31gg3nJrhGfIj7sc2TKoNi0L23OdV2uo50o24VhrD6BW'
    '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'
)

if __name__ == '__main__':
    CidadeApp().run()
