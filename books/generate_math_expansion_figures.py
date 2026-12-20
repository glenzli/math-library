#!/usr/bin/env python3
"""Generate the elementary mathematical figures in the expansion textbooks."""

from html import escape
from math import cos, exp, log2, pi, sin, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INK = "#263548"
GRID = "#e2e7ee"
BLUE = "#365da6"
TEAL = "#16766f"
ORANGE = "#ad591e"
PALE = "#e3f3ef"


class Figure:
    def __init__(self, title, width=680, height=360):
        self.width, self.height = width, height
        self.parts = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-label="{escape(title)}">',
            f"<title>{escape(title)}</title>",
            f'<rect width="{width}" height="{height}" fill="white"/>',
            '<g font-family="system-ui, sans-serif" font-size="15">',
        ]

    def line(self, x1, y1, x2, y2, color=INK, width=1.5, dash=None):
        dashed = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(
            f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" stroke="{color}" stroke-width="{width}"{dashed}/>'
        )

    def text(self, x, y, label, color=INK, size=15, anchor="middle"):
        self.parts.append(
            f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-size="{size}" text-anchor="{anchor}">{escape(str(label))}</text>'
        )

    def circle(self, x, y, color, radius=4, stroke="white"):
        self.parts.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{radius}" fill="{color}" stroke="{stroke}" stroke-width="1.2"/>'
        )

    def path(self, points, color, width=2.7, dash=None):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        dashed = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(
            f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" stroke-linecap="round"{dashed}/>'
        )

    def rect(self, x, y, w, h, color):
        self.parts.append(
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}" stroke="#b5c3d0" stroke-width="1"/>'
        )

    def save(self, book, name):
        folder = ROOT / book / "figures"
        folder.mkdir(exist_ok=True)
        (folder / name).write_text("\n".join(self.parts + ["</g>", "</svg>", ""]), encoding="utf-8")


class Axes:
    def __init__(self, figure, xlim, ylim, xticks, yticks, xlabel, ylabel):
        self.f = figure
        self.xlim, self.ylim = xlim, ylim
        self.left, self.right = 68, 630
        self.top, self.bottom = 28, 304
        for x in xticks:
            xx = self.x(x)
            figure.line(xx, self.top, xx, self.bottom, GRID)
            figure.text(xx, self.bottom + 20, f"{x:g}", size=13)
        for y in yticks:
            yy = self.y(y)
            figure.line(self.left, yy, self.right, yy, GRID)
            figure.text(self.left - 10, yy + 5, f"{y:g}", size=13, anchor="end")
        figure.line(self.left, self.bottom, self.right, self.bottom)
        figure.line(self.left, self.top, self.left, self.bottom)
        figure.text(self.right, self.bottom + 44, xlabel, anchor="end")
        figure.text(self.left, 19, ylabel, anchor="start")

    def x(self, value):
        return self.left + (value - self.xlim[0]) / (self.xlim[1] - self.xlim[0]) * (self.right - self.left)

    def y(self, value):
        return self.bottom - (value - self.ylim[0]) / (self.ylim[1] - self.ylim[0]) * (self.bottom - self.top)

    def points(self, values, color, **kwargs):
        self.f.path([(self.x(x), self.y(y)) for x, y in values], color, **kwargs)

    def point(self, x, y, color, radius=4):
        self.f.circle(self.x(x), self.y(y), color, radius)

    def label(self, x, y, label, color=INK, anchor="start"):
        self.f.text(self.x(x), self.y(y), label, color, 15, anchor)


def analysis_limit():
    f = Figure("Terms of the increasing sequence and its limit")
    a = Axes(f, (0, 15), (0, 1.1), (1, 5, 6, 10, 14), (0, .2, .4, .6, .8, 1), "n", "aₙ")
    a.points([(0, 1), (15, 1)], TEAL, width=1.8, dash="7 5")
    a.points([(0, .8), (15, .8)], ORANGE, width=1.6, dash="5 5")
    for n in range(1, 15):
        a.point(n, 1 - 1 / n, BLUE if n <= 5 else TEAL, 4.5)
    a.label(11, 1.025, "L = 1", TEAL)
    a.label(10, .755, "L − ε = 0.8", ORANGE)
    a.label(6.1, .48, "N = 6", INK)
    f.line(a.x(6), a.y(.5), a.x(6), a.y(1 - 1/6) + 8, "#8296a9", 1.2, "3 4")
    f.save("mathematical-analysis", "01_monotone_limit.svg")


def probability_grid():
    f = Figure("Ordered outcomes of two draws, with and without replacement")
    for left, heading, diagonal_allowed in [(68, "With replacement", True), (378, "Without replacement", False)]:
        f.text(left + 90, 34, heading, size=16)
        f.text(left + 90, 53, "second draw", size=12)
        labels = ["r₁", "r₂", "b"]
        for column, label in enumerate(labels):
            f.text(left + 30 + column * 60, 81, label)
        for row, label in enumerate(labels):
            f.text(left - 11, 120 + row * 60, label, anchor="end")
            for column in range(3):
                x, y = left + column * 60, 84 + row * 60
                valid = diagonal_allowed or row != column
                intersection = valid and row < 2 and column < 2
                f.rect(x, y, 60, 60, PALE if intersection else ("white" if valid else "#edf0f3"))
                if valid:
                    f.circle(x + 30, y + 30, TEAL if intersection else BLUE, 5)
                else:
                    f.line(x + 23, y + 23, x + 37, y + 37, "#8895a3", 2)
                    f.line(x + 23, y + 37, x + 37, y + 23, "#8895a3", 2)
        f.text(left + 90, 291, "4 / 9" if diagonal_allowed else "2 / 6", TEAL, 18)
    f.circle(177, 332, TEAL, 5)
    f.text(189, 337, "both red", TEAL, 14, "start")
    f.circle(311, 332, BLUE, 5)
    f.text(323, 337, "other outcome", BLUE, 14, "start")
    f.save("probability-and-statistics", "01_replacement_grid.svg")


def cooling():
    f = Figure("Cooling model and two piecewise linear approximations")
    a = Axes(f, (0, 15), (15, 85), (0, 5, 10, 15), (20, 35, 50, 65, 80), "time (min)", "temperature (°C)")
    a.points([(i / 20, 20 + 60 * exp(-i / 200)) for i in range(301)], BLUE)
    a.points([(0, 80), (10, 20)], ORANGE, dash="6 4")
    a.points([(0, 80), (5, 50), (10, 35)], TEAL)
    for t, y in [(0, 80), (5, 50), (10, 35)]:
        a.point(t, y, TEAL)
    a.points([(0, 20), (15, 20)], "#8895a3", width=1.2, dash="5 5")
    a.label(10.4, 44, "exact solution", BLUE)
    a.label(7.1, 47, "5-min steps", TEAL)
    a.label(4.7, 36, "initial tangent", ORANGE)
    f.save("differential-equations-and-computation", "01_cooling.svg")


def reparameterization():
    f = Figure("Two parametrizations of a single line segment")
    a = Axes(f, (0, 1), (0, 1.06), (0, .25, .5, .75, 1), (0, .25, .5, .75, 1), "t", "position x")
    a.points([(0, 0), (1, 1)], BLUE)
    a.points([(t / 100, ((t / 100) + (t / 100)**2) / 2) for t in range(101)], TEAL)
    a.point(0, 0, INK)
    a.point(1, 1, INK)
    a.label(.24, .32, "x = t", BLUE)
    a.label(.52, .34, "x = (t + t²) / 2", TEAL)
    f.save("differential-geometry", "01_reparameterization.svg")


def parabola():
    f = Figure("The real parabola and its horizontal tangent at the origin")
    a = Axes(f, (-2.1, 2.1), (-.3, 4.5), (-2, -1, 0, 1, 2), (0, 1, 2, 3, 4), "x", "y")
    a.points([(i / 40, (i / 40)**2) for i in range(-80, 81)], BLUE)
    a.points([(-2.1, 0), (2.1, 0)], TEAL)
    a.point(0, 0, ORANGE, 5.5)
    a.label(1.18, 3.3, "y = x²", BLUE)
    a.label(.8, .15, "y = 0", TEAL)
    a.label(.12, .38, "(0, 0)", ORANGE)
    f.save("commutative-algebra-and-algebraic-geometry", "01_parabola.svg")


def linear_fit():
    f = Figure("Least-squares line through the fitted values")
    a = Axes(f, (-.15, 2.15), (.75, 2.5), (0, 1, 2), (1, 1.5, 2, 2.5), "s", "reading")
    fitted = lambda s: 7 / 6 + s / 2
    a.points([(-.15, fitted(-.15)), (2.15, fitted(2.15))], BLUE)
    for x, y in [(0, 1), (1, 2), (2, 2)]:
        a.points([(x, y), (x, fitted(x))], ORANGE, width=2)
        a.point(x, fitted(x), BLUE, 3.5)
        a.point(x, y, INK, 5.5)
    a.label(1.05, 2.32, "a + bs", BLUE)
    a.label(.12, 1.07, "residuals", ORANGE)
    f.save("optimization-and-variational-methods", "01_linear_fit.svg")


def odd_and_even_cycles():
    f = Figure("Alternating vertex colors on four- and five-vertex cycles")
    for center, count in [(177, 4), (503, 5)]:
        points = [(center + 97 * sin(2*pi*i/count), 157 - 97*cos(2*pi*i/count))
                  for i in range(count)]
        for i, (x, y) in enumerate(points):
            nx, ny = points[(i+1) % count]
            f.line(x, y, nx, ny, ORANGE if count == 5 and i == count-1 else INK,
                   3 if count == 5 and i == count-1 else 1.8)
        for i, (x, y) in enumerate(points):
            f.circle(x, y, BLUE if i % 2 == 0 else TEAL, 15)
            f.text(x, y+5, 1 + i % 2, "white", 14)
        f.text(center, 292, f"C{count}", size=20)
        f.text(center, 320, "χ = 2" if count == 4 else "χ = 3, conflict with 2 colors",
               TEAL if count == 4 else ORANGE, 14)
    f.save("combinatorics-and-graph-theory", "03_odd_even_cycles.svg")


def embedded_cube():
    f = Figure("Planar embedding of the cube: two squares and four joining edges")
    outer = [(200, 40), (480, 40), (480, 320), (200, 320)]
    inner = [(270, 110), (410, 110), (410, 250), (270, 250)]
    for frame in (outer, inner):
        f.path(frame + frame[:1], BLUE, width=2.4)
    for a, b in zip(outer, inner):
        f.line(*a, *b, BLUE, 2.4)
    for x, y in outer + inner:
        f.circle(x, y, INK, 4.7)
    for x, y, caption in [(340, 80, "F₂"), (445, 185, "F₃"), (340, 286, "F₄"),
                          (235, 185, "F₅"), (340, 185, "F₁"), (553, 185, "F₆ (outer)")]:
        f.text(x, y, caption, TEAL, 16)
    f.save("combinatorics-and-graph-theory", "04_planar_cube.svg")


def goursat_subdivision():
    f = Figure("A triangle divided into four similar triangles by its side midpoints")
    vertices = [(130, 276), (550, 276), (340, 38)]
    midpoints = [((x+u)/2, (y+v)/2) for (x,y),(u,v) in zip(vertices, vertices[1:]+vertices[:1])]
    f.path(vertices + vertices[:1], INK, width=3)
    f.path(midpoints + midpoints[:1], BLUE, width=2.2)
    for x, y in midpoints:
        f.circle(x, y, BLUE, 4.2)
    for x, y, label in [(235, 227, "T₁"), (445, 227, "T₂"), (340, 117, "T₃"), (340, 207, "T₄")]:
        f.text(x, y, label, TEAL, 20)
    f.text(340, 320, "P(Tⱼ) = P(T)/2;   D(Tⱼ) = D(T)/2", INK, 16)
    f.save("complex-analysis", "02_triangle_subdivision.svg")


def binary_entropy():
    f = Figure("Entropy of a Bernoulli random variable")
    a = Axes(f, (0, 1), (0, 1.08), (0, .25, .5, .75, 1), (0, .25, .5, .75, 1), "p", "H (bit)")
    def entropy(p):
        return -p*log2(p) - (1-p)*log2(1-p) if 0 < p < 1 else 0
    a.points([(i/200,entropy(i/200)) for i in range(201)], BLUE)
    for p in (0, .5, 1):
        a.point(p, entropy(p), TEAL, 5)
    a.label(.54, .94, "maximum = 1 bit", TEAL)
    f.line(a.x(.5), a.y(0), a.x(.5), a.y(.99), ORANGE, 1.4, "4 5")
    f.save("information-theory", "01_binary_entropy.svg")


def oscillator_path():
    f = Figure("Position of the ideal harmonic oscillator from the worked example")
    a = Axes(f, (0, 1.65), (-1.58, 1.58), (0, .4, .8, 1.2, 1.6), (-1, 0, 1), "time (s)", "position (cm)")
    def x(t):
        return sqrt(2)*cos(4*t-pi/4)
    a.points([(i/200,x(i/200)) for i in range(321)], BLUE)
    a.point(0, 1, INK, 5)
    a.point(pi/16, sqrt(2), TEAL, 5)
    a.point(pi/8, 1, ORANGE, 5)
    for t, color in [(pi/16,TEAL),(pi/8,ORANGE)]:
        f.line(a.x(t), a.y(-1.58), a.x(t), a.y(x(t)), color, 1.25, "4 5")
    a.label(.25, 1.42, "turning", TEAL)
    a.label(.43, .91, "return", ORANGE)
    f.save("classical-mechanics", "01_oscillator.svg")


def heat_modes():
    f = Figure("The first temperature mode decays with time")
    a = Axes(f, (0, 1), (0, 1.12), (0, .25, .5, .75, 1), (0, .25, .5, .75, 1), "x/L", "u/B")
    for tau, color in [(0, BLUE), (.6, TEAL), (1.2, ORANGE)]:
        a.points([(i/240, exp(-tau)*sin(pi*i/240)) for i in range(241)], color)
    a.label(.56, 1.02, "τ = 0", BLUE)
    a.label(.58, .59, "τ = 0.6", TEAL)
    a.label(.58, .34, "τ = 1.2", ORANGE)
    f.save("partial-differential-equations", "01_heat_mode.svg")


def fourier_projection():
    f = Figure("The first and fifth finite Fourier projections of the absolute value function")
    a = Axes(f, (-1, 1), (0, 1.1), (-1, -.5, 0, .5, 1), (0, .25, .5, .75, 1), "x/π", "f/π")
    def partial(z, n):
        return .5 - 4/pi**2*sum(cos(k*pi*z)/k**2 for k in range(1, n+1, 2))
    a.points([(-1+2*i/320, partial(-1+2*i/320, 1)) for i in range(321)], ORANGE, dash="5 4")
    a.points([(-1+2*i/320, partial(-1+2*i/320, 5)) for i in range(321)], TEAL)
    a.points([(-1, 1), (0, 0), (1, 1)], BLUE)
    for x, color, label, dashed in [(95, BLUE, "|x|", None), (260, ORANGE, "S₁", "5 4"), (410, TEAL, "S₅", None)]:
        f.line(x, 52, x+35, 52, color, 2.5, dashed)
        f.text(x+42, 57, label, color, 15, "start")
    f.save("fourier-and-harmonic-analysis", "01_absolute_value_projection.svg")


def triangle_hull():
    f = Figure("The triangle is the convex hull of its three vertices")
    def px(x):
        return 100+85*x
    def py(y):
        return 305-85*y
    for x in range(4):
        f.line(px(x), py(0), px(x), py(3.1), GRID)
        f.text(px(x), 327, x, size=13)
    for y in range(4):
        f.line(px(0), py(y), px(3), py(y), GRID)
        f.text(86, py(y)+5, y, size=13, anchor="end")
    polygon = " ".join(f"{px(x):.2f},{py(y):.2f}" for x,y in [(0,0),(2,0),(0,3)])
    f.parts.append(f'<polygon points="{polygon}" fill="{PALE}" stroke="{TEAL}" stroke-width="2.8"/>')
    f.line(px(1), py(0), px(0), py(3), ORANGE, 2, "6 5")
    for x,y,label,color,dx,dy in [(0,0,"A",BLUE,0,43),(2,0,"B",BLUE,0,43),(0,3,"C",BLUE,-19,-9),(1,0,"M",ORANGE,0,43),(2/3,1,"P",ORANGE,13,-10)]:
        f.circle(px(x), py(y), color, 5)
        f.text(px(x)+dx, py(y)+dy, label, color)
    f.text(357, 71, "conv{A, B, C}", TEAL, 17, "start")
    f.text(357, 124, "M = (1, 0)", ORANGE, 15, "start")
    f.text(357, 151, "P = ⅔ M + ⅓ C", ORANGE, 15, "start")
    f.text(357, 177, "= (⅔, 1)", ORANGE, 15, "start")
    f.save("convex-and-discrete-geometry", "01_triangle_hull.svg")


def wave_split():
    f = Figure("The initial bump separates into two half-height traveling waves")
    a = Axes(f, (-3, 3), (0, 1.12), (-3, -1.5, 0, 1.5, 3), (0, .5, 1), "x", "u")

    def bump(x):
        return (1 - x*x)**3 if abs(x) <= 1 else 0

    samples = [-3 + i/80 for i in range(481)]
    a.points([(x, bump(x)) for x in samples], BLUE, dash="6 5")
    a.points([(x, (bump(x-1.5)+bump(x+1.5))/2) for x in samples], TEAL)
    for x in (-1.5, 1.5):
        a.point(x, .5, TEAL)
    a.label(-.82, 1.045, "ct = 0", BLUE, "end")
    a.label(1.62, .61, "ct = 1.5", TEAL)
    f.save("partial-differential-equations", "03_wave_split.svg")


def refraction_path():
    f = Figure("A single-interface path and the two angles measured from the normal")
    f.rect(46, 25, 588, 155, "#eef4ff")
    f.rect(46, 180, 588, 155, "#e3f3ef")
    f.line(46, 180, 634, 180, INK, 2)
    a, p, b = (140, 60), (330, 180), (430, 300)
    f.line(330, 38, 330, 321, "#708093", 1.6, "6 5")
    f.path([a, p, b], BLUE, 3.2)
    f.path([a, b], "#8c99aa", 1.5, "5 5")
    for (x, y), label, dx, dy in [(a, "A", -17, -10), (p, "P(s)", -18, 22), (b, "B", 18, 6)]:
        f.circle(x, y, BLUE, 5)
        f.text(x+dx, y+dy, label, BLUE, 16)
    # The upper arc uses the reversed incoming vector and upward normal;
    # its magnitude equals the angle of incidence.
    from math import atan2
    first = atan2(p[0]-a[0], p[1]-a[1])
    second = atan2(b[0]-p[0], b[1]-p[1])
    f.path([(p[0]-41*sin(first*i/36), p[1]-41*cos(first*i/36)) for i in range(37)], ORANGE, 1.8)
    f.path([(p[0]+51*sin(second*i/36), p[1]+51*cos(second*i/36)) for i in range(37)], ORANGE, 1.8)
    f.text(302, 126, "θ₁", ORANGE, 17)
    f.text(356, 244, "θ₂", ORANGE, 17)
    f.text(591, 49, "n₁", BLUE, 19)
    f.text(591, 310, "n₂ > n₁", TEAL, 18)
    f.text(619, 171, "y = 0", INK, 14, "end")
    f.text(337, 320, "normal", INK, 13, "start")
    f.save("mathematical-optics", "01_refraction.svg")


def parity_automaton():
    f = Figure("A two-state deterministic automaton for even-length words", height=310)
    f.parts.append('<path d="M64 155 L170 155 M250 115 C310 55 370 55 430 115 M430 195 C370 255 310 255 250 195" fill="none" stroke="#365da6" stroke-width="2.8"/>')
    f.parts.append('<path d="M170 155 L158 149 L158 161 Z M430 115 L416 111 L426 101 Z M250 195 L264 199 L254 209 Z" fill="#365da6"/>')
    for x, label in [(220, "E"), (460, "O")]:
        f.parts.append(f'<circle cx="{x}" cy="155" r="49" fill="none" stroke="{INK}" stroke-width="2.6"/>')
        f.text(x, 163, label, INK, 23)
    f.parts.append(f'<circle cx="220" cy="155" r="42" fill="none" stroke="{TEAL}" stroke-width="2.2"/>')
    f.text(340, 54, "0, 1", BLUE, 17)
    f.text(340, 267, "0, 1", BLUE, 17)
    f.text(103, 144, "initial", INK, 14)
    f.text(220, 287, "accepting", TEAL, 15)
    f.save("mathematical-computer-science", "01_parity_automaton.svg")


def sheared_square():
    f = Figure("The square and its image under the horizontal shear")
    for ox, shear, title in [(82, 0., "Original"), (390, .5, "ε = 0.5")]:
        def point(x, y):
            return ox + 140*(x+shear*y), 247-140*y

        for k in range(3):
            c = GRID if k == 1 else INK
            f.path([point(k/2, 0), point(k/2, 1)], c, width=1.6)
            f.path([point(0, k/2), point(1, k/2)], c, width=1.6)
        f.path([point(0, 0), point(1, 1)], TEAL, width=2.6)
        f.path([point(0, 1), point(1, 0)], ORANGE, width=2.6)
        for x, y in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            f.circle(*point(x, y), INK, 3.4)
        f.text(ox+95, 70, title, size=18)
        f.text(ox+95, 290, "(x₁, x₂)" if shear == 0 else "(x₁ + εx₂, x₂)", size=15)
    f.text(340, 334, "d₊", TEAL, 15)
    f.text(382, 334, "d₋", ORANGE, 15)
    f.save("mathematical-elasticity", "01_sheared_square.svg")


if __name__ == "__main__":
    analysis_limit()
    probability_grid()
    cooling()
    reparameterization()
    parabola()
    linear_fit()
    odd_and_even_cycles()
    embedded_cube()
    goursat_subdivision()
    binary_entropy()
    oscillator_path()
    heat_modes()
    fourier_projection()
    triangle_hull()
    wave_split()
    refraction_path()
    parity_automaton()
    sheared_square()
