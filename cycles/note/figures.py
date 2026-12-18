"""Draw the two figures in period.tex with Python 3 and ReportLab."""

import csv
from math import atan2, cos, sin
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


INK = "#182E3B"
BLUE = "#184360"
RUST = "#A23D18"
SLATE = "#4E636D"
RULE = "#ADC0C7"
WIDTH = 460


def page(name, height):
    c = Canvas(str(Path(__file__).with_name(name + ".pdf")),
               pagesize=(WIDTH, height), invariant=True, pageCompression=1)
    c.setTitle(name.title())
    c.setAuthor("Rahil Banthia")
    c.setLineCap(1)
    c.setLineJoin(1)
    return c


def label(c, x, y, text, size=9, color=INK, font="Helvetica"):
    c.setFillColor(HexColor(color))
    c.setFont(font, size)
    c.drawCentredString(x, y, text)


def line(c, x, y, a, b, color=RULE, weight=0.75):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(weight)
    c.line(x, y, a, b)


def dot(c, x, y, color=BLUE, r=3.2):
    c.setFillColor(HexColor(color))
    c.circle(x, y, r, fill=1, stroke=0)


def arrow(c, x, y, a, b, color=BLUE):
    theta = atan2(b-y, a-x)
    line(c, x, y, a, b, color, 1.15)
    for shift in (-0.51, 0.51):
        line(c, a, b, a-4*cos(theta+shift), b-4*sin(theta+shift), color, 1.15)


def periods():
    c = page("periods", 67)
    n = 11_115_567_857_750_527
    step = 1_250_127_478_260_940

    def axis(t):
        return 24 + 411 * (t-n) / n

    y = 28
    line(c, 3, y, 448, y, SLATE, 1)
    arrow(c, 441, y, 455, y, SLATE)
    for v in range(4):
        t = n + step*v
        x = axis(t)
        dot(c, x, y)
        label(c, x, 39, f"{t/10**15:.3f}", 10, BLUE, "Helvetica-Bold")
        if v == 0:
            label(c, x, 10, "Minimum", 9, SLATE)
    a, b = axis(n + 3*step) + 20, axis(2*n) - 20
    line(c, a, 34, a, 39, RUST)
    line(c, a, 39, b, 39, RUST)
    line(c, b, 34, b, 39, RUST)
    label(c, (a+b)/2, 44, "No possible length between these marks", 9.5, RUST)
    line(c, axis(2*n), y-4, axis(2*n), y+4, INK, 1.2)
    label(c, axis(2*n), 39, f"{2*n/10**15:.3f}", 10, INK)
    label(c, axis(2*n), 11, "Cutoff", 9, SLATE)
    label(c, 93, 55, "Ordinary steps in quadrillions", 9, SLATE)
    c.save()


def histories():
    c = page("histories", 102)
    line(c, 230, 5, 230, 97)
    for offset, title, after in [(0, "Meeting before arrival", False),
                                 (232, "Meeting after arrival", True)]:
        def x(t):
            return offset+t

        label(c, x(112), 89, title, 10, BLUE, "Helvetica-Bold")
        merge, arrival = (154, 88) if after else (98, 168)
        left, right = sorted((arrival, merge))
        y = 39
        arrow(c, x(18), y, x(left-5), y)
        arrow(c, x(left+4), y, x(right-5), y)
        arrow(c, x(right+4), y, x(214), y)
        arrow(c, x(merge-47), 72, x(merge-4), y+3, RUST)
        dot(c, x(14), y)
        dot(c, x(merge-50), 74, RUST)
        dot(c, x(arrival), y)
        dot(c, x(merge), y, RUST, 2.8)
        label(c, x(14), 49, "z", 12, BLUE, "Times-Italic")
        label(c, x(merge-60), 71, "y", 12, RUST, "Times-Italic")
        label(c, x(merge+5), 51, "meeting", 9, RUST)
        label(c, x(arrival)-2, 23, "arrival at time", 9, BLUE)
        label(c, x(arrival)+28, 23, "i", 10, BLUE, "Times-Italic")
        label(c, x(112), 5, "A cheaper route to the same point" if not after
              else "A new contact further along the orbit", 9, INK)
    c.save()


def candidates():
    """One dot per length. Horizontal position uses the exact ordinary period."""
    with Path(__file__).resolve().parents[1].joinpath("lengths.csv").open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == 447
    c = page("candidates", 160)
    def x(t):
        return 43 + t * 2
    def y(row):
        return 133 - (row - 1) * 6.3

    for tick in range(0, 201, 25):
        line(c, x(tick), 26, x(tick), 139, "#D9E1E4", 0.5)
        label(c, x(tick), 14, str(tick), 8, SLATE)
    label(c, 243, 2, "Ordinary steps in quadrillions", 9, SLATE)
    for row in (1, 5, 9, 13, 17):
        label(c, 18, y(row)-2.6, "N" if row == 1 else str(row)+"N", 9, BLUE, "Times-Italic")
        line(c, 32, y(row), 36, y(row), SLATE, 0.65)
    for r in data:
        t = int(r["ordinary_steps"]) / 10**15
        row = int(r["u"])
        dot(c, x(t), y(row), RUST if row == 1 else BLUE, 1.05 if row == 1 else 0.9)
    line(c, 78, 134, 92, 145, RUST)
    line(c, 92, 145, 101, 145, RUST)
    label(c, 176, 142, "Four lengths strictly below twice N", 9, RUST)
    c.save()


if __name__ == "__main__":
    candidates()
    periods()
    histories()
