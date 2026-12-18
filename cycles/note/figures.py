"""Draw the two figures in period.tex with Python 3 and ReportLab."""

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
        label(c, x, 11, f"v = {v}", 9, SLATE, "Times-Italic")
    a, b = axis(n + 3*step) + 20, axis(2*n) - 20
    line(c, a, 34, a, 39, RUST)
    line(c, a, 39, b, 39, RUST)
    line(c, b, 34, b, 39, RUST)
    label(c, (a+b)/2, 44, "No possible length in this open interval", 9.5, RUST)
    line(c, axis(2*n), y-4, axis(2*n), y+4, INK, 1.2)
    label(c, axis(2*n), 39, f"{2*n/10**15:.3f}", 10, INK)
    label(c, axis(2*n), 11, "2N", 10, INK, "Times-Italic")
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
        label(c, x(arrival), 23, "arrival at time i", 9, BLUE)
        label(c, x(112), 5, "A cheaper route to the same point" if not after
              else "A new contact further along the orbit", 9, INK)
    c.save()


if __name__ == "__main__":
    periods()
    histories()
