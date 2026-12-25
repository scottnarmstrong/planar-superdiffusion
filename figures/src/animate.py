"""The animation at the top of the README: the same noise, three roughness exponents, one particle in each stream."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image, ImageDraw
from landscape import draw
from stream import sample, spline, walk

n, W, frames = 768, 420, 110
SS = 2  # supersampling of the path
back, paths = [], []
for g in (0.3, 0.6, 0.9):
    f = sample(n, g, 5)
    v = np.abs(f - np.roll(f, 1, 0)).max()
    out = walk(spline(f), 0.002 * v, 0.2 / v, [[n / 2, n / 2]], 4000, 20, seed=3)[0]
    far = np.nonzero((out.min(1) < 2) | (out.max(1) > n - 2))[0]
    out = out[: far[0]] if len(far) else out
    fig = plt.figure(figsize=(W / 50, W / 50), dpi=50 * SS)
    draw(fig.add_axes([0, 0, 1, 1]), f, levels=15, lw=0.7)
    fig.canvas.draw()
    back.append(Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3]))
    plt.close(fig)
    paths.append(np.column_stack([out[:, 0], n - out[:, 1]]) * W * SS / n)
GAP, TOP = 8, 34
font = matplotlib.font_manager.FontProperties(fname=matplotlib.font_manager.findfont("DejaVu Sans"))
from PIL import ImageFont
F = ImageFont.truetype(font.get_file(), 19)
ims = []
longest = max(map(len, paths))
for k in list(range(1, frames + 1)) + [frames] * 14:
    im = Image.new("RGB", (3 * W + 2 * GAP, W + TOP), "white")
    d0 = ImageDraw.Draw(im)
    for i, (b, p) in enumerate(zip(back, paths)):
        a = b.copy()
        d = ImageDraw.Draw(a)
        m = max(2, min(len(p), int(longest * (k / frames))))
        q = [tuple(x) for x in p[:m]]
        d.line(q, fill="#c2410c", width=5, joint="curve")
        x, y = q[0]
        d.ellipse([x - 6, y - 6, x + 6, y + 6], fill="#191919")
        x, y = q[-1]
        d.ellipse([x - 12, y - 12, x + 12, y + 12], fill="#ffffff")
        d.ellipse([x - 9, y - 9, x + 9, y + 9], fill="#c2410c")
        im.paste(a.resize((W, W), Image.LANCZOS), (i * (W + GAP), TOP))
        t = "γ = %.1f" % (0.3, 0.6, 0.9)[i]
        d0.text((i * (W + GAP) + W / 2, 15), t, fill="#191919", font=F, anchor="mm")
    ims.append(im)
pal = ims[-1].quantize(64, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
q = [im.quantize(palette=pal, dither=Image.Dither.NONE) for im in ims]
q[0].save(sys.argv[1], save_all=True, append_images=q[1:], duration=60, loop=0, optimize=False, disposal=1)
