"""Animated figures for the README.

  python make_animations.py      writes ../figures/oscillations.gif and ../figures/matrix_signs.gif

Both use the kernel G(t) = 1/(1+t) (convex, decreasing, G(0) = 1, so theta* = 1/4), two traders
(n = 2) and no risk aversion. Computations are in double precision; the exact statements are in
the paper and verify.py. The two panels of the first animation are the two special inventory
configurations in which a basis vector is the whole strategy: equal inventories (v) and inventories
summing to zero (w). On one fixed schedule the negative trades disappear somewhat before theta*;
theta* is the level that works on every schedule.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "figures")
os.makedirs(OUT, exist_ok=True)

BLUE, ORANGE = "#2a78d6", "#eb6834"          # polarity: with / against the direction of liquidation
INK, MUTED, GRID, PALE = "#222222", "#555555", "#dddddd", "#eef0f3"
plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 10,
    "axes.edgecolor": MUTED, "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.6,
})
THETA_STAR = 0.25


def G(t):
    return 1.0 / (1.0 + t)


def matrix_A(t, c, D):
    """A_c: G(t_j - t_i) above the diagonal, c G(t_i - t_j) below, D on it."""
    d = np.abs(t[:, None] - t[None, :])
    A = np.where(t[None, :] > t[:, None], G(d), c * G(d))
    np.fill_diagonal(A, D)
    return A


def second_difference(t):
    """T: weighted path-graph Laplacian of the grid (paper, eq. (3))."""
    n = len(t)
    T = np.zeros((n, n))
    for i in range(n - 1):
        w = 1.0 / (t[i + 1] - t[i])
        T[i, i] += w
        T[i + 1, i + 1] += w
        T[i, i + 1] -= w
        T[i + 1, i] -= w
    return T


def equilibrium(t, c, D):
    x = np.linalg.solve(matrix_A(t, c, D), np.ones(len(t)))
    return x / x.sum()


def theta_schedule(frames_up=70, hold=25):
    r = np.concatenate([np.linspace(0.0, 1.0, frames_up), np.ones(hold),
                        np.linspace(1.0, 1.25, 12), np.full(hold, 1.25)])
    return r


# --------------------------------------------------------------------------- animation 1
def animate_oscillations():
    t = np.linspace(0.0, 1.0, 21)
    ratios = theta_schedule()
    systems = [(2.0, 1.5, "Equal inventories ($\\boldsymbol{v}$)"),
               (0.0, 0.5, "Opposite inventories ($\\boldsymbol{w}$)")]
    fig, axes = plt.subplots(1, 2, figsize=(8.0, 3.4))
    bars = []
    for ax, (c, base, title) in zip(axes, systems):
        ax.axhline(0, color=MUTED, lw=0.6)
        b = ax.bar(t, np.zeros_like(t), width=0.035, color=BLUE)
        bars.append(b)
        ax.set_ylim(-0.95, 1.0)
        ax.set_xlim(-0.04, 1.04)
        ax.set_title(title, fontsize=10, color=INK, loc="left")
        ax.set_xlabel("time")
        ax.grid(axis="y", color=GRID, lw=0.5)
        ax.set_axisbelow(True)
    axes[0].set_ylabel("share of the position traded")
    label = fig.text(0.5, 0.94, "", ha="center", fontsize=12, color=INK)
    note = fig.text(0.5, 0.015, "", ha="center", fontsize=9.5, color=MUTED)
    fig.legend(handles=[plt.Rectangle((0, 0), 1, 1, color=BLUE), plt.Rectangle((0, 0), 1, 1, color=ORANGE)],
               labels=["trade in the planned direction", "trade against it (a round trip)"],
               loc="upper right", fontsize=8.5, frameon=False, bbox_to_anchor=(0.995, 1.0))
    fig.tight_layout(rect=(0, 0.05, 1, 0.9))

    def frame(i):
        r = ratios[i]
        n_against = 0
        for b, (c, base, _) in zip(bars, systems):
            x = equilibrium(t, c, base + 2 * r * THETA_STAR)
            for rect, xi in zip(b, x):
                rect.set_height(xi)
                rect.set_color(ORANGE if xi < -1e-12 else BLUE)
            n_against += int((x < -1e-12).sum())
        label.set_text(r"transaction cost  $\theta = %.2f\,\theta^*$" % r)
        if n_against > 0:
            note.set_text("%d trades go against the plan" % n_against)
        elif r < 1:
            note.set_text(r"no trade against the plan: this 20-step schedule needs a little less than $\theta^*$")
        else:
            note.set_text(r"from $\theta^* = G(0)/4$ on, no trade goes against the plan on any schedule")
        return []

    anim = FuncAnimation(fig, frame, frames=len(ratios), interval=80)
    anim.save(os.path.join(OUT, "oscillations.gif"), writer=PillowWriter(fps=12), dpi=90)
    plt.close(fig)


# --------------------------------------------------------------------------- animation 2
def animate_matrix():
    t = np.linspace(0.0, 1.0, 8)
    n = len(t)
    T = second_difference(t)
    ratios = theta_schedule(frames_up=60, hold=20)
    fig, axes = plt.subplots(1, 2, figsize=(7.6, 3.9))
    titles = ["$K = T A_c$ for $\\boldsymbol{v}$  ($c=2$)", "$K = T A_c$ for $\\boldsymbol{w}$  ($c=0$)"]
    systems = [(2.0, 1.5), (0.0, 0.5)]
    images = []
    for ax, title in zip(axes, titles):
        img = ax.imshow(np.zeros((n, n, 3)), interpolation="nearest")
        images.append(img)
        ax.set_xticks(range(n))
        ax.set_yticks(range(n))
        ax.set_xticklabels([])
        ax.set_yticklabels([])
        ax.tick_params(length=0)
        for k in range(n + 1):
            ax.axhline(k - 0.5, color="white", lw=2)
            ax.axvline(k - 0.5, color="white", lw=2)
        for s in ax.spines.values():
            s.set_visible(False)
        ax.set_title(title, fontsize=10, color=INK)
    label = fig.text(0.5, 0.93, "", ha="center", fontsize=12, color=INK)
    note = fig.text(0.5, 0.025, "", ha="center", fontsize=9.5, color=MUTED)
    fig.legend(handles=[plt.Rectangle((0, 0), 1, 1, color=BLUE), plt.Rectangle((0, 0), 1, 1, color=ORANGE),
                        plt.Rectangle((0, 0), 1, 1, color="#c9c9c9")],
               labels=["off-diagonal $\\leq 0$ (good)", "off-diagonal $> 0$ (blocks the proof)", "diagonal"],
               loc="lower center", ncol=3, fontsize=8.5, frameon=False, bbox_to_anchor=(0.5, 0.06))
    fig.tight_layout(rect=(0, 0.13, 1, 0.9))

    rgb = lambda h: np.array([int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)])
    cB, cO, cD = rgb(BLUE), rgb(ORANGE), rgb("#c9c9c9")

    def frame(i):
        r = ratios[i]
        bad_total = 0
        for img, (c, base) in zip(images, systems):
            K = T @ matrix_A(t, c, base + 2 * r * THETA_STAR)
            colors = np.empty((n, n, 3))
            for a in range(n):
                for b in range(n):
                    if a == b:
                        colors[a, b] = cD
                    elif K[a, b] > 1e-10:
                        colors[a, b] = cO
                        bad_total += 1
                    else:
                        colors[a, b] = cB
            img.set_data(colors)
        label.set_text(r"transaction cost  $\theta = %.2f\,\theta^*$" % r)
        note.set_text("%d entries with the wrong sign" % bad_total if bad_total else
                      "all off-diagonal entries $\\leq 0$ (guaranteed from $\\theta^*$ on): the vector is a stationary distribution, so it is nonnegative")
        return []

    anim = FuncAnimation(fig, frame, frames=len(ratios), interval=90)
    anim.save(os.path.join(OUT, "matrix_signs.gif"), writer=PillowWriter(fps=11), dpi=90)
    plt.close(fig)


if __name__ == "__main__":
    animate_oscillations()
    animate_matrix()
    print("written: figures/oscillations.gif, figures/matrix_signs.gif")
