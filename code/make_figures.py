"""Figures for the paper.

Figure 1: the equilibrium vectors v and w for G(t) = 1/(1+t) on the equidistant grid of [0, 1]
with 20 steps, at theta = 0, theta*/2 and theta* (exact rational arithmetic, via verify.py).
Figure 2: for G(t) = 1/(1+t) on equidistant grids of [0, 1], the largest theta at which v (resp. w)
still has a negative component. For v it is found by a scan of theta in double precision followed
by bisection in the last bracket; for w it is the exact value (N-1)/(N+1) proved in the paper.

Figure 3: Example 2.9 for every theta, from its exact formulas: which inventory ratios lead to a
buy-back at the second date, and the second trade of the trader with inventory 1 against 9.

Run:  python make_figures.py
Writes ../paper/fig_equilibrium.pdf, fig_threshold.pdf and fig_inventory.pdf, and PNG copies of the
three figures to ../figures/ (the images shown in the README), so that these cannot go stale.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction as F
from verify import equilibrium_vector, power_law

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "paper")
PNG = os.path.join(HERE, "..", "figures")
os.makedirs(PNG, exist_ok=True)
os.makedirs(OUT, exist_ok=True)

# validated categorical slots (blue, orange, aqua) + secondary encoding by marker and dash
COLORS = ["#2a78d6", "#eb6834", "#1baf7a"]
MARKERS = ["o", "s", "^"]
DASHES = ["-", "--", ":"]
INK, MUTED, GRID = "#222222", "#555555", "#dddddd"

plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
    "axes.edgecolor": MUTED, "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.6,
    "xtick.major.width": 0.6, "ytick.major.width": 0.6, "legend.frameon": False,
})

G = power_law(1)            # G(t) = 1/(1+t): convex, decreasing, G(0) = 1, theta* = 1/4
THETA_STAR = F(1, 4)


def figure_equilibrium():
    N, T = 20, F(1)
    t = [T * k / N for k in range(N + 1)]
    thetas = [(F(0), r"$\theta=0$"), (THETA_STAR / 2, r"$\theta=\theta^*/2$"), (THETA_STAR, r"$\theta=\theta^*$")]
    systems = [("v", F(2), F(3, 2), r"(a) $\boldsymbol{v}$ (two traders, equal inventories)"),
               ("w", F(0), F(1, 2), r"(b) $\boldsymbol{w}$ (inventories summing to zero)")]
    fig, axes = plt.subplots(1, 2, figsize=(6.4, 2.6), sharex=True)
    for ax, (name, c, base, title) in zip(axes, systems):
        ax.axhline(0, color=MUTED, lw=0.6, zorder=1)
        for k, (th, lab) in enumerate(thetas):
            x = [float(a) for a in equilibrium_vector(t, G, c, base + 2 * th)]
            ax.plot([float(s) for s in t], x, DASHES[k], color=COLORS[k], lw=1.2,
                    marker=MARKERS[k], ms=3.2, mec="white", mew=0.4, label=lab, zorder=3 + k)
        ax.set_title(title, fontsize=9, color=INK, loc="left")
        ax.set_xlabel("trading time $t_k$")
        ax.grid(axis="y", color=GRID, lw=0.5)
    axes[0].set_ylabel("trade $x_k$ (normalised)")
    axes[0].legend(loc="upper right", fontsize=8, handlelength=2.4)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_equilibrium.pdf"))
    fig.savefig(os.path.join(PNG, "equilibrium.png"), dpi=130)
    plt.close(fig)


def equilibrium_float(N, T, c, D):
    t = np.linspace(0, T, N + 1)
    d = np.abs(t[:, None] - t[None, :])
    Gm = 1 / (1 + d)
    A = np.where(t[None, :] > t[:, None], Gm, c * Gm)   # above diagonal G, below c*G
    np.fill_diagonal(A, D)
    x = np.linalg.solve(A, np.ones(N + 1))
    return x / x.sum()


TOL = 1e-12          # a component counts as negative if it is below -TOL (double precision)


def critical_ratio(N, c, base, T=1.0, points=2041, r_max=1.02):
    """Largest theta/theta* in [0, r_max] at which some component is below -TOL.

    The whole interval is scanned on a uniform grid, so that the result does not rely on the
    set of such theta being an interval; the number of sign changes found in the scan is
    returned as well. The last crossing is then refined by bisection inside its bracket.
    """
    neg = lambda r: equilibrium_float(N, T, c, base + 2 * r * 0.25).min() < -TOL
    rs = np.linspace(0.0, r_max, points)
    flags = np.array([neg(r) for r in rs])
    switches = int(np.abs(np.diff(flags.astype(int))).sum())
    if not flags.any():
        return 0.0, switches
    k = int(np.nonzero(flags)[0][-1])
    lo, hi = rs[k], rs[min(k + 1, points - 1)]
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if neg(mid) else (lo, mid)
    return lo, switches


def figure_threshold():
    Ns = np.array([2, 4, 8, 16, 32, 64, 128, 256])
    h = 1.0 / Ns
    Gh = 1 / (1 + h)
    fig, axes = plt.subplots(1, 2, figsize=(6.4, 2.6), sharey=True)

    # (a) v: scan in double precision, between the two bounds
    ax = axes[0]
    lower_v = np.clip(4 * Gh - 3, 0, None)          # first-step bound: theta < G(h) - 3/4
    res = [critical_ratio(int(N), 2.0, 1.5) for N in Ns]
    crit = np.array([r for r, _ in res])
    print("v: computed levels", np.round(crit, 4), "sign changes in each scan", [k for _, k in res])
    ax.fill_between(Ns, lower_v, 1, color="#2a78d6", alpha=0.10, lw=0, zorder=1)
    ax.axhline(1, color=MUTED, lw=0.8, zorder=2)
    ax.plot(Ns, lower_v, "--", color=MUTED, lw=0.9, zorder=2, label="lower bound (first step)")
    ax.plot(Ns, crit, "-", color=COLORS[0], lw=1.3, marker="o", ms=3.5, mec="white", mew=0.4, zorder=3,
            label="computed level (scan)")
    ax.set_title(r"(a) $\boldsymbol{v}$", fontsize=9, color=INK, loc="left")
    ax.legend(loc="lower right", fontsize=7.5, handlelength=2.4)

    # (b) w: the exact level (N - 1)/(N + 1), which equals the last-step bound 2 G(1/N) - 1
    ax = axes[1]
    exact_w = (Ns - 1) / (Ns + 1)
    assert np.allclose(exact_w, 2 * Gh - 1)
    ax.fill_between(Ns, exact_w, 1, color="#2a78d6", alpha=0.10, lw=0, zorder=1)
    ax.axhline(1, color=MUTED, lw=0.8, zorder=2)
    ax.plot(Ns, exact_w, "-", color=COLORS[0], lw=1.3, marker="o", ms=3.5, mec="white", mew=0.4, zorder=3,
            label=r"exact level $(N-1)/(N+1)$")
    ax.set_title(r"(b) $\boldsymbol{w}$", fontsize=9, color=INK, loc="left")
    ax.legend(loc="lower right", fontsize=7.5, handlelength=2.4)

    for ax in axes:
        ax.set_xscale("log", base=2)
        ax.set_xticks(Ns, [str(n) for n in Ns])
        ax.set_xlabel("number of steps $N$ (grid of $[0,1]$)")
        ax.grid(axis="y", color=GRID, lw=0.5)
        ax.text(Ns[0], 1.04, r"upper bound $\theta^*$", color=INK, fontsize=7.5)
    axes[0].set_ylabel(r"critical level / $\theta^*$")
    axes[0].set_ylim(0, 1.18)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_threshold.pdf"))
    fig.savefig(os.path.join(PNG, "threshold.png"), dpi=130)
    plt.close(fig)


def figure_inventory():
    """Example 2.9 for every theta: grid {0, 1}, G(0) = 1, G(1) = 1/2, n = 2, gamma = 0.

    rho(theta) = 1/(3/2 + 4 theta) is the smallest ratio X_i / Xbar for which trader i does not buy
    back at the second date; for inventories (1, 9) the second trade of the first trader is
    (1/2 + 2 theta)(4 theta - 7/2) / ((3/2 + 4 theta)(1/2 + 4 theta)). Both are exact formulas.
    """
    th = np.linspace(0.0, 1.5, 601)
    rho = 1 / (1.5 + 4 * th)
    second = (0.5 + 2 * th) * (4 * th - 3.5) / ((1.5 + 4 * th) * (0.5 + 4 * th))
    fig, axes = plt.subplots(1, 2, figsize=(6.4, 2.7))

    ax = axes[0]
    ax.fill_between(th, 0, rho, color=COLORS[1], alpha=0.14, lw=0, zorder=1)
    ax.fill_between(th, rho, 1, color=COLORS[0], alpha=0.10, lw=0, zorder=1)
    ax.plot(th, rho, "-", color=INK, lw=1.2, zorder=3)
    ax.axvline(0.25, color=MUTED, lw=0.7, ls=(0, (2, 2)), zorder=2)
    ax.plot([0.875], [0.2], "o", color=INK, ms=4, zorder=4)
    ax.annotate(r"inventories $(1,9)$: $\theta=7/8$", xy=(0.875, 0.2), xytext=(0.62, 0.42), fontsize=7.5, color=INK,
                arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.6))
    ax.text(0.06, 0.08, "buys back at\nthe second date", fontsize=7.5, color=INK, va="bottom")
    ax.text(0.62, 0.72, "nonnegative trades\nat both dates", fontsize=7.5, color=INK)
    ax.text(0.27, 0.93, r"$\theta^*$", fontsize=8, color=MUTED, va="top")
    ax.text(1.02, 0.06, r"$\rho(\theta)$", fontsize=8, color=INK)
    ax.set_xlim(0, 1.5)
    ax.set_ylim(0, 1)
    ax.set_xlabel(r"transaction cost $\theta$")
    ax.set_ylabel(r"inventory ratio $X_i/\bar X$")
    ax.set_title("(a) who buys back", fontsize=9, color=INK, loc="left")

    ax = axes[1]
    ax.axhline(0, color=MUTED, lw=0.6, zorder=1)
    ax.axvline(0.25, color=MUTED, lw=0.7, ls=(0, (2, 2)), zorder=2)
    ax.axvline(0.875, color=MUTED, lw=0.7, ls=(0, (2, 2)), zorder=2)
    ax.plot(th, second, "-", color=COLORS[0], lw=1.3, zorder=3)
    ax.fill_between(th, second, 0, where=second < 0, color=COLORS[1], alpha=0.14, lw=0, zorder=1)
    ax.text(0.27, 0.27, r"$\theta^*=1/4$", fontsize=8, color=MUTED, va="top")
    ax.text(0.895, 0.27, r"$7/8$", fontsize=8, color=MUTED, va="top")
    ax.text(0.33, -0.55, "purchase", fontsize=7.5, color=INK)
    ax.set_xlim(0, 1.5)
    ax.set_xlabel(r"transaction cost $\theta$")
    ax.set_ylabel("second trade of trader 1")
    ax.set_title(r"(b) inventories $(1,9)$", fontsize=9, color=INK, loc="left")
    for ax in axes:
        ax.grid(axis="y", color=GRID, lw=0.5)
        ax.set_axisbelow(True)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_inventory.pdf"))
    fig.savefig(os.path.join(PNG, "inventory.png"), dpi=130)
    plt.close(fig)


if __name__ == "__main__":
    figure_equilibrium()
    figure_threshold()
    figure_inventory()
    print("written: fig_equilibrium.pdf, fig_threshold.pdf, fig_inventory.pdf and PNG copies in ../figures")
