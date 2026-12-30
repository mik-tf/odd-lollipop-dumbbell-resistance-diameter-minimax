"""Generate publication figures for odd-cycle lollipop and dumbbell resistance diameter minimax.
Pure NumPy + Matplotlib (zero SciPy), clean Okabe-Ito palette, zero collisions.
"""
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def resistance_diam(n, edges, c):
    L = np.zeros((n, n), dtype=np.float64)
    for (u, v), ce in zip(edges, c):
        L[u, u] += ce
        L[v, v] += ce
        L[u, v] -= ce
        L[v, u] -= ce
    J = np.ones((n, n), dtype=np.float64) / n
    Lp = np.linalg.inv(L + J) - J
    d = np.diag(Lp)
    R = d[:, None] + d[None, :] - 2.0 * Lp
    return float(np.max(R))


def fig1_odd_lollipop_surd(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), gridspec_kw={"width_ratios": [1.0, 1.15]})

    # Left panel: Schematic of C_5 + P_2 optimal surd allocation
    ax1.set_xlim(-2.78, 2.85)
    ax1.set_ylim(-1.45, 1.45)
    ax1.axis("off")

    # Cycle C_5 vertices: joint at right, symmetric arms to far edge (w1, w2)
    R_c = 0.85
    cx, cy = -0.35, 0.0
    pos = {}
    for idx, ang in enumerate([0.0, 2*np.pi/5, 4*np.pi/5, 6*np.pi/5, 8*np.pi/5]):
        pos[idx] = (cx + R_c * np.cos(ang), cy + R_c * np.sin(ang))
    # Stem vertices 5, 6 extending right from vertex 0
    pos[5] = (1.45, 0.0)
    pos[6] = (2.40, 0.0)

    # Draw edges: arm edges (blue), far edge 2-3 (vermilion), stem edges (teal)
    arm_edges = [(0, 1), (1, 2), (0, 4), (4, 3)]
    for u, v in arm_edges:
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color="#0072B2", lw=2.8, zorder=1)
    # Far edge (2, 3)
    ax1.plot([pos[2][0], pos[3][0]], [pos[2][1], pos[3][1]], color="#D55E00", lw=3.6, zorder=2)
    # Stem edges (0, 5), (5, 6)
    for u, v in [(0, 5), (5, 6)]:
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color="#009E73", lw=2.8, zorder=1)

    # Nodes
    for idx, (x, y) in pos.items():
        fc = "#D55E00" if idx in (2, 3) else ("#009E73" if idx == 6 else ("#222222" if idx == 0 else "#0072B2"))
        ax1.scatter([x], [y], s=140, color=fc, edgecolors="white", linewidths=1.5, zorder=3)

    # Node labels (positioned cleanly in open space)
    ax1.text(pos[0][0] + 0.14, pos[0][1] + 0.18, r"$v_0$ (joint)", fontsize=9.5, ha="left", va="bottom")
    ax1.text(pos[2][0] - 0.06, pos[2][1] + 0.14, r"$w_1$", fontsize=10, ha="right", va="bottom", color="#D55E00", fontweight="bold")
    ax1.text(pos[3][0] - 0.06, pos[3][1] - 0.14, r"$w_2$", fontsize=10, ha="right", va="top", color="#D55E00", fontweight="bold")
    ax1.text(pos[6][0], pos[6][1] + 0.18, r"$u_0$ (tip)", fontsize=9.5, ha="center", va="bottom", color="#009E73", fontweight="bold")

    # Edge weight callouts in open whitespace
    ax1.text(0.05, 0.98, r"arm edges ($2m$): $c_{\mathrm{arm}} = \frac{m}{d(r+h)}$", fontsize=9.5,
             ha="center", va="bottom", color="#0072B2")
    far_box = FancyBboxPatch((-2.56, -0.25), 1.30, 0.50,
                             boxstyle="round,pad=0.05,rounding_size=0.07",
                             fc="#FFF5EE", ec="#D55E00", lw=1.0, zorder=2)
    ax1.add_patch(far_box)
    ax1.text(-1.91, 0.14, "far edge:", fontsize=9.0, ha="center", va="center", color="#D55E00", zorder=3)
    ax1.text(-1.91, -0.08, r"$c_{\mathrm{far}} = \frac{z}{d(r+h)} > 0$",
             fontsize=9.0, ha="center", va="center", color="#D55E00", zorder=3)
    ax1.annotate("", xy=(pos[2][0] - 0.015, 0.0), xytext=(-1.21, 0.0),
                 arrowprops=dict(arrowstyle="-|>", color="#D55E00", lw=1.3, shrinkA=0, shrinkB=0))
    ax1.text(1.45, -0.26, r"stem ($r$ edges): $c_{\mathrm{stem}} = \frac{1}{r+h}$",
             fontsize=9.5, ha="center", va="top", color="#009E73")
    ax1.text(0.35, -1.25, r"$C_5 + P_2$: $d=\sqrt{15},\ h=\frac{1+\sqrt{15}}{2},\ z=\frac{\sqrt{15}-1}{2}$",
             fontsize=9.2, ha="center", va="center", color="#333333")
    ax1.set_title("(a) Optimal surd allocation on $C_5 + P_2$", fontsize=10.5, pad=8)

    # Right panel: Normalized cycle minimax factor Phi_m(z) / h_odd(m)^2 vs z
    z_grid = np.linspace(0.03, 3.6, 500)
    styles = [
        (1, "#0072B2", "-", r"$m=1$ ($C_3$, $z_*=(\sqrt{3}-1)/2$)"),
        (2, "#D55E00", "--", r"$m=2$ ($C_5$, $z_*=(\sqrt{15}-1)/2$)"),
        (3, "#009E73", "-.", r"$m=3$ ($C_7$, $z_*=(\sqrt{35}-1)/2$)"),
    ]
    for m, col, ls, label in styles:
        d = math.sqrt(4 * m * m - 1)
        h = 0.5 * (1.0 + d)
        z_star = 0.5 * (d - 1.0)
        ratio = ((2 * m * m + z_grid) * (1.0 + z_grid) / (1.0 + 2.0 * z_grid)) / (h * h)
        ax2.plot(z_grid, ratio, color=col, ls=ls, lw=2.2, label=label)
        ax2.scatter([z_star], [1.0], color=col, s=55, zorder=4, edgecolors="white", linewidths=1.0)

    ax2.axhline(1.0, color="#666666", ls=":", lw=1.2)
    ax2.set_xlim(0.0, 3.6)
    ax2.set_ylim(0.95, 2.05)
    ax2.set_xlabel(r"Far-edge conductance ratio $z = c_{\mathrm{far}} A$", fontsize=10)
    ax2.set_ylabel(r"Normalized cycle block cost $\Phi_m(z) / h_{\mathrm{odd}}(m)^2$", fontsize=10)
    ax2.set_title("(b) Exact strict convexity in $z > 0$", fontsize=10.5, pad=8)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=8.5)
    ax2.grid(True, alpha=0.22, lw=0.7)

    fig.tight_layout(pad=1.4)
    fig.savefig(out_path, dpi=240, bbox_inches="tight")
    plt.close(fig)


def fig2_regime_comparison(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Left panel: Comparison of minimax diameter vs tree limit, half-perimeter, and uniform on C_{2m+1}+P_1
    ms = np.arange(1, 9)
    r_opt = []
    r_half = []
    r_tree = []
    r_unif = []
    for m in ms:
        L = 2 * int(m) + 1
        d = math.sqrt(4 * m * m - 1)
        h = 0.5 * (1.0 + d)
        r_opt.append((1.0 + h) ** 2)
        r_half.append((1.0 + m + 0.5) ** 2)
        r_tree.append(2.0 * (1.0 + 2.0 * m * m))  # since r=1 < sqrt(2)*m
        edges = [(i, (i + 1) % L) for i in range(L)] + [(0, L)]
        r_unif.append(resistance_diam(L + 1, edges, [1.0 / len(edges)] * len(edges)))

    r_opt = np.array(r_opt)
    r_half = np.array(r_half)
    r_tree = np.array(r_tree)
    r_unif = np.array(r_unif)

    ax1.plot(ms, r_unif / r_opt, color="#CC79A7", marker="^", lw=2.0, ls="-.", label="Uniform conductance $1/|E|$")
    ax1.plot(ms, r_tree / r_opt, color="#D55E00", marker="s", lw=2.2, ls="--", label="Zero-far-edge tree ($c_{\\mathrm{far}}=0$)")
    ax1.plot(ms, r_half / r_opt, color="#009E73", marker="d", lw=2.0, ls=":", label="Half-perimeter $(r+m+1/2)^2$")
    ax1.axhline(1.0, color="#0072B2", lw=2.2, ls="-", label="Exact minimax $(r+h_{\\mathrm{odd}}(m))^2$")

    ax1.set_xlim(0.8, 8.2)
    ax1.set_ylim(0.92, 3.25)
    ax1.set_xticks(ms)
    ax1.set_xlabel(r"Odd cycle parameter $m$ in $C_{2m+1}+P_1$", fontsize=10)
    ax1.set_ylabel(r"Diameter ratio $\mathrm{diam}_R / \mathrm{diam}_R^*$", fontsize=10)
    ax1.set_title("(a) Suboptimality of naive allocations ($r=1$)", fontsize=10.5, pad=8)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=8.2)
    ax1.grid(True, alpha=0.22, lw=0.7)

    # Right panel: Even-cycle flat plateau (C_4+P_1) vs odd-cycle strict bowl (C_3+P_1)
    # Parameterize arm-1 vs arm-2 ratio alpha1 in (0.15, 1.85), alpha2 = 2 - alpha1, normalized by OPT
    alphas = np.linspace(0.25, 1.75, 300)
    # C_4+P_1: S=3, c_stem=1/3, c_arm1 = alpha1/6, c_arm2 = (2-alpha1)/6
    edges_c4 = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)]
    c4_ratios = []
    for a1 in alphas:
        a2 = 2.0 - a1
        c = [a1 / 6.0, a1 / 6.0, a2 / 6.0, a2 / 6.0, 1.0 / 3.0]
        c4_ratios.append(resistance_diam(5, edges_c4, c) / 9.0)

    # C_3+P_1: arm1 conductance is alpha1 * m / A, arm2 is (2 - alpha1) * m / A
    d3 = math.sqrt(3.0)
    h3 = 0.5 * (1.0 + d3)
    z3 = 0.5 * (d3 - 1.0)
    S3 = 1.0 + h3
    A3 = d3 * S3
    edges_c3 = [(0, 1), (1, 2), (2, 0), (0, 3)]
    c3_ratios = []
    for a1 in alphas:
        a2 = 2.0 - a1
        c = [a1 / A3, z3 / A3, a2 / A3, 1.0 / S3]
        c3_ratios.append(resistance_diam(4, edges_c3, c) / (S3 * S3))

    ax2.fill_between([2.0 / 3.0, 4.0 / 3.0], 0.95, 1.58, color="#009E73", alpha=0.14,
                     label=r"$C_4+P_1$ optimal plateau $[2/3, 4/3]$")
    ax2.plot(alphas, c4_ratios, color="#009E73", lw=2.3, ls="-", label=r"$C_4 + P_1$ (even cycle)")
    ax2.plot(alphas, c3_ratios, color="#D55E00", lw=2.2, ls="--", label=r"$C_3 + P_1$ (odd cycle)")
    ax2.scatter([1.0], [1.0], color="#222222", s=50, zorder=5)

    ax2.set_xlim(0.22, 1.78)
    ax2.set_ylim(0.95, 2.42)
    ax2.set_xlabel(r"Arm asymmetry parameter $\alpha_1$ ($\alpha_2 = 2 - \alpha_1$)", fontsize=10)
    ax2.set_ylabel(r"Normalized diameter $\mathrm{diam}_R / \mathrm{diam}_R^*$", fontsize=10)
    ax2.set_title("(b) Strict uniqueness (odd) vs. arm plateau (even)", fontsize=10.5, pad=8)
    ax2.legend(loc="upper center", frameon=True, framealpha=0.95, fontsize=8.2)
    ax2.grid(True, alpha=0.22, lw=0.7)

    fig.tight_layout(pad=1.4)
    fig.savefig(out_path, dpi=240, bbox_inches="tight")
    plt.close(fig)


def main():
    os.makedirs(os.path.join(os.path.dirname(__file__), "..", "figures"), exist_ok=True)
    fig_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "figures"))
    fig1_odd_lollipop_surd(os.path.join(fig_dir, "fig1_odd_lollipop_surd.png"))
    fig2_regime_comparison(os.path.join(fig_dir, "fig2_regime_comparison.png"))
    print("Generated figures in", fig_dir)


if __name__ == "__main__":
    main()
