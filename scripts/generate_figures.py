"""
Publication-Grade 300-DPI STIX Figures Generator (Layer 4)
==========================================================
Generates 3 dual-panel figures (PDF + PNG at 300 DPI) for Discovery Cycle #25:
  - fig1_gr3_phase_transition_schur.(pdf|png)
  - fig2_divergent_non_hadamard_exterior.(pdf|png)
  - fig3_d4_24cell_and_grover_weighing.(pdf|png)
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "axes.linewidth": 0.9,
    "axes.edgecolor": "#333333",
    "xtick.direction": "in",
    "ytick.direction": "in",
    "xtick.major.size": 4.0,
    "ytick.major.size": 4.0,
    "legend.frameon": True,
    "legend.framealpha": 0.94,
    "legend.edgecolor": "#CCCCCC",
    "figure.dpi": 300,
})


def make_fig1() -> None:
    """
    Fig. 1: (a) Gr(3, R^m) spherical 5-design phase transition (m^3 * min ||u1^u2^u3||_4^4 vs m=3..15);
            (b) Schur-Welch stability funnel on H_4(R^3) (Phi(M_4) vs ||H_4||_F^2).
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), gridspec_kw={"wspace": 0.28})

    # --- Panel (a): Gr(3, R^m) exact & numerical scaled minima m^3 * min ||u1^u2^u3||_4^4 ---
    C3 = 324.0 / 25.0  # 12.96
    m_hodge = [3, 4, 5]
    y_hodge = [27.0, 16.0, 15.0]  # Exact Hodge duals: 1*27, (1/4)*64, (3/25)*125
    m_obstr = [7, 8]
    y_obstr = [12.97323867, 13.03306303]  # Non-equinorm obstructed minima (no 14/16-pt 5-design on S^2)
    m_design = [6, 9, 10, 12, 15]
    y_design = [C3] * len(m_design)

    ax1.axhline(C3, color="#1B6CA8", linestyle="--", linewidth=1.6, zorder=1,
                label=r"Universal floor $C_3 = 324/25 = 12.96$ (Thm. 3.3)")
    ax1.scatter(m_hodge, y_hodge, s=78, marker="s", color="#C0392B", edgecolor="black", linewidth=0.7, zorder=4,
                label=r"Exact Hodge duals $m \in \{3,4,5\}$ ($< \mathrm{DGS}=6$)")
    ax1.scatter(m_obstr, y_obstr, s=86, marker="^", color="#E67E22", edgecolor="black", linewidth=0.7, zorder=4,
                label=r"Non-equinorm gaps: $m=7$ (proved), $m=8$ (num.)")
    ax1.scatter(m_design, y_design, s=84, marker="o", color="#1E8449", edgecolor="black", linewidth=0.7, zorder=5,
                label=r"Exact $S^2$ spherical 5-designs ($m=6,9,10,12,15$)")

    # Annotations (carefully offset to guarantee zero overlap)
    ax1.annotate(r"Octahedron ($27$)", xy=(3, 27), xytext=(3.6, 26.2), fontsize=8.3,
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.8))
    ax1.annotate(r"Cube ($16$)", xy=(4, 16), xytext=(4.45, 17.8), fontsize=8.3,
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.8))
    ax1.annotate(r"Pentagon$^\perp$ ($15$)", xy=(5, 15), xytext=(5.55, 16.0), fontsize=8.3,
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.8))
    ax1.annotate(r"Icosahedron", xy=(6, 12.96), xytext=(5.2, 11.15), fontsize=8.1, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))
    ax1.annotate(r"Dodecahedron", xy=(10, 12.96), xytext=(9.3, 11.15), fontsize=8.1, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))
    ax1.annotate(r"Icosidodec.", xy=(15, 12.96), xytext=(12.6, 11.15), fontsize=8.1, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))

    # Inset zooming on m=6..10 to show the strict arithmetic-geometric obstruction at m=7,8
    ins = ax1.inset_axes([0.48, 0.36, 0.48, 0.33])
    ins.axhline(C3, color="#1B6CA8", linestyle="--", lw=1.1)
    ins.scatter([6, 9, 10], [C3, C3, C3], s=38, color="#1E8449", edgecolor="black", lw=0.5, zorder=4)
    ins.scatter([7, 8], y_obstr, s=44, marker="^", color="#E67E22", edgecolor="black", lw=0.5, zorder=4)
    ins.set_xlim(5.6, 10.4)
    ins.set_ylim(12.948, 13.050)
    ins.set_xticks([6, 7, 8, 9, 10])
    ins.set_yticks([12.96, 13.00, 13.04])
    ins.tick_params(labelsize=7.2)
    ins.set_title(r"Zoom: strict gap at $m=7,8$", fontsize=7.6, pad=2)
    ins.grid(True, alpha=0.25, linestyle=":")

    ax1.set_xlim(2.5, 15.6)
    ax1.set_ylim(10.4, 28.5)
    ax1.set_xticks(range(3, 16))
    ax1.set_xlabel(r"Ambient dimension $m$", fontsize=10.5)
    ax1.set_ylabel(r"Scaled minimum $m^3 \min_{U \in \mathrm{Gr}(3,\mathbb{R}^m)} \|u_1 \wedge u_2 \wedge u_3\|_4^4$", fontsize=9.8)
    ax1.set_title(r"(a) Arithmetic-geometric phase transition on $\mathrm{Gr}(3,\mathbb{R}^m)$", fontsize=10.5, pad=8)
    ax1.grid(True, alpha=0.25, linestyle=":")
    ax1.legend(loc="upper right", fontsize=7.5)

    # --- Panel (b): Schur-Welch stability funnel on H_4(R^3) ---
    r2 = np.linspace(0.0, 54.0 / 5.0, 300)  # ||H_4||_F^2 in [0, 54/5 = 10.8]
    phi0 = 1944.0 / 25.0  # 77.76
    c2 = 27.0 / 5.0       # 5.40
    schur_lower = phi0 + c2 * r2 - np.sqrt(572.0 / 245.0) * (r2 ** 1.5)
    sharp_lower = phi0 + c2 * r2 - np.sqrt(8.0 / 15.0) * (r2 ** 1.5)
    sharp_upper = phi0 + c2 * r2 + np.sqrt(8.0 / 15.0) * (r2 ** 1.5)
    quad_line = phi0 + c2 * r2

    ax2.fill_between(r2, sharp_lower, sharp_upper, color="#AED6F1", alpha=0.45,
                     label=r"Exact cubic envelope $\pm \sqrt{8/15}\,\|H_4\|_F^3$ (Prop. 3.4)")
    ax2.plot(r2, quad_line, color="#5D6D7E", linestyle=":", lw=1.2,
             label=r"Quadratic core $\frac{1944}{25} + \frac{27}{5}\|H_4\|_F^2$")
    ax2.plot(r2, sharp_lower, color="#1B6CA8", lw=1.8,
             label=r"Octahedral/cubic ray bound ($\geq \frac{1944}{25} + 3\|H_4\|_F^2$)")
    ax2.plot(r2, schur_lower, color="#C0392B", linestyle="--", lw=1.8,
             label=r"Schur-Welch lower bound ($\sqrt{1144/1323} < 1$, Thm. 3.3)")
    ax2.axhline(phi0, color="#1E8449", linestyle="-.", lw=1.2, alpha=0.85)
    ax2.axvline(10.8, color="#7F8C8D", linestyle=":", lw=1.1)

    # Mark exact polytopes: 4-designs (0, 77.76), Cube (4.8, 96), Octahedron (10.8, 162)
    ax2.scatter([0.0], [phi0], s=82, color="#1E8449", edgecolor="black", lw=0.7, zorder=5)
    ax2.scatter([4.8], [96.0], s=82, marker="s", color="#8E44AD", edgecolor="black", lw=0.7, zorder=5)
    ax2.scatter([10.8], [162.0], s=82, marker="D", color="#C0392B", edgecolor="black", lw=0.7, zorder=5)

    ax2.annotate(r"4-designs ($0, 77.76$)", xy=(0.0, phi0), xytext=(0.9, 64.5), fontsize=8.2, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))
    ax2.annotate(r"Cube ($\frac{24}{5}, 96$)", xy=(4.8, 96.0), xytext=(5.5, 81.5), fontsize=8.2, color="#6C3483",
                 arrowprops=dict(arrowstyle="->", color="#8E44AD", lw=0.8))
    ax2.annotate(r"Octahedron ($\frac{54}{5}, 162$)", xy=(10.8, 162.0), xytext=(6.2, 131.0), fontsize=8.2, color="#922B21",
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.8))
    ax2.text(10.52, 95.0, r"Welch ceiling $\|H_4\|_F^2 \leq \frac{54}{5}$", rotation=90,
             fontsize=7.8, color="#555555", ha="right", va="center")

    ax2.set_xlim(-0.35, 11.45)
    ax2.set_ylim(58.0, 172.0)
    ax2.set_xlabel(r"Harmonic deviation $\|H_4\|_F^2$ on $\mathcal{H}_4(\mathbb{R}^3)$", fontsize=10.5)
    ax2.set_ylabel(r"Cubic functional $\Phi(M_4) = 729 \mathbb{E}_{\mu^{\otimes 3}}[\det^4]$", fontsize=10.0)
    ax2.set_title(r"(b) Unconditional Schur-Welch stability funnel on $S^2$", fontsize=10.5, pad=8)
    ax2.grid(True, alpha=0.25, linestyle=":")
    ax2.legend(loc="upper left", fontsize=7.4)

    for ext in ("pdf", "png"):
        fig.savefig(OUT_DIR / f"fig1_gr3_phase_transition_schur.{ext}", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """
    Fig. 2: (a) Divergent Theta(k^2) non-Hadamard ceilings C_k / k! on Lambda^k(O(m)) for k=1..10;
            (b) Lambda^3(O(m)) universal floor vs Hadamard Lambda^3(H_m/sqrt(m)) and Grover Lambda^3(G_m).
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), gridspec_kw={"wspace": 0.28})

    # --- Panel (a): Divergent asymptote C_k / k! vs k ---
    ks = np.arange(1, 11)
    ck_over_kfact = np.array([
        (k + 1) * (k + 2) / (2.0 * ((1.0 + 2.0 / k) ** k)) for k in ks
    ])
    asymp_quad = (ks + 1) * (ks + 2) / (2.0 * math.e ** 2)

    ax1.axhline(1.0, color="#7F8C8D", linestyle=":", lw=1.4, label=r"Unconstrained $\mathrm{O}(N)$ Hadamard floor $= 1$")
    ax1.plot(ks, asymp_quad, color="#1B6CA8", linestyle="--", lw=1.6,
             label=r"Asymptotic parabola $\frac{(k+1)(k+2)}{2e^2} \sim \Theta(k^2)$")
    ax1.plot(ks, ck_over_kfact, color="#C0392B", marker="o", markersize=6.5, lw=2.0,
             label=r"Exact design ceiling $C_k / k!$ (Thm. 4.1)")

    # Highlight unconditional k=1,2,3 + D4 k=4
    ax1.scatter([2, 3], [ck_over_kfact[1], ck_over_kfact[2]], s=95, color="#1E8449", edgecolor="black", lw=0.8, zorder=5)
    ax1.annotate(r"$k=2: \frac{3}{2}$", xy=(2, 1.5), xytext=(1.4, 2.75), fontsize=8.4, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))
    ax1.annotate(r"$k=3: \frac{54}{25} = 2.16$", xy=(3, 2.16), xytext=(2.8, 3.85), fontsize=8.4, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))
    ax1.annotate(r"$k=4: \frac{80}{27} \approx 2.96$ ($D_4$)", xy=(4, 80.0 / 27.0), xytext=(4.4, 1.85), fontsize=8.2, color="#922B21",
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.8))
    ax1.annotate(r"$k=10: 10.66$", xy=(10, ck_over_kfact[-1]), xytext=(7.2, 10.2), fontsize=8.4, color="#922B21",
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.8))

    ax1.set_xlim(0.7, 10.4)
    ax1.set_ylim(0.4, 11.8)
    ax1.set_xticks(ks)
    ax1.set_xlabel(r"Exterior power degree $k$", fontsize=10.5)
    ax1.set_ylabel(r"Spherical 4-design ceiling $C_k / k!$", fontsize=9.8)
    ax1.set_title(r"(a) Divergent $\Theta(k^2)$ non-Hadamard barrier on $\Lambda^k(\mathrm{O}(m))$", fontsize=10.3, pad=8)
    ax1.grid(True, alpha=0.25, linestyle=":")
    ax1.legend(loc="upper left", fontsize=7.6)

    # --- Panel (b): Lambda^3(O(m)) floor vs Hadamard and Grover ---
    ms = np.arange(3, 25)
    floor_l3 = (54.0 / 25.0) * (1.0 - 1.0 / ms) * (1.0 - 2.0 / ms)
    had_l3 = (8.0 / 3.0) * (1.0 - 1.0 / ms) * (1.0 - 2.0 / ms)
    # Grover Lambda^3(G_m) for m=3..9 (diverges cubically as ~m^3/6; m=9 gives 1148/243 ~ 4.724)
    ms_g = np.arange(3, 10)
    grov_l3 = np.array([
        math.comb(int(m), 3) * ((1.0 - 6.0 / m) ** 4 + 48.0 * (m - 3) / (m ** 4))
        for m in ms_g
    ])

    ax2.axhline(1.0, color="#7F8C8D", linestyle=":", lw=1.3, label=r"Unconstrained Hadamard floor $= 1$")
    ax2.axhline(54.0 / 25.0, color="#1B6CA8", linestyle="--", lw=1.1, alpha=0.7)
    ax2.axhline(8.0 / 3.0, color="#8E44AD", linestyle="--", lw=1.1, alpha=0.7)

    ax2.plot(ms, floor_l3, color="#1B6CA8", lw=2.1,
             label=r"Universal floor $\frac{54}{25}(1-\frac{1}{m})(1-\frac{2}{m}) \to 2.16$ (Cor. 4.2)")
    ax2.plot(ms, had_l3, color="#8E44AD", lw=1.8, linestyle="-.",
             label=r"Hadamard $\Lambda^3(H_m/\sqrt{m}) = \frac{8}{3}(1-\frac{1}{m})(1-\frac{2}{m})$ (Thm. 5.1)")
    m_had_pts = [4, 8, 12, 16, 20, 24]
    y_had_pts = [(8.0 / 3.0) * (1.0 - 1.0 / m) * (1.0 - 2.0 / m) for m in m_had_pts]
    ax2.scatter(m_had_pts, y_had_pts, s=55, color="#8E44AD", edgecolor="black", lw=0.6, zorder=4)

    ax2.plot(ms_g, grov_l3, color="#E67E22", marker="^", markersize=5.8, lw=1.8,
             label=r"Grover $\Lambda^3(G_m) \sim m^3/6$ (Thm. 5.2; $m=6,8$ weighing)")

    # Mark m=6 exact separation 6/5 > 1 and explicit m=9 Grover divergence
    ax2.scatter([6], [1.2], s=85, color="#1E8449", edgecolor="black", lw=0.8, zorder=5)
    ax2.annotate(r"$m=6$: floor $\frac{6}{5} > 1$" + "\n" + r"($H_{20}/\sqrt{20} \notin \Lambda^3(\mathrm{O}(6))$)",
                 xy=(6, 1.2), xytext=(9.2, 0.45), fontsize=8.0, color="#145A32",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.8))
    ax2.annotate(r"$m=9: \frac{1148}{243} \approx 4.72$" + "\n" + r"($\sim m^3/6 \to \infty$)",
                 xy=(9, grov_l3[-1]), xytext=(3.1, 4.25), fontsize=7.9, color="#A04000",
                 arrowprops=dict(arrowstyle="->", color="#E67E22", lw=0.8))
    ax2.text(23.7, 2.00, r"$54/25 = 2.16$", fontsize=7.8, color="#1B6CA8", ha="right")
    ax2.text(23.7, 2.76, r"$8/3 \approx 2.67$", fontsize=7.8, color="#6C3483", ha="right")

    ax2.set_xlim(2.5, 24.5)
    ax2.set_ylim(0.25, 5.20)
    ax2.set_xlabel(r"Orthogonal matrix dimension $m$", fontsize=10.5)
    ax2.set_ylabel(r"Exterior $\ell^4$ norm $\|\Lambda^3(Q)\|_4^4$", fontsize=10.0)
    ax2.set_title(r"(b) $\Lambda^3(\mathrm{O}(m))$ universal floor vs. Hadamard & Grover", fontsize=10.3, pad=8)
    ax2.grid(True, alpha=0.25, linestyle=":")
    ax2.legend(loc="upper right", fontsize=7.2)

    for ext in ("pdf", "png"):
        fig.savefig(OUT_DIR / f"fig2_divergent_non_hadamard_exterior.{ext}", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """
    Fig. 3: (a) S^3 (k=4) polytope landscape: D_4 24-cell exact saturation E_4 = 5/192 vs regular 4-polytopes;
            (b) Twin Grover weighing families Lambda^k(G_{2k}) and Lambda^k(G_{2k+2}) for k=1..6.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), gridspec_kw={"wspace": 0.28})

    # --- Panel (a): k=4 S^3 exact normalized expectations E_mu[det^4] / E_4 ---
    labels = [
        "4-Cross\n" + r"($m=4$)",
        "4-Simplex\n" + r"($m=5$)",
        "4-Cube\n" + r"($m=8$)",
        r"$D_4$ 24-Cell" + "\n" + r"($m=12$)",
    ]
    ratios = [
        (3.0 / 32.0) / (5.0 / 192.0),         # 3.6000
        (375.0 / 8192.0) / (5.0 / 192.0),     # 1.7578125
        (33.0 / 1024.0) / (5.0 / 192.0),      # 1.2375
        1.0,                                  # 1.0000 (EXACT!)
    ]
    colors = ["#C0392B", "#E67E22", "#8E44AD", "#1E8449"]
    bars = ax1.bar(labels, ratios, width=0.56, color=colors, edgecolor="black", linewidth=0.8, zorder=3)
    ax1.axhline(1.0, color="#1B6CA8", linestyle="--", lw=1.6, zorder=4,
                label=r"Spherical 4-design floor $E_4 = \frac{5}{192}$ (Thm. 4.1)")

    exact_txt = [
        r"$\frac{18}{5} = 3.600$",
        r"$\frac{225}{128} \approx 1.758$",
        r"$\frac{99}{80} = 1.2375$",
        r"$1$ (exact!)",
    ]
    for bar, txt in zip(bars, exact_txt):
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2.0, h + 0.08, txt,
                 ha="center", va="bottom", fontsize=8.6, fontweight="bold")

    ax1.set_ylim(0.0, 4.25)
    ax1.set_ylabel(r"Normalized $S^3$ volume moment $\mathbb{E}_\mu[\det^4] / E_4$", fontsize=9.8)
    ax1.set_title(r"(a) Exact $D_4$ 24-cell saturation on $\mathrm{Gr}(4, 12)$ ($k=4$)", fontsize=10.3, pad=8)
    ax1.grid(True, axis="y", alpha=0.25, linestyle=":")
    ax1.legend(loc="upper right", fontsize=8.0)

    # --- Panel (b): Twin Grover weighing families: L4 norm & weight scaling for k=1..6 ---
    ks = np.arange(1, 7)
    l4_self_dual = np.array([math.comb(2 * int(k), int(k)) / (k ** 2) for k in ks])
    l4_shifted = np.array([math.comb(2 * int(k) + 2, int(k)) / ((k + 1) ** 2) for k in ks])
    # Also show ratio L4_self_dual / (C_k / k!) to highlight exponential separation from design floor
    ax2.semilogy(ks, l4_self_dual, color="#1B6CA8", marker="o", markersize=6.8, lw=2.0,
                 label=r"Self-dual $\Lambda^k(G_{2k}) = \frac{1}{k} W(C(2k,k), k^2)$: $\|\cdot\|_4^4 = C(2k,k)/k^2$")
    ax2.semilogy(ks, l4_shifted, color="#E67E22", marker="s", markersize=6.4, lw=2.0, linestyle="--",
                 label=r"Shifted $\Lambda^k(G_{2k+2}) = \frac{1}{k+1} W(C(2k+2,k), (k+1)^2)$")

    # Annotate concrete weighing matrices (k=2, 3, 4)
    ax2.annotate(r"$W(6,4)/2$", xy=(2, 1.5), xytext=(1.5, 0.62), fontsize=8.0, color="#154360",
                 arrowprops=dict(arrowstyle="->", color="#1B6CA8", lw=0.75))
    ax2.annotate(r"$W(15,9)/3$", xy=(2, 15.0 / 9.0), xytext=(2.25, 4.2), fontsize=8.0, color="#A04000",
                 arrowprops=dict(arrowstyle="->", color="#E67E22", lw=0.75))
    ax2.annotate(r"$W(20,9)/3$", xy=(3, 20.0 / 9.0), xytext=(2.8, 0.85), fontsize=8.0, color="#154360",
                 arrowprops=dict(arrowstyle="->", color="#1B6CA8", lw=0.75))
    ax2.annotate(r"$W(56,16)/4$", xy=(3, 56.0 / 16.0), xytext=(3.15, 9.5), fontsize=8.0, color="#A04000",
                 arrowprops=dict(arrowstyle="->", color="#E67E22", lw=0.75))
    ax2.annotate(r"$W(70,16)/4$", xy=(4, 70.0 / 16.0), xytext=(4.15, 1.9), fontsize=8.0, color="#154360",
                 arrowprops=dict(arrowstyle="->", color="#1B6CA8", lw=0.75))

    ax2.set_xlim(0.7, 6.3)
    ax2.set_ylim(0.45, 220.0)
    ax2.set_xticks(ks)
    ax2.set_xlabel(r"Exterior power degree $k$", fontsize=10.5)
    ax2.set_ylabel(r"Exterior $\ell^4$ norm $\|\Lambda^k(G_m)\|_4^4$ (log scale)", fontsize=9.8)
    ax2.set_title(r"(b) Twin Grover exterior weighing-matrix families (Thm. 5.2)", fontsize=10.3, pad=8)
    ax2.grid(True, which="both", alpha=0.22, linestyle=":")
    ax2.legend(loc="upper left", fontsize=7.3)

    for ext in ("pdf", "png"):
        fig.savefig(OUT_DIR / f"fig3_d4_24cell_and_grover_weighing.{ext}", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 publication-grade figures (PDF + PNG, 300 DPI) in", OUT_DIR)
