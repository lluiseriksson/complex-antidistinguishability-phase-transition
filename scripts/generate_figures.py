#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI figures for Cycle #7:
  fig1_complex_vs_real_asymptotic.png:
    Narrowed 12.8x asymptotic corridor [0.2068/ln n, 2.6441/ln n] via complex
    spherical-code lifting in S^{2D-1} -> C^{D+1}, contrasting against Cycle #6
    real lift (0.1034/ln n), complexified classical cones (D_4, E_8, K_12, G_24, Lambda_24),
    and the exponentially loose real symmetric cone 1/(n-1).
  fig2_fixed_d_phase_transition.png:
    Two-panel phase transition figure:
      (a) Real vs. Complex quadratic separation in fixed dimension d = 2, 3, 4:
          1 - c_opt^C(n, d) = Theta_d(n^{-1/(d-1)}) vs 1 - c_opt^R(n, d) = Theta_d(n^{-2/(d-1)}).
      (b) Continuous phase-transition envelope along the critical scaling d - 1 = kappa * ln n:
          e^{-1/kappa}/(2*kappa) (peak 1/(2e) = 0.1839 at kappa=1) vs 2/(kappa*(e^{1/(2*kappa)}-1)^2).
  fig3_qubit_and_halfdim_landscape.png:
    Two-panel concrete landscape:
      (a) Exact d = 2 qubits: c_opt^R(n, 2) = cos(pi/(2*(n-1))) vs complex open-hemisphere
          values c_opt^C(3,2)=1/2, c_opt^C(4,2)=c_opt^C(5,2)=1/sqrt(2) and Fejes Toth law.
      (b) Half-dimension complexified cones vs Cycle #6 real cones (gap improvement factor).
"""

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10.2,
    "axes.titlesize": 11.2,
    "axes.labelsize": 10.2,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9.2,
    "ytick.labelsize": 9.2,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
})

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "figures")
os.makedirs(OUT_DIR, exist_ok=True)


def make_fig1():
    fig, ax = plt.subplots(figsize=(8.6, 5.2))
    log10_n = np.linspace(math.log10(3.0), 80.0, 700)
    ln_n = log10_n * math.log(10.0)

    c_up = 3.0 * math.log(1.0 + math.sqrt(2.0))  # 2.644121
    c_cplx = 0.206834
    c_real = 0.103417
    c_gv_c = 0.162355

    gap_up = np.minimum(1.0, c_up / ln_n)
    gap_cplx = c_cplx / ln_n
    gap_real = c_real / ln_n
    gap_gv_c = c_gv_c / ln_n

    log10_rc = np.linspace(math.log10(3.0), 10.0, 250)
    gap_rc = 1.0 / (10.0 ** log10_rc - 1.0)

    ax.fill_between(
        log10_n, gap_cplx, gap_up,
        color="#2b6cb0", alpha=0.14,
        label=r"Narrowed $12.8\times$ corridor: $[0.2068/\ln n,\; 2.6441/\ln n]$"
    )
    ax.plot(log10_n, gap_up, color="#1a365d", lw=2.3,
            label=r"Ellipsoid convolution upper bound: $\frac{3\ln(1+\sqrt{2})}{\ln n}(1+o(1))$")
    ax.plot(log10_n, gap_cplx, color="#c53030", lw=2.4,
            label=r"Theorem 1 (Complex $S^{2D-1}$ lift): $\frac{0.2068}{\ln n}(1-o(1))$ ($2\times$ gain)")
    ax.plot(log10_n, gap_gv_c, color="#dd6b20", lw=1.7, ls="--",
            label=r"Complexified binary GV codes: $\frac{0.1624}{\ln n}(1-o(1))$")
    ax.plot(log10_n, gap_real, color="#805ad5", lw=1.5, ls="-.",
            label=r"Prior real $S^{D-1}$ lift baseline: $\frac{0.1034}{\ln n}(1-o(1))$")
    ax.plot(log10_rc, gap_rc, color="#718096", lw=1.7, ls=":",
            label=r"Real symmetric cone: $1/(n-1)$")

    # Complexified cones (red diamonds) vs real lifts (purple hollow circles)
    cplx_cones = [
        (r"$D_4^{\mathbb{C}}$ ($\mathbb{C}^3$)", 24, 1.0 - math.sqrt(13.0 / 18.0), (14.0, 0.34)),
        (r"$E_8^{\mathbb{C}}$ ($\mathbb{C}^5$)", 240, 1.0 - math.sqrt(41.0 / 50.0), (16.5, 0.175)),
        (r"$K_{12}^{\mathbb{C}}$ ($\mathbb{C}^7$)", 756, 1.0 - math.sqrt(43.0 / 49.0), (19.0, 0.105)),
        (r"$G_{24}^{\mathbb{C}}$ ($\mathbb{C}^{13}$)", 4096, 1.0 - math.sqrt(153.0 / 169.0), (13.0, 0.043)),
        (r"$\Lambda_{24}^{\mathbb{C}}$ ($\mathbb{C}^{13}$, $7107\times$)", 196560, 1.0 - math.sqrt(157.0 / 169.0), (15.0, 0.023)),
    ]
    for label, nv, gv, xy_txt in cplx_cones:
        lx = math.log10(nv)
        ax.scatter([lx], [gv], color="#c53030", edgecolor="white", s=62, zorder=7, marker="D")
        ax.annotate(label, xy=(lx, gv), xytext=xy_txt,
                    arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=0.85, alpha=0.8),
                    fontsize=8.1, color="#742a2a", fontweight="bold", va="center")

    # Show real-lift counterparts as small hollow circles below for direct visual comparison
    real_cones = [(24, 0.1), (240, 1.0 / 18.0), (4096, 2.0 / 75.0), (196560, 1.0 / 50.0)]
    ax.scatter([math.log10(n) for n, _ in real_cones], [g for _, g in real_cones],
               facecolors="none", edgecolors="#805ad5", s=46, lw=1.4, zorder=6)

    ax.set_yscale("log")
    ax.set_xlim(0.4, 80.0)
    ax.set_ylim(5e-4, 1.15)
    ax.set_xlabel(r"State count $\log_{10}(n)$")
    ax.set_ylabel(r"Antidistinguishability gap $1 - c_{\mathrm{opt}}(n)$")
    ax.set_title(r"Complex $S^{2D-1}$ Lifting: $2\times$ Asymptotic Improvement and Half-Dimension Cones")
    ax.legend(loc="lower left", frameon=True, framealpha=0.95, edgecolor="#cbd5e0")
    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_complex_vs_real_asymptotic.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.4))

    # Panel (a): Fixed-d real vs complex quadratic separation for d = 2, 3, 4
    n_vals = np.logspace(0.6, 5.0, 400)
    colors = {2: "#c53030", 3: "#2b6cb0", 4: "#2f855a"}
    for d in (2, 3, 4):
        col = colors[d]
        # Complex lower envelope ((d-1)/(2*d^2)) * n^{-1/(d-1)}
        g_c = ((d - 1.0) / (2.0 * d * d)) * (n_vals ** (-1.0 / (d - 1.0)))
        # Real upper envelope (4/(d-1)) * n^{-2/(d-1)} (capped at 1)
        g_r = np.minimum(1.0, (4.0 / (d - 1.0)) * (n_vals ** (-2.0 / (d - 1.0))))
        ax1.plot(n_vals, g_c, color=col, lw=2.1,
                 label=rf"Complex $\mathbb{{C}}^{d}$: $\Theta(n^{{-1/{d-1}}})$")
        ax1.plot(n_vals, g_r, color=col, lw=1.6, ls="--",
                 label=rf"Real $\mathbb{{R}}^{d}$: $\Theta(n^{{-2/{d-1}}})$")

    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(4.0, 1e5)
    ax1.set_ylim(1e-9, 1.2)
    ax1.set_xlabel(r"Number of states $n$")
    ax1.set_ylabel(r"Antidistinguishability gap $1 - c_{\mathrm{opt}}^{\mathbb{F}}(n, d)$")
    ax1.set_title(r"(a) Universal Quadratic Separation: $\mathbb{C}^d$ vs. $\mathbb{R}^d$")
    ax1.legend(loc="lower left", ncol=2, fontsize=7.6, frameon=True, framealpha=0.94)

    # Panel (b): Critical phase-transition curve along d - 1 = kappa * ln n
    kappas = np.linspace(0.14, 4.5, 500)
    lo_env = np.exp(-1.0 / kappas) / (2.0 * kappas)
    up_env = 2.0 / (kappas * ((np.exp(0.5 / kappas) - 1.0) ** 2))
    # Also cap upper curve by dimension-free ellipsoid bound 2.644121
    c_up_free = 3.0 * math.log(1.0 + math.sqrt(2.0))
    up_combined = np.minimum(up_env, c_up_free)

    ax2.fill_between(kappas, lo_env, up_combined, color="#2b6cb0", alpha=0.14,
                     label=r"Theorem 2 phase-transition corridor")
    ax2.plot(kappas, up_combined, color="#1a365d", lw=2.2,
             label=r"Upper envelope $\min(\frac{2}{\kappa(e^{1/(2\kappa)}-1)^2},\, 2.644)$")
    ax2.plot(kappas, lo_env, color="#c53030", lw=2.2,
             label=r"Affine-ball lower envelope $\frac{e^{-1/\kappa}}{2\kappa}$")
    ax2.axhline(0.206834, color="#dd6b20", lw=1.4, ls="--",
                label=r"Complex $S^{2D-1}$ lift floor $0.2068$")

    peak_y = 1.0 / (2.0 * math.e)
    ax2.scatter([1.0], [peak_y], color="#c53030", s=62, zorder=7, edgecolor="white")
    ax2.annotate(
        r"Critical peak at $\kappa = 1$" + "\n" + r"($d - 1 = \ln n$): $\frac{1}{2e} \approx 0.1839$",
        xy=(1.0, peak_y), xytext=(1.55, 0.42),
        arrowprops=dict(arrowstyle="->", color="#c53030", lw=1.2),
        fontsize=8.2, color="#742a2a",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#feb2b2")
    )

    ax2.set_yscale("log")
    ax2.set_xlim(0.14, 4.5)
    ax2.set_ylim(0.015, 5.0)
    ax2.set_xlabel(r"Dimension scaling parameter $\kappa = (d - 1) / \ln n$")
    ax2.set_ylabel(r"Rescaled gap $(\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, d))$")
    ax2.set_title(r"(b) Critical Phase Transition Along $d - 1 = \kappa \ln n$")
    ax2.legend(loc="lower right", fontsize=7.8, frameon=True, framealpha=0.94)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_fixed_d_phase_transition.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.4))

    # Panel (a): Exact d = 2 real vs complex qubits (n = 3 .. 40)
    ns = np.arange(3, 41)
    c_real_q = np.cos(math.pi / (2.0 * (ns - 1.0)))
    # Complex qubit Fejes Toth asymptotic 1 - pi/(2*sqrt(3)*n) and affine-ball upper bound 1 - 1/(8*n)
    c_cplx_ft = 1.0 - math.pi / (2.0 * math.sqrt(3.0) * ns)
    c_cplx_lo_gap = 1.0 - 1.0 / (2.0 * ns)  # illustrative cap packing 1 - 1/(2n)

    ax1.plot(ns, c_real_q, color="#2b6cb0", lw=2.2, marker="o", markersize=3.2, markevery=3,
             label=r"Theorem 4(a): Exact real qubits $\cos(\frac{\pi}{2(n-1)})$")
    ax1.plot(ns, c_cplx_ft, color="#c53030", lw=2.1, ls="--",
             label=r"Theorem 4(b): Complex Bloch Fejes Tóth $1 - \frac{\pi}{2\sqrt{3}\,n}$")
    ax1.scatter([3, 4, 5], [0.5, 1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0)],
                color="#c53030", s=68, zorder=8, marker="s", edgecolor="white",
                label=r"Exact complex qubits: $c^{\mathbb{C}}(3,2)=\frac{1}{2}$, $c^{\mathbb{C}}(4,2)=c^{\mathbb{C}}(5,2)=\frac{1}{\sqrt{2}}$")

    ax1.annotate(r"$n=3$: $\frac{1}{2}$ vs. $\frac{1}{\sqrt{2}}$", xy=(3, 0.5), xytext=(8.5, 0.61),
                 arrowprops=dict(arrowstyle="->", color="#742a2a", lw=1.0),
                 fontsize=8.2, color="#742a2a")
    ax1.annotate(r"$n=4,5$: $\frac{1}{\sqrt{2}}$", xy=(5, 1.0 / math.sqrt(2.0)), xytext=(11, 0.72),
                 arrowprops=dict(arrowstyle="->", color="#742a2a", lw=1.0),
                 fontsize=8.2, color="#742a2a")

    ax1.set_xlim(2.5, 41)
    ax1.set_ylim(0.46, 1.02)
    ax1.set_xlabel(r"Number of qubit states $n$ ($d = 2$)")
    ax1.set_ylabel(r"Antidistinguishability threshold $c_{\mathrm{opt}}^{\mathbb{F}}(n, 2)$")
    ax1.set_title(r"(a) Exact Qubit Landscape ($d = 2$): Real vs. Complex")
    ax1.legend(loc="lower right", fontsize=7.6, frameon=True, framealpha=0.94)

    # Panel (b): Half-dimension complexified cones vs Cycle #6 real lifts (gap 1 - c comparison!)
    labels = [r"$D_4$" + "\n(24)", r"$E_8$" + "\n(240)", r"$\mathrm{NR}_{16}$" + "\n(256)",
              r"$G_{24}$" + "\n(4096)", r"$\mathrm{BW}_{16}$" + "\n(4320)", r"$\Lambda_{24}$" + "\n(196k)"]
    real_gaps = [0.1, 1.0 / 18.0, 3.0 / 68.0, 2.0 / 75.0, 1.0 / 34.0, 1.0 / 50.0]
    cplx_gaps = [
        1.0 - math.sqrt(13.0 / 18.0),
        1.0 - math.sqrt(41.0 / 50.0),
        1.0 - math.sqrt(23.0 / 27.0),
        1.0 - math.sqrt(153.0 / 169.0),
        1.0 - math.sqrt(73.0 / 81.0),
        1.0 - math.sqrt(157.0 / 169.0),
    ]
    x = np.arange(len(labels))
    w = 0.36
    b1 = ax2.bar(x - w / 2, real_gaps, width=w, color="#805ad5", alpha=0.82,
                 label=r"Real lift in $\mathbb{R}^{2D+1}$ (prior)")
    b2 = ax2.bar(x + w / 2, cplx_gaps, width=w, color="#c53030", alpha=0.88,
                 label=r"Complex lift in $\mathbb{C}^{D+1}$ (Theorem 1)")
    for xi, rg, cg in zip(x, real_gaps, cplx_gaps):
        ax2.text(xi + w / 2, cg + 0.004, f"{cg / rg:.2f}×", ha="center", va="bottom",
                 fontsize=7.8, fontweight="bold", color="#742a2a")

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(0.0, 0.178)
    ax2.set_ylabel(r"Certified gap $1 - c_{\mathrm{opt}}(n)$")
    ax2.set_title(r"(b) Half-Dimension Complex vs. Real Lattice Cones")
    ax2.legend(loc="upper right", fontsize=8.0, frameon=True, framealpha=0.94)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig3_qubit_and_halfdim_landscape.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
