---
title: "Why cutting the far edge hurts: optimal unit-budget wiring on lollipops and dumbbells"
description: "A plain-language introduction to the paper: how to wire conductances on cycle-and-path bottleneck graphs under a unit total conductance budget to minimize worst-case electrical resistance, and why odd cycles refuse to collapse to a tree."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Optimal unit-budget wiring on lollipops and dumbbells"
---

**Abstract.** Imagine a small electrical grid built from wires whose total conductance is fixed to one. If we want the worst-case electrical resistance between any two corners of the grid to be as small as possible, how should we distribute the budget across the wires? On a loop with an even number of steps attached to a cable, symmetry splits the loop cleanly into two equal paths. On a loop with an odd number of steps, there is no single opposite corner; instead there is a far edge facing the junction. Deleting that far edge turns the network into a tree, which looks tempting at first glance, yet keeping a precise irrational share of conductance on the far edge strictly improves the worst-case resistance. This text explains the geometry behind that formula and how it extends to two loops joined by a bridge. It accompanies the research paper containing the proofs and formal verification.

**Keywords.** electrical networks; effective resistance; resistance diameter; odd cycles; lollipop graphs; dumbbell graphs.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822595](https://doi.org/10.5281/zenodo.25822595). This text is licensed under CC BY 4.0.*

# Electrical resistance as a bottleneck measure {#sec.intro}

Connect two nodes in a network of resistors and pass one unit of current from one to the other. The voltage drop you measure is the *effective resistance* between them. Unlike shortest-path distance, effective resistance rewards parallel routes: adding an equal parallel wire between two points cuts the resistance in half, and thickening a single wire lowers its resistance inversely with its conductance.

If we have a fixed total conductance budget $\sum_e c_e = 1$ to spend across all wires of a graph, a classical problem studied by Ghosh, Boyd, and Saberi [GBS08] asks how to minimize the average resistance across all pairs. Here the goal is stricter: minimize the *resistance diameter*, meaning the largest effective resistance between any pair of vertices in the entire graph [CRRST96; DS84].

# Even loops versus odd loops {#sec.parity}

Take a lollipop graph: a loop of $L$ edges joined at one junction $v_0$ to a single stem of $r$ edges ending at a tip $u_0$.

When $L = 2m$ is even ($m \ge 2$), the loop has a unique vertex opposite $v_0$ at $m$ steps around either side; we define its effective half-height by $h(2m) := m$. Splitting the loop budget equally across all $2m$ edges makes the resistance from $v_0$ to that opposite vertex equal to half the resistance of one $m$-edge arm, namely $m / (2 c_{\mathrm{arm}})$. Balancing the stem against the loop by Cauchy-Schwarz gives the clean minimax resistance diameter $(r + m)^2$.

When $L = 2m + 1$ is odd ($m \ge 1$), there is no opposite vertex. Instead, two symmetric arms of $m$ edges lead from $v_0$ to the endpoints $w_1$ and $w_2$ of a single *far edge*. What happens if we cut that far edge ($c_{\mathrm{far}} = 0$)? The graph becomes a tree with two $m$-edge branches, and the pair $(w_1, w_2)$ now communicates only by going all the way back through $v_0$. For $C_3 + P_1$, cutting the far edge forces the diameter up to $6$. Keeping a small positive conductance on the far edge lets $(w_1, w_2)$ short-circuit directly across the back of the loop without hurting the distance from $u_0$ to $w_1$ and $w_2$. Let $A$ denote the series resistance of one $m$-edge arm, let $z = c_{\mathrm{far}} A$ be the dimensionless far-edge ratio, and set $d_m := \sqrt{4m^2 - 1}$ and the odd-cycle shorthand $h_{\mathrm{odd}}(m) := h(2m+1) = (1 + d_m)/2$. Figure 1 illustrates the optimal wiring on $C_5 + P_2$ together with the cycle block factor $\Phi_m(z) := (2m^2 + z)(1+z)/(1+2z)$.

![Optimal conductance structure and strict convexity on odd-cycle lollipops. Panel (a) shows the three edge classes on $C_5 + P_2$, highlighting the strictly positive far-edge conductance $c_{\mathrm{far}} > 0$. Panel (b) plots the normalized cycle block factor $\Phi_m(z)/h_{\mathrm{odd}}(m)^2$ (where $h_{\mathrm{odd}}(m) := h(2m+1)$) against $z = c_{\mathrm{far}} A$, showing the unique minimum at $z_m = (\sqrt{4m^2 - 1} - 1)/2$.](../figures/fig1_odd_lollipop_surd.png){width=84%}

<!-- audio-description
Figure 1 has two panels. Panel (a) illustrates C_5 + P_2 with blue arm edges, green stem edges ending at u_0, and an orange far edge between w_1 and w_2 with a callout box for c_far = z/(d(r+h)) > 0. Panel (b) shows convex curves for m = 1, 2, 3 reaching minimum 1.0 at z_m = (sqrt(4m^2 - 1) - 1)/2.
-->

Balancing the arm resistance against the far-edge shortcut yields the exact minimax resistance diameter $(r + h(2m+1))^2$ for every odd lollipop $C_{2m+1} + P_r$. On the triangle lollipop $C_3 + P_1$, where $m = 1$ and $r = 1$, this formula drops the worst-case electrical resistance to approximately $5.598076$, strictly outperforming both the zero-far-edge tree allocation at $6$ and uniform edge conductances at $6.666667$.

# Two loops joined by a bridge {#sec.dumbbells}

The same effective half-height $h(L)$ governs every dumbbell graph $C_{L_1} - P_r - C_{L_2}$, where two cycles of arbitrary parities are connected by a path of $r \ge 0$ edges (including $r = 0$, where the two loops touch at a single shared vertex). Let $S := r + h(L_1) + h(L_2)$. Splitting the unit conductance budget in the proportions $r : h(L_1) : h(L_2)$ across the bridge and the two cycles, using conductance $1/S$ on each bridge edge ($r > 0$), uniform conductance $1/(2S)$ on every edge of any even loop, and the surd weights $m_i/(d_{m_i} S)$ and $z_{m_i}/(d_{m_i} S)$ on any odd loop, gives the unified minimax resistance diameter
$$\mathrm{diam}_R^*(C_{L_1} - P_r - C_{L_2}) = \bigl(r + h(L_1) + h(L_2)\bigr)^2.$$
Table 1 lists sample exact values across lollipops and dumbbells.

| Graph | $V$ | $E$ | Exact $\mathrm{diam}_R^*$ | Uniform $1/\|E\|$ |
|:---|:---:|:---:|---:|---:|
| $C_3 + P_1$ | 4 | 4 | $5.598076211353$ | $6.666667$ |
| $C_5 + P_1$ | 6 | 6 | $11.809475019311$ | $13.200000$ |
| $C_4 + P_1$ | 5 | 5 | $9.000000000000$ | $10.000000$ |
| $C_3 - P_1 - C_5$ | 8 | 9 | $23.064170273802$ | $25.800000$ |
| $C_4 - P_1 - C_5$ | 9 | 10 | $29.555441711726$ | $32.000000$ |
| $C_3 \cdot C_5$ ($r=0$) | 7 | 8 | $14.459136120026$ | $14.933333$ |

: Sample minimax resistance diameters versus uniform conductance allocation.

Each entry above confirms that balanced proportional wiring reduces the worst-case pairwise resistance strictly below uniform conductance allocation.

# Uniqueness versus flat plateaus {#sec.uniqueness}

There is a sharp geometric contrast between odd and even loops. Parameterize an asymmetric arm split by multipliers $\alpha_1 > 0$ on the first arm and $\alpha_2 = 2 - \alpha_1$ on the second arm relative to the symmetric value ($\alpha_1 = \alpha_2 = 1$). Whenever every loop in a lollipop or dumbbell is odd, the optimal conductance assignment is completely unique: any shift $\alpha_1 \neq 1$ away from the symmetric surd ratio strictly increases the resistance diameter.

![Suboptimality of naive allocations and odd-versus-even uniqueness structure. Panel (a) compares $\mathrm{diam}_R / \mathrm{diam}_R^*$ on $C_{2m+1} + P_1$ for uniform weights, the zero-far-edge tree, and the half-perimeter surrogate, with $h_{\mathrm{odd}}(m) := h(2m+1)$. Panel (b) varies the arm asymmetry multiplier $\alpha_1$ ($\alpha_2 = 2 - \alpha_1$), contrasting the flat optimal plateau $[2/3, 4/3]$ on $C_4 + P_1$ with the strict minimum at $\alpha_1 = 1$ on $C_3 + P_1$.](../figures/fig2_regime_comparison.png){width=88%}

<!-- audio-description
Figure 2 shows suboptimality ratios on C_{2m+1} + P_1 in Panel (a) (zero-far-edge tree approaching 4, uniform and half-perimeter strictly above 1) and arm-asymmetry sweeps in Panel (b) comparing the flat plateau [2/3, 4/3] on C_4 + P_1 against the strict bowl on C_3 + P_1.
-->

By contrast, whenever an even loop $C_{2m}$ is present, the resistance to the opposite vertex depends only on the sum of the two arm conductances, not on whether the two arms match. As a result, one arm can carry slightly less conductance than the other along an explicit interval $\alpha_1 \in [2(m-1)/(2m-1),\, 2m/(2m-1)]$ without changing the resistance diameter at all, until an intermediate vertex on the thinner arm catches up to the global maximum.

# Scope {#sec.scope}

The theorems apply to single-stem lollipops ($r \ge 1$) and two-cycle dumbbells ($r \ge 0$) under a unit sum constraint on positive edge conductances. Isolated odd cycles ($r = 0$ lollipops), graphs with three or more cycles, multi-chord networks, and nonlinear conductance budgets lie outside this scope.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Arpita Ghosh, Stephen P. Boyd, and Amin Saberi, whose convex optimization framework in *Minimizing Effective Resistance of a Graph*, *SIAM Review*, is the starting point of the resistance optimization problem studied in this text.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full proofs, Lean 4 scalar formalization, exact C99 quadratic-field certifier, and 50-digit numerical verification are presented in the accompanying research paper, *Exact Resistance Diameter Minimax on Odd/Even Lollipops and Unified Dumbbells Under Unit Conductance Budget*.

# References {#sec.refs .unnumbered}

- [CRRST96] A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky, and P. Tiwari, "The electrical resistance of a graph captures its commute and cover times," *computational complexity* 6 (1996), 312-340. doi:10.1007/BF01270385.
- [DS84] P. G. Doyle and J. L. Snell, *Random Walks and Electric Networks*, Carus Mathematical Monographs 22, Mathematical Association of America, 1984. arXiv:math/0001057.
- [GBS08] A. Ghosh, S. Boyd, and A. Saberi, "Minimizing Effective Resistance of a Graph," *SIAM Review* 50 (2008), 37-66. doi:10.1137/050645452.
