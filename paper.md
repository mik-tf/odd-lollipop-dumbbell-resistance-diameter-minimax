---
title: "Exact Resistance Diameter Minimax on Odd/Even Lollipops and Unified Dumbbells Under Unit Conductance Budget"
description: "We determine the exact unit-budget minimax resistance diameter on all lollipops and unified odd, even, and mixed dumbbells. Unlike even cycles, odd cycles require a strictly positive quadratic-surd far-edge conductance beating every spanning-tree limit, certified across Lean 4 scalar bounds, exact C99 graphs, and 50-digit checks."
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
header_title: "Resistance diameter minimax on lollipops and dumbbells"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Given a connected finite graph $G = (V, E)$, we minimize the resistance diameter $\mathrm{diam}_R(G, c) := \max_{u, v \in V} R_{\mathrm{eff}}(u, v; c)$ over all positive edge-conductance allocations $c : E \to (0, \infty)$ satisfying $\sum_{e \in E} c_e = 1$. For cycle length $L \ge 3$, define the cycle effective half-height $h(2m) := m$ for even cycles ($m \ge 2$) and $h(2m+1) := (1 + \sqrt{4m^2 - 1})/2$ for odd cycles ($m \ge 1$). We prove that every lollipop $C_L + P_r$ ($L \ge 3$, $r \ge 1$) has exact minimax resistance diameter $(r + h(L))^2$. When $L = 2m+1$ is odd, this minimum is uniquely attained by assigning $1/(r + h(L))$ to each stem edge, $m/(d(r + h(L)))$ to each of the $2m$ non-far cycle edges, and strictly positive conductance $z/(d(r + h(L)))$ to the far cycle edge, where $d = \sqrt{4m^2 - 1}$ and $z = (d - 1)/2 > 0$. This strictly beats every spanning-tree limit obtained by deleting a cycle edge, as well as $(r + m + 1/2)^2$. We extend the exact formula to all unified dumbbells $C_{L_1} - P_r - C_{L_2}$ ($L_1, L_2 \ge 3$, $r \ge 0$, including the cut-vertex join $r = 0$), proving the exact minimax value $(r + h(L_1) + h(L_2))^2$ and characterizing strict uniqueness for pure odd-cycle topologies versus the flat arm-asymmetry plateau when an even cycle is present. Sixteen scalar algebraic and variational statements are formalized in Lean 4, and 16 conductance allocations on 15 benchmark graphs (with 5 paired controls) are certified by a zero-libm exact quadratic-field C99 solver alongside 50-digit checks on 19 benchmark graphs and 10,500 random trials.

**Keywords.** effective resistance, resistance diameter, minimax optimization, lollipop graph, dumbbell graph, odd cycle, electrical networks.

**MSC 2020.** 05C50 (primary); 05C12, 90C25, 94C05 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822595](https://doi.org/10.5281/zenodo.25822595). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The resistance diameter minimax problem {#sec.question}

Let $G = (V, E)$ be a finite connected undirected graph. A positive conductance assignment $c : E \to (0, \infty)$ turns $G$ into a resistor network with weighted graph Laplacian $L(c) = \sum_{e = xy \in E} c_e (e_x - e_y)(e_x - e_y)^{\top}$. For any vertex pair $u, v \in V$, the effective resistance $R_{\mathrm{eff}}(u, v; c)$ is the potential drop between $u$ and $v$ produced by injecting unit current at $u$ and extracting it at $v$, namely $(e_u - e_v)^{\top} L(c)^+ (e_u - e_v)$ where $L(c)^+$ is the Moore-Penrose pseudoinverse [KR93; DS84]. The resistance diameter of $(G, c)$ is the worst-case pairwise resistance,
$$\mathrm{diam}_R(G, c) := \max_{u, v \in V} R_{\mathrm{eff}}(u, v; c).$$
In this paper we solve in closed form the unit-budget minimax problem
$$\mathrm{diam}_R^*(G) := \min_{\substack{c : E \to (0, \infty) \\ \sum_{e \in E} c_e = 1}} \mathrm{diam}_R(G, c) \tag{1}$$
for two canonical bottleneck graph families built from cycles and paths: the lollipop graphs $C_L + P_r$ (a cycle $C_L$ of length $L \ge 3$ joined at a single vertex $v_0$ to a pendant path $P_r$ of $r \ge 1$ edges) and the dumbbell graphs $C_{L_1} - P_r - C_{L_2}$ (two cycles $C_{L_1}, C_{L_2}$ of lengths $L_1, L_2 \ge 3$ joined by a path bridge $P_r$ of $r \ge 0$ edges, where $r = 0$ denotes the figure-eight graph formed by identifying one vertex from each cycle).

For bipartite cycles $C_{2m}$ ($m \ge 2$), reflection symmetry about the diameter passing through the attachment vertex $v_0$ splits the cycle into two antipodal paths of length $m$ meeting at a single antipodal vertex $w_{\mathrm{anti}}$. Under uniform cycle conductance, the effective resistance from $v_0$ to $w_{\mathrm{anti}}$ behaves like a path of $m$ unit-resistance steps scaled by $1/2$, yielding an effective half-height $h(2m) = m$ and rational optimal conductances. Odd cycles $C_{2m+1}$ ($m \ge 1$) destroy bipartiteness: there is no antipodal vertex opposite $v_0$, and instead a distinguished *far edge* $e_{\mathrm{far}} = \{w_1, w_2\}$ bridges the two $m$-edge arms descending from $v_0$.

A natural numerical pitfall (encountered when first-order Frank-Wolfe optimization omits exact step control) is to send the far-edge conductance $c_{\mathrm{far}}$ to zero, reducing $C_{2m+1} + P_r$ to a spanning tree with two $m$-edge branches. We show that this spanning-tree limit is strictly suboptimal for every $(m, r)$: the exact minimax optimum retains a strictly positive quadratic-surd conductance on $e_{\mathrm{far}}$.

## Main results {#sec.results}

For every integer $L \ge 3$, define the cycle effective half-height
$$h(L) := \begin{cases} m, & L = 2m \text{ even } (m \ge 2), \\[4pt] \dfrac{1 + \sqrt{4m^2 - 1}}{2}, & L = 2m + 1 \text{ odd } (m \ge 1). \end{cases} \tag{2}$$
When $L = 2m + 1$ is odd ($m \ge 1$), set
$$d_m := \sqrt{4m^2 - 1}, \qquad h_{\mathrm{odd}}(m) := \frac{1 + d_m}{2}, \qquad z_m := \frac{d_m - 1}{2} > 0.$$
Our first theorem resolves all odd-cycle and even-cycle lollipops.

```{=latex}
\begin{theorem}[Lollipop resistance diameter minimax]\label{thm:lollipop}
```

Let $L \ge 3$ and $r \ge 1$, and let $G = C_L + P_r$ be the lollipop graph with attachment vertex $v_0$ and stem tip $u_0$. Put $S := r + h(L)$. Then
$$\min_{\substack{c : E \to (0, \infty) \\ \sum_{e \in E} c_e = 1}} \mathrm{diam}_R(C_L + P_r, c) = (r + h(L))^2 = S^2.$$
When $L = 2m + 1$ is odd ($m \ge 1$), this minimum is **uniquely** attained by
$$c_e^* = \frac{1}{S} \text{ (each of the } r \text{ stem edges)}, \quad c_e^* = \frac{m}{d_m S} \text{ (each of the } 2m \text{ non-far cycle edges)}, \quad c_{\mathrm{far}}^* = \frac{z_m}{d_m S} > 0.$$
When $L = 2m$ is even ($m \ge 2$), the minimum $(r + m)^2$ is attained by the symmetric allocation assigning $1/S$ to each stem edge and $1/(2S)$ to each cycle edge, and the set of all minimizers consists precisely of allocations with $c_e = 1/S$ on the stem, $c_e = \alpha_1/(2S)$ on one $m$-edge arm, and $c_e = (2 - \alpha_1)/(2S)$ on the other arm for $\alpha_1 \in \bigl[\frac{2(m-1)}{2m-1},\, \frac{2m}{2m-1}\bigr]$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.lollipop
label: PROVED
-->

Figure 1 illustrates the optimal surd allocation on $C_5 + P_2$ together with the strict convexity in $z > 0$ of the normalized odd-cycle minimax block factor $\Phi_m(z) := (2m^2 + z)(1 + z)/(1 + 2z)$, where $A$ denotes the series resistance of one $m$-edge arm and $z = c_{\mathrm{far}} A$.

![Optimal conductance structure and strict convexity on odd-cycle lollipops. Panel (a) shows the three edge classes on $C_5 + P_2$, highlighting the strictly positive far-edge conductance $c_{\mathrm{far}} > 0$. Panel (b) plots the normalized cycle block factor $\Phi_m(z)/h_{\mathrm{odd}}(m)^2$ against $z = c_{\mathrm{far}} A$ for $m = 1, 2, 3$, showing the unique quadratic-surd minimum at $z_m = (\sqrt{4m^2 - 1} - 1)/2$.](figures/fig1_odd_lollipop_surd.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Panel (a) draws the odd-cycle lollipop C_5 + P_2, coloring the four arm edges blue (weight m/(d(r+h))), the two stem edges green ending at u_0 (weight 1/(r+h)), and the vertical far edge between w_1 and w_2 orange with a left callout box showing c_far = z/(d(r+h)) > 0. Panel (b) plots three strictly convex curves of Phi_m(z)/h_odd(m)^2 against z for m = 1, 2, 3, each attaining its unique minimum 1.0 at z_m = (sqrt(4m^2 - 1) - 1)/2.
-->

Because $d_m = \sqrt{4m^2 - 1}$ satisfies $2m - 1 < d_m < 2m$ for all $m \ge 1$, the odd half-height sits strictly between the inscribed even-cycle value $m$ and the continuous half-perimeter surrogate $m + 1/2$:
$$m < h_{\mathrm{odd}}(m) = m + \frac{1}{2} - \frac{1}{8m} - \frac{1}{128m^3} - O(m^{-5}) < m + \frac{1}{2}.$$
Cutting a cycle edge of $C_L + P_r$ leaves a 3-leg spanning tree with leg lengths $(r, k-1, L-k)$ ($1 \le k \le \lfloor (L+1)/2 \rfloor$). Ordering the three leg lengths as $x \ge y \ge z \ge 1$ and sorting the leg resistances $R_x \ge R_y \ge R_z$ minimizes the conductance budget $x^2/R_x + y^2/R_y + z^2/R_z$ for a given diameter $R_x + R_y$; raising $R_z$ to $R_y$ leaves $R_x + R_y$ unchanged while strictly reducing $z^2/R_z$, so $R_z = R_y$ at the optimum. Minimizing the diameter $R_x + R_y$ subject to the unit-budget constraint $x^2/R_x + (y^2 + z^2)/R_y = 1$ and $R_x \ge R_y$ yields $(x + \sqrt{y^2 + z^2})^2$ when $x \ge \sqrt{y^2 + z^2}$ and $2(x^2 + y^2 + z^2)$ otherwise (while $z = 0$ leaves a path of diameter $(x + y)^2$). In particular, deleting the far edge of $C_{2m+1} + P_r$ gives $(r, m, m)$ with optimal spanning-tree diameter $2(r^2 + 2m^2)$ for $r < \sqrt{2} m$ and $(r + \sqrt{2} m)^2$ for $r \ge \sqrt{2} m$, which is strictly worse than $(r + h_{\mathrm{odd}}(m))^2$ for every $m \ge 1$ and $r \ge 1$ (for instance $6 > 5.598076$ on $C_3 + P_1$, and growing by a factor approaching $4$ as $m \to \infty$ at fixed $r$). Note that the lollipop hypothesis $r \ge 1$ is sharp: at $r = 0$ (an isolated odd cycle $C_{2m+1}$), cyclic symmetry gives $\mathrm{diam}_R^*(C_{2m+1}) = m(m+1) > h_{\mathrm{odd}}(m)^2$.

Our second theorem unifies all odd, even, and mixed dumbbells, including the cut-vertex join $r = 0$.

```{=latex}
\begin{theorem}[Unified dumbbell resistance diameter minimax]\label{thm:dumbbell}
```

Let $L_1, L_2 \ge 3$ and $r \ge 0$, and let $G = C_{L_1} - P_r - C_{L_2}$ be the dumbbell graph joining $C_{L_1}$ and $C_{L_2}$ by a path of $r$ edges (or at a single cut-vertex when $r = 0$). Put $S := r + h(L_1) + h(L_2)$. Then
$$\min_{\substack{c : E \to (0, \infty) \\ \sum_{e \in E} c_e = 1}} \mathrm{diam}_R(C_{L_1} - P_r - C_{L_2}, c) = \bigl(r + h(L_1) + h(L_2)\bigr)^2 = S^2.$$
This minimum is attained by assigning $c_e^* = 1/S$ to each bridge edge ($r > 0$), $c_e^* = 1/(2S)$ to every edge of any even cycle $C_{2m_i}$, and the surd weights $c_e^* = m_i/(d_{m_i} S)$ (arm edges) and $c_{\mathrm{far}, i}^* = z_{m_i}/(d_{m_i} S)$ (far edge) on any odd cycle $C_{2m_i+1}$. When both $L_1$ and $L_2$ are odd, this minimizer is **unique**. When either cycle $C_{2m_i}$ is even, every minimizer keeps the symmetric total budget $h(L_j)/S$ on each cycle, $1/S$ on each bridge edge, and the exact surd weights on any odd cycle, while allowing uniform arm conductances $\alpha_{i,1}/(2S)$ and $(2 - \alpha_{i,1})/(2S)$ on the two arms of $C_{2m_i}$ for $\alpha_{i,1} \in \bigl[\frac{2(m_i-1)}{2m_i-1},\, \frac{2m_i}{2m_i-1}\bigr]$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.dumbbell
label: PROVED
-->

Our third theorem isolates the algebraic variational mechanism and the all-pairs domination property behind both results.

```{=latex}
\begin{theorem}[Algebraic minimax identity and all-pairs domination]\label{thm:mechanism}
```

For every integer $m \ge 1$ and every $z > 0$,
$$\frac{(2m^2 + z)(1 + z)}{1 + 2z} - h_{\mathrm{odd}}(m)^2 = \frac{(1 + 2z - d_m)^2}{4(1 + 2z)} \ge 0, \tag{3}$$
with equality if and only if $z = z_m = (d_m - 1)/2$. Furthermore, at the optimal symmetric conductance allocation $c^*$ of Theorem \ref{thm:lollipop} ($r \ge 1$) or Theorem \ref{thm:dumbbell} ($r \ge 0$), every odd-cycle perimeter satisfies
$$\frac{P_{\mathrm{odd}}(m, S)}{4} = S \left(h_{\mathrm{odd}}(m) + \frac{1}{4 z_m}\right) < S(h_{\mathrm{odd}}(m) + 1) \le S^2, \tag{4}$$
and every even-cycle perimeter satisfies $P_{\mathrm{even}}(m, S)/4 = m S \le S^2$, so every vertex pair $(u, v)$ (whether stem-to-cycle, cycle-to-cycle, bridge-to-cycle, same-stem, or intra-cycle) satisfies $R_{\mathrm{eff}}(u, v; c^*) \le S^2$, with exact equality at the extreme pairs connecting the far vertices (or stem tip to far vertex).

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.mechanism
label: PROVED
-->

Figure 2 compares the exact minimax diameter against naive allocations and contrasts the strict uniqueness of odd-cycle lollipops with the even-cycle arm-asymmetry plateau.

![Suboptimality of naive allocations and odd-versus-even uniqueness structure. Panel (a) shows the ratio $\mathrm{diam}_R / \mathrm{diam}_R^*$ on $C_{2m+1} + P_1$ for uniform weights, the zero-far-edge spanning tree, and the half-perimeter surrogate. Panel (b) varies the arm asymmetry parameter $\alpha_1$ ($\alpha_2 = 2 - \alpha_1$) on $C_4 + P_1$ and $C_3 + P_1$, showing the flat optimal plateau $[2/3, 4/3]$ on the even cycle versus the strict unique minimum at $\alpha_1 = 1$ on the odd cycle.](figures/fig2_regime_comparison.png){width=96%}

<!-- audio-description
Figure 2 has two side-by-side line plots. Panel (a) shows the ratio diam_R / diam_R^* on C_{2m+1} + P_1 for m = 1 to 8: the zero-far-edge tree rises toward 4, uniform conductance stays above 1.11, the half-perimeter surrogate stays above 1, and exact minimax lies flat at 1. Panel (b) plots normalized diameter versus arm asymmetry alpha_1 from 0.25 to 1.75: C_4 + P_1 has a flat minimum segment highlighted in translucent green across [2/3, 4/3], while C_3 + P_1 has a strict bowl with unique minimum at alpha_1 = 1.
-->

## Literature and priority {#sec.lit}

Effective electrical resistance on graphs was formalized systematically as a graph metric by Klein and Randić [KR93, Lemma E] (including cut-point additivity) and connected to weighted random walk commute and cover times by Chandra, Raghavan, Ruzzo, Smolensky, and Tiwari [CRRST96, Theorems 2.2 and 2.4] and Doyle and Snell [DS84, Section 1.3]. Specifically, Chandra et al. [CRRST96] bound the cover time in terms of the maximum effective resistance, i.e., the resistance diameter.

Minimizing total effective resistance (the Kirchhoff index) over positive edge conductances with a linear sum budget was formulated as a convex and semidefinite optimization problem by Ghosh, Boyd, and Saberi [GBS08] (see also Boyd and Vandenberghe [BV04]), and structural properties of effective graph resistance were developed by Ellens, Spieksma, Van Mieghem, Jamakovic, and Kooij [ESVJ11, Eq. 14 and Section 3.6]. In [GBS08, Section 8, p. 65], Ghosh, Boyd, and Saberi note that minimizing the maximum pairwise resistance $\mathrm{diam}_R(G, c)$ over nonnegative conductances $c \ge 0$ summing to one can be cast as a convex semidefinite program, while their closed-form symmetry and barbell calculations treat total effective resistance. Recent discrete optimization work studies budget-constrained Kirchhoff-index edge augmentation and greedy selection gaps [Bho26, Theorems 5 and 7; Bal26, Section 5]. By contrast, our results solve the continuous minimax resistance-diameter problem of [GBS08, Section 8] in closed form on odd-cycle lollipops and unified mixed/odd/even dumbbells, proving that the optimal allocation is strictly interior ($c_e^* > 0$) and isolating the quadratic-surd far-edge conductance and the even-cycle arm-asymmetry plateau.

To check priority on 2026-12-30, we searched arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon for resistance diameter minimax optimization on odd-cycle lollipop and dumbbell graphs and related effective-resistance optimization papers (2005 to 2026), together with full-text inspection of the seven works cited above; MathSciNet and Google Scholar were not searched. We found no prior closed-form derivation of the quadratic-surd resistance diameter minimax law for odd-cycle lollipops or mixed/odd dumbbells.

# Variational foundation and symmetry reduction {#sec.variational}

For any connected graph $G = (V, E)$ and conductance vector $c \in (0, \infty)^E$, two classical variational principles govern effective resistance [DS84; GBS08].

1. **Thomson's principle (flow dual):** For any distinct $u, v \in V$,
   $$R_{\mathrm{eff}}(u, v; c) = \inf \left\{ \sum_{e \in E} \frac{f_e^2}{c_e} : f \text{ is a unit flow from } u \text{ to } v \right\}.$$
   Since $(f_e, c_e) \mapsto f_e^2 / c_e$ is jointly convex on $\mathbb{R} \times (0, \infty)$ (by the algebraic identity $x_1^2/t_1 + x_2^2/t_2 - (x_1+x_2)^2/(t_1+t_2) = (x_1 t_2 - x_2 t_1)^2/(t_1 t_2 (t_1+t_2)) \ge 0$), taking the infimum over unit flows $f$ shows that $c \mapsto R_{\mathrm{eff}}(u, v; c)$ is convex on $(0, \infty)^E$. Hence $\mathrm{diam}_R(G, c) = \max_{u, v \in V} R_{\mathrm{eff}}(u, v; c)$ is convex on the positive simplex $\Delta_E^+ := \{c \in (0, \infty)^E : \sum_{e \in E} c_e = 1\}$.
2. **Rayleigh's principle (potential dual):** Equivalently,
   $$R_{\mathrm{eff}}(u, v; c) = \sup_{\substack{\phi : V \to \mathbb{R} \\ \phi(u) - \phi(v) = 1}} \frac{1}{\sum_{e = xy \in E} c_e (\phi(x) - \phi(y))^2}, \tag{5}$$
   where the unique (up to additive constants) maximizer is the harmonic potential $\phi^*$ satisfying Kirchhoff's current law at every vertex $x \notin \{u, v\}$.

Convexity together with graph automorphism invariance lets us restrict the minimax search to symmetric conductance vectors via Lemma \ref{lem:reflection}.

```{=latex}
\begin{lemma}[Reflection averaging]\label{lem:reflection}
```

Let $\Gamma \le \mathrm{Aut}(G)$ be a finite group of graph automorphisms of $G$. For every $c \in \Delta_E^+$, the group-averaged conductance allocation $\bar{c} := \frac{1}{|\Gamma|} \sum_{\sigma \in \Gamma} c \circ \sigma^{-1}$ lies in $\Delta_E^+$ and satisfies $\mathrm{diam}_R(G, \bar{c}) \le \mathrm{diam}_R(G, c)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.reflection
label: PROVED
-->

*Proof of Lemma \ref{lem:reflection}.* Every $\sigma \in \Gamma$ permutes $V$ and $E$ while preserving graph incidence, so $R_{\mathrm{eff}}(\sigma(u), \sigma(v); c \circ \sigma^{-1}) = R_{\mathrm{eff}}(u, v; c)$ for all $u, v \in V$. Taking the maximum over all vertex pairs gives $\mathrm{diam}_R(G, c \circ \sigma^{-1}) = \mathrm{diam}_R(G, c)$. Convexity of $\mathrm{diam}_R(G, \cdot)$ on $\Delta_E^+$ yields $\mathrm{diam}_R(G, \bar{c}) \le \frac{1}{|\Gamma|} \sum_{\sigma \in \Gamma} \mathrm{diam}_R(G, c \circ \sigma^{-1}) = \mathrm{diam}_R(G, c)$. $\square$

For a lollipop $C_L + P_r$, the reflection $\sigma$ fixing every stem vertex and swapping the two $m$-edge arms of $C_L$ generates $\Gamma \cong \mathbb{Z}_2$. For a dumbbell $C_{L_1} - P_r - C_{L_2}$, the independent reflections $\sigma_1, \sigma_2$ of the two cycles generate $\Gamma \cong \mathbb{Z}_2 \times \mathbb{Z}_2$. Thus the infimum of $\mathrm{diam}_R(G, c)$ over $\Delta_E^+$ equals the infimum over $\Gamma$-invariant allocations $\bar{c} \in \Delta_E^+$.

# Proofs of the main theorems {#sec.proofs}

## Odd-cycle surd identity and cycle block bound {#sec.surd}

Consider an odd cycle $C_{2m+1}$ ($m \ge 1$) attached at vertex $v_0$, with far edge $e_{\mathrm{far}} = \{w_1, w_2\}$. Under a reflection-invariant allocation $\bar{c}$, let $a_1, \dots, a_m > 0$ be the conductances along each $m$-edge arm from $v_0$ to $w_1$ (and symmetrically to $w_2$), and let $c_{\mathrm{far}} > 0$ be the conductance of $e_{\mathrm{far}}$. Define the arm series resistance $A := \sum_{i=1}^m a_i^{-1} > 0$, the cycle conductance budget $B_{\mathrm{odd}} := 2 \sum_{i=1}^m a_i + c_{\mathrm{far}}$, and the dimensionless far-edge ratio $z := c_{\mathrm{far}} A > 0$.

```{=latex}
\begin{lemma}[Arm Cauchy-Schwarz and odd-cycle block bound]\label{lem:odd-block}
```

With $A, B_{\mathrm{odd}}, z$ as above, the effective resistance from $v_0$ to either far vertex $w_1$ or $w_2$ (viewed as an isolated block or connected through a cut-vertex $v_0$) is
$$R_{\mathrm{jf}} = \frac{A(A + c_{\mathrm{far}}^{-1})}{2A + c_{\mathrm{far}}^{-1}} = A \frac{1 + z}{1 + 2z}, \tag{6}$$
and the cycle budget-resistance product obeys
$$B_{\mathrm{odd}} R_{\mathrm{jf}} \ge \frac{(2m^2 + z)(1 + z)}{1 + 2z} \ge h_{\mathrm{odd}}(m)^2, \tag{7}$$
with equality throughout if and only if $a_i = m/A$ for all $1 \le i \le m$ and $c_{\mathrm{far}} = z_m / A$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.odd-block
label: PROVED
-->

*Proof of Lemma \ref{lem:odd-block}.* Between $v_0$ and $w_1$, the two disjoint paths along $C_{2m+1}$ are the first $m$-edge arm (series resistance $A$) and the second $m$-edge arm followed by $e_{\mathrm{far}}$ (series resistance $A + c_{\mathrm{far}}^{-1} = A(1 + z^{-1})$). By the parallel-resistor formula,
$$R_{\mathrm{jf}} = \left(\frac{1}{A} + \frac{1}{A(1 + z^{-1})}\right)^{-1} = A \frac{1 + z}{1 + 2z},$$
proving (6). Next, the rational sum-of-squares identity
$$A \left(\Bigl(\sum_{i=1}^m a_i\Bigr) A - m^2\right) = \sum_{i=1}^m \frac{(a_i A - m)^2}{a_i} \ge 0$$
yields $\sum_{i=1}^m a_i \ge m^2 / A$, with equality if and only if $a_i = m/A$ for every $i$. Hence $B_{\mathrm{odd}} \ge (2m^2 + z)/A$. Multiplying by $R_{\mathrm{jf}} > 0$ gives the first inequality in (7). For the second inequality, note that $d_m^2 = 4m^2 - 1$, so $4m^2 = d_m^2 + 1$. Clearing denominators gives the exact algebraic identity (3):
$$\frac{(2m^2 + z)(1 + z)}{1 + 2z} - \left(\frac{1 + d_m}{2}\right)^2 = \frac{2(d_m^2 + 1)(1 + z) + 4z(1 + z) - (1 + 2z)(1 + d_m)^2}{4(1 + 2z)} = \frac{(1 + 2z - d_m)^2}{4(1 + 2z)} \ge 0,$$
with equality if and only if $1 + 2z = d_m$, i.e., $z = z_m = (d_m - 1)/2$. $\square$

## Even-cycle block bound and arm-asymmetry plateau {#sec.even}

Now consider an even cycle $C_{2m}$ ($m \ge 2$) attached at $v_0$ with antipodal vertex $w_{\mathrm{anti}}$. Without even assuming reflection symmetry between the two arms, let $a_1, \dots, a_m > 0$ and $b_1, \dots, b_m > 0$ be the edge conductances along the two $m$-edge arms from $v_0$ to $w_{\mathrm{anti}}$, with arm series resistances $A_1 := \sum_{i=1}^m a_i^{-1}$ and $A_2 := \sum_{i=1}^m b_i^{-1}$, and total cycle budget $B_{\mathrm{even}} := \sum_{i=1}^m a_i + \sum_{i=1}^m b_i$.

```{=latex}
\begin{lemma}[Even-cycle block bound]\label{lem:even-block}
```

For every positive allocation on $C_{2m}$ ($m \ge 2$), the joint-to-antipode resistance is $R_{\mathrm{ja}} = A_1 A_2 / (A_1 + A_2)$ and satisfies
$$B_{\mathrm{even}} R_{\mathrm{ja}} \ge m^2 = h(2m)^2, \tag{8}$$
with equality if and only if $a_1 = \dots = a_m$ and $b_1 = \dots = b_m$ (regardless of the ratio $A_1 / A_2$).

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.even-block
label: PROVED
-->

*Proof of Lemma \ref{lem:even-block}.* By the parallel formula for the two $m$-edge arms, $R_{\mathrm{ja}} = (A_1^{-1} + A_2^{-1})^{-1} = A_1 A_2 / (A_1 + A_2)$. Applying arm Cauchy-Schwarz separately to each arm gives $\sum a_i \ge m^2 / A_1$ and $\sum b_i \ge m^2 / A_2$. Therefore
$$B_{\mathrm{even}} R_{\mathrm{ja}} \ge \left(\frac{m^2}{A_1} + \frac{m^2}{A_2}\right) \frac{A_1 A_2}{A_1 + A_2} = m^2,$$
with equality if and only if both arm Cauchy-Schwarz inequalities hold with equality, i.e., $a_i = m/A_1$ and $b_i = m/A_2$ for all $1 \le i \le m$. $\square$

The absence of any constraint between $A_1$ and $A_2$ in (8) explains the flat plateau of minimizers on even-cycle graphs. Setting $c_e = \alpha_1 / (2S)$ on arm 1 and $c_e = (2 - \alpha_1)/(2S)$ on arm 2 with $\alpha_1 \in (0, 2)$ keeps $B_{\mathrm{even}} = m/S$ and $R_{\mathrm{ja}} = m S$ invariant. However, the resistance from $v_0$ to the $k$-th vertex $y_k$ along arm 1 ($1 \le k \le m - 1$) is
$$R_{\mathrm{eff}}(v_0, y_k) = \left(\frac{\alpha_1}{2kS} + \frac{1}{\frac{2(m-k)S}{\alpha_1} + \frac{2mS}{2 - \alpha_1}}\right)^{-1} = \frac{S k \bigl(2(m - k) + k \alpha_1\bigr)}{m \alpha_1}. \tag{9}$$
Requiring $R_{\mathrm{eff}}(v_0, y_k) \le m S$ for every $1 \le k \le m - 1$ reduces to
$$\alpha_1 \ge \max_{1 \le k \le m-1} \frac{2k(m-k)}{m^2 - k^2} = \max_{1 \le k \le m-1} \frac{2k}{m + k} = \frac{2(m - 1)}{2m - 1},$$
and symmetry in $\alpha_2 = 2 - \alpha_1$ yields $\alpha_1 \in \bigl[\frac{2(m-1)}{2m-1},\, \frac{2m}{2m-1}\bigr]$. On this entire interval, $\alpha_1(2 - \alpha_1) \ge 1 - (2m - 1)^{-2} = 4m(m-1)/(2m-1)^2$, so the intra-cycle quarter-perimeter satisfies
$$\frac{P_{\mathrm{even}}}{4} = \frac{m S}{\alpha_1(2 - \alpha_1)} \le \left(m + \frac{1}{4(m-1)}\right) S < (m + 1) S \le S^2$$
for every lollipop ($r \ge 1$) and every dumbbell ($r \ge 0$, since $h(L_2) \ge h(3) > 1$).

## Stem and bridge coupling {#sec.coupling}

Because every cut-edge of a graph lies in series with any flow crossing it, the effective resistance between two extreme vertices in different cycle blocks (or between the stem tip and a far cycle vertex) decomposes additively across the bridge/stem and the cycle block(s).

```{=latex}
\begin{lemma}[Unified stem and bridge coupling]\label{lem:coupling}
```

Let $r \ge 0$, let $s_1, \dots, s_r > 0$ be stem or bridge edge conductances, and let $B_1, B_2, R_1, R_2, h_1, h_2 > 0$ satisfy $B_1 R_1 \ge h_1^2$, $B_2 R_2 \ge h_2^2$, and $\sum_{k=1}^r s_k + B_1 + B_2 = 1$. Set $W := r + h_1 + h_2$. Then
$$\sum_{k=1}^r \frac{1}{s_k} + R_1 + R_2 \ge (r + h_1 + h_2)^2 = W^2, \tag{10}$$
with equality if and only if $s_k = 1/W$ for all $1 \le k \le r$, $B_i = h_i / W$, and $R_i = h_i W$ ($i = 1, 2$). Likewise, for a lollipop ($r \ge 1$, single cycle block $B_1 R_1 \ge h_1^2$, $\sum_{k=1}^r s_k + B_1 = 1$), $\sum_{k=1}^r s_k^{-1} + R_1 \ge (r + h_1)^2$, with equality if and only if $s_k = 1/(r + h_1)$, $B_1 = h_1/(r + h_1)$, and $R_1 = h_1(r + h_1)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.coupling
label: PROVED
-->

*Proof of Lemma \ref{lem:coupling}.* Set $S_{\mathrm{stem}} := \sum_{k=1}^r s_k$, $T_{\mathrm{stem}} := \sum_{k=1}^r s_k^{-1}$, and $V := T_{\mathrm{stem}} + h_1^2 / B_1 + h_2^2 / B_2 > 0$. Since $R_i \ge h_i^2 / B_i$ and $S_{\mathrm{stem}} + B_1 + B_2 = 1$, we have $\sum_{k=1}^r s_k^{-1} + R_1 + R_2 \ge V$, and direct expansion gives
$$V(V - W^2) = \sum_{k=1}^r \frac{(s_k V - W)^2}{s_k} + \frac{(B_1 V - h_1 W)^2}{B_1} + \frac{(B_2 V - h_2 W)^2}{B_2} \ge 0.$$
Dividing by $V > 0$ proves $V \ge W^2$. Equality $\sum_{k=1}^r s_k^{-1} + R_1 + R_2 = W^2$ requires both $R_i = h_i^2 / B_i$ ($i = 1, 2$) and $V = W^2$, which forces every squared numerator to vanish, giving $s_k = W/V = 1/W$, $B_i = h_i W / V = h_i / W$, and $R_i = h_i^2 / B_i = h_i W$. The single-cycle lollipop case is identical upon omitting the second block. $\square$

## All-pairs domination and strict uniqueness {#sec.allpairs}

We now complete the proofs of Theorems \ref{thm:lollipop}, \ref{thm:dumbbell}, and \ref{thm:mechanism}.

*Proof of Theorems \ref{thm:lollipop}, \ref{thm:dumbbell}, and \ref{thm:mechanism}.*

**Lower bound.** Given any $c \in \Delta_E^+$, Lemma \ref{lem:reflection} produces a reflection-invariant allocation $\bar{c} \in \Delta_E^+$ with $\mathrm{diam}_R(G, \bar{c}) \le \mathrm{diam}_R(G, c)$. On $\bar{c}$, Lemmas \ref{lem:odd-block} and \ref{lem:even-block} guarantee $B_i R_i \ge h(L_i)^2$ for each cycle block, where $R_i$ is the resistance from the cycle's attachment vertex to a far vertex (odd cycle) or antipodal vertex (even cycle). By cut-point additivity [KR93, Lemma E] across the stem/bridge edges and attachment vertices, the effective resistance between the extreme vertices (stem tip to far/antipodal vertex for $C_L + P_r$, or far/antipodal vertex of $C_{L_1}$ to far/antipodal vertex of $C_{L_2}$ for $C_{L_1} - P_r - C_{L_2}$) equals $\sum_{k=1}^r s_k^{-1} + R_1$ (respectively $\sum_{k=1}^r s_k^{-1} + R_1 + R_2$). By Lemma \ref{lem:coupling}, this extreme-pair resistance is at least $S^2$, proving $\mathrm{diam}_R(G, c) \ge \mathrm{diam}_R(G, \bar{c}) \ge S^2$.

**All-pairs upper bound at $c^*$.** At the explicit symmetric allocation $c^*$, let $S$ be as in Theorem \ref{thm:lollipop} or \ref{thm:dumbbell}. We verify every vertex pair $(u, v)$:

1. *Same-stem or same-bridge pairs:* Every stem or bridge edge has resistance $S$, so two vertices separated by $j \le r$ stem/bridge edges have $R_{\mathrm{eff}}(u, v; c^*) = j S \le r S \le S^2$.
2. *Joint-to-cycle pairs:* On an even cycle $C_{2m}$, each edge has resistance $2S$ and perimeter $P_{\mathrm{even}} = 4 m S$; at $k$ steps ($0 \le k \le m$) from the attachment vertex $v_0$, $R_{\mathrm{eff}}(v_0, y_k) = k(2m - k)(2S)/(2m) \le m S = h(2m) S$. On an odd cycle $C_{2m+1}$, each arm edge has resistance $A/m = d_m S / m$ and the far edge has resistance $A/z_m = d_m S / z_m$, giving cycle perimeter
   $$P_{\mathrm{odd}}(m, S) = 2m \frac{d_m S}{m} + \frac{d_m S}{z_m} = d_m S \frac{1 + 2z_m}{z_m} = \frac{d_m^2 S}{z_m}.$$
   At $0 \le k \le m$ steps from $v_0$ along an arm, the path resistance is $x_k = k d_m S / m \le d_m S$. Because $d_m > 1$, we have $2 z_m = d_m - 1 < d_m$, so $d_m S < d_m^2 S / (2 z_m) = P_{\mathrm{odd}}(m, S)/2$. Since $t \mapsto t(P_{\mathrm{odd}} - t)/P_{\mathrm{odd}}$ is increasing on $[0, P_{\mathrm{odd}}/2]$,
   $$R_{\mathrm{eff}}(v_0, y_k; c^*) = \frac{x_k (P_{\mathrm{odd}} - x_k)}{P_{\mathrm{odd}}} \le \frac{d_m S (P_{\mathrm{odd}} - d_m S)}{P_{\mathrm{odd}}} = h_{\mathrm{odd}}(m) S,$$
   with equality at $k = m$ (the far vertices $w_1, w_2$).
3. *Cross-component pairs:* Every stem-to-cycle pair $(u_i, y_k)$ satisfies $R_{\mathrm{eff}}(u_i, y_k; c^*) = (r - i) S + R_{\mathrm{eff}}(v_0, y_k; c^*) \le (r + h(L)) S = S^2$. Every cross-cycle pair $(y^{(1)}_{k_1}, y^{(2)}_{k_2})$ in a dumbbell satisfies $R_{\mathrm{eff}} = R_{\mathrm{eff}}(v_0^{(1)}, y^{(1)}_{k_1}) + r S + R_{\mathrm{eff}}(v_0^{(2)}, y^{(2)}_{k_2}) \le (h(L_1) + r + h(L_2)) S = S^2$, and every bridge-interior to cycle pair $(b_j, y_k)$ ($1 \le j \le r - 1$) satisfies $R_{\mathrm{eff}}(b_j, y_k; c^*) \le \max(j, r - j) S + h(L_i) S < S^2$.
4. *Intra-cycle pairs:* Any two vertices on a single cycle separated by path resistance $x \in [0, P]$ have $R_{\mathrm{eff}} = x(P - x)/P \le P/4$. For an even cycle $C_{2m}$, $P_{\mathrm{even}}/4 = m S \le S^2$. For an odd cycle $C_{2m+1}$, since $d_m^2 = (2z_m + 1)^2 = 4z_m^2 + 4z_m + 1$,
   $$\frac{P_{\mathrm{odd}}(m, S)}{4} = \frac{S (4z_m^2 + 4z_m + 1)}{4 z_m} = S \left(\frac{2z_m + 2}{2} + \frac{1}{4 z_m}\right) = S \left(h_{\mathrm{odd}}(m) + \frac{1}{4 z_m}\right).$$
   Since $m \ge 1$ implies $4m^2 - 1 \ge 3 > 9/4$, we have $d_m > 3/2$ and hence $4 z_m = 2(d_m - 1) > 1$, so $1/(4z_m) < 1$. Whenever $r \ge 1$ (lollipop) or $r \ge 0$ in a dumbbell (where $h(L_2) \ge h(3) = (1+\sqrt{3})/2 > 1$), we obtain $P_{\mathrm{odd}}(m, S)/4 < S(h_{\mathrm{odd}}(m) + 1) \le S^2$.

**Uniqueness and plateau characterization.** Suppose $c \in \Delta_E^+$ achieves $\mathrm{diam}_R(G, c) = S^2$. Set $\bar{c}$ to be the $\Gamma$-average of $c$. By Lemma \ref{lem:reflection} and the lower bound, $\mathrm{diam}_R(G, \bar{c}) = S^2$, so Lemmas \ref{lem:odd-block}, \ref{lem:even-block}, and \ref{lem:coupling} force $\bar{c}$ to have stem/bridge conductances $1/S$, cycle budgets $h(L_i)/S$, and exact surd weights on every odd cycle $C_{2m_i+1}$ (and uniform arm weights on each arm of any even cycle $C_{2m_i}$).

Let $(u, v)$ be any original extreme pair attaining $R_{\mathrm{eff}}(u, v; \bar{c}) = S^2$, and let $\phi^*$ be its unit-drop harmonic potential at $\bar{c}$ in Rayleigh's principle (5), so $\sum_{e} \bar{c}_e (\nabla_e \phi^*)^2 = 1/S^2$. For every $\sigma \in \Gamma$, set $t_\sigma := \sum_{e} (c \circ \sigma^{-1})_e (\nabla_e \phi^*)^2 > 0$. By (5), $R_{\mathrm{eff}}(u, v; c \circ \sigma^{-1}) \ge 1 / t_\sigma$, while $\mathrm{diam}_R(G, c \circ \sigma^{-1}) = S^2$ gives $1/t_\sigma \le S^2$, i.e., $t_\sigma \ge 1/S^2$. Since $\frac{1}{|\Gamma|} \sum_{\sigma \in \Gamma} t_\sigma = \sum_e \bar{c}_e (\nabla_e \phi^*)^2 = 1/S^2$, every $t_\sigma$ equals $1/S^2$. Consequently, $R_{\mathrm{eff}}(u, v; c) = 1/t_{\mathrm{id}} = S^2$, so $\phi^*$ is also the harmonic potential for that same extreme pair $(u, v)$ at $c$.

Now apply Kirchhoff's current law to $\phi^*$ at $c$ versus $\bar{c}$:
- Along the stem/bridge edges ($r > 0$), every interior vertex has degree $2$ and carries unit current scaled by $1/S^2$, so $\nabla_e \phi^* \neq 0$ and $c_e / \bar{c}_e = \alpha_{\mathrm{stem}}$ is constant along the stem/bridge.
- On an odd cycle $C_{2m+1}$ with far endpoints $w_1, w_2$, choose an extreme pair $(u, w_1)$ (with $u$ at the stem tip or at a far/antipodal vertex of the other cycle). Under $\phi^*$, the potential drop across the cycle block from $v_0$ to $w_1$ is $R_1 / S^2 = h_{\mathrm{odd}}(m)/S > 0$; along arm 2 + $e_{\mathrm{far}}$ (from $v_0$ to $w_2$ to $w_1$), the potential drops across arm 2 and $e_{\mathrm{far}}$ are the strictly nonzero fractions $z_m/(z_m + 1)$ and $1/(z_m + 1)$ of $h_{\mathrm{odd}}(m)/S$. Hence $\nabla_e \phi^* \neq 0$ on *every* edge of $C_{2m+1}$. At every non-source, non-sink degree-$2$ vertex with nonzero incident gradients, Kirchhoff's current law equates the conductance ratios $c_e / \bar{c}_e$ on the two incident edges: along arm 1 this forces $c_e / \bar{c}_e = \alpha_1$, while along arm 2 *and through the non-terminal degree-$2$ vertex $w_2$* this forces $c_e / \bar{c}_e = \alpha_2$ on arm 2 and on $e_{\mathrm{far}}$. Repeating the same argument for the extreme pair $(u, w_2)$ makes $w_1$ a non-terminal degree-$2$ vertex, forcing $\alpha_1 = c_{\mathrm{far}} / \bar{c}_{\mathrm{far}} = \alpha_2$ (even when $m = 1$, where the arms have no interior vertices). Current conservation at $v_0$ equates the common cycle scale $\alpha_1$ with the bridge scale when $r \ge 1$, while for $r = 0$ both $\Gamma$-averaging and Lemma \ref{lem:coupling} already fix each cycle's budget to $h(L_i)/S$, forcing the mean scale on every cycle to equal $1$. Since $\sum c_e = 1$, all edge ratios equal $1$ when every cycle is odd, proving strict uniqueness $c = c^*$.
- On an even cycle $C_{2m}$, Kirchhoff's law for $(u, w_{\mathrm{anti}})$ forces $c_e / \bar{c}_e = \alpha_1$ on arm 1 and $c_e / \bar{c}_e = \alpha_2$ on arm 2 (since $w_{\mathrm{anti}}$ is the sink, current conservation does not equate $\alpha_1$ and $\alpha_2$ there), while $\Gamma$-averaging and Lemma \ref{lem:coupling} fix the cycle budget to $h(2m)/S$ (even in a mixed $r = 0$ cut-vertex join), forcing $\alpha_1 + \alpha_2 = 2$. Testing the pairs $(u, y_k)$ via (9) restricts $\alpha_1$ to the exact plateau $\bigl[\frac{2(m-1)}{2m-1},\, \frac{2m}{2m-1}\bigr]$.

This establishes both uniqueness on all pure odd-cycle topologies and the exact arm-asymmetry plateau when an even cycle is present, completing the proofs of Theorems \ref{thm:lollipop}, \ref{thm:dumbbell}, and \ref{thm:mechanism}. $\square$

# Verification and formalization {#sec.verify}

The algebraic bounds, uniqueness identities, and finite-graph resistance evaluations have been checked across three independent layers: a scalar formalization in Lean 4, an exact quadratic-field C99 certifier, and 50-digit arbitrary-precision arithmetic.

1. **Lean 4 scalar formalization:** Sixteen scalar algebraic and variational statements are proved in Lean 4 with Mathlib using only standard axioms and zero admissions, covering the exact odd-cycle surd identity (3) and its equality condition, arm Cauchy-Schwarz with equality characterization, the conditional odd- and even-cycle block lower bounds, the stem and bridge coupling inequalities, midpoint and flow-energy convexity, and the odd- and even-cycle perimeter domination bounds. A compact statement-only challenge file matches all 16 compiled signatures; the graph-incidence reduction, cut-point assembly, and Kirchhoff uniqueness steps are proved on paper.
2. **Exact C99 quadratic-field certifier:** Rather than relying on floating-point approximations, the C99 certifier performs exact checked 128-bit integer arithmetic in $\mathbb{Q}(\sqrt{D_1}, \sqrt{D_2})$, inverting the grounded Laplacian via Gauss-Jordan elimination and verifying $\sum c_e = 1$, $c_e > 0$, $R_{\mathrm{eff}}(u, v) \le S^2$ for all pairs, and exact attainment across 16 conductance allocations on 15 benchmark graphs (odd and even lollipops, odd, even, and mixed dumbbells, $r = 0$ cut-vertex joins, and the boundary plateau allocation $\alpha_1 = 2/3$ on $C_4 + P_1$). A paired self-test verifies rejection of five sabotaged mutants: exact zero far-edge conductance, near-zero far-edge conductance, uniform weights, a suboptimal rational allocation on $C_5 + P_1$, and an out-of-plateau allocation $\alpha_1 = 2/3 - 1/100$ on $C_4 + P_1$. Builds across optimization levels and undefined-behavior sanitization produce zero FMA instructions and identical certified outputs.
3. **50-digit numerical and adversarial verification:** Independent 50-digit arbitrary-precision grounded Laplacian inversion agrees with Theorems \ref{thm:lollipop} and \ref{thm:dumbbell} to `< 3.43e-49` across 19 benchmark graphs, standard double-precision pseudoinverse checks match to `< 1e-12`, 10,500 random Dirichlet simplex and local perturbation trials record zero lower-bound violations, and the even-cycle plateau endpoints $\alpha_{\min} = 2(m-1)/(2m-1)$ and $\alpha_{\max} = 2m/(2m-1)$ are verified to `< 1e-48` (with $\pm 10^{-10}$ exterior perturbations strictly larger) for $C_4+P_1$, $C_6+P_1$, and $C_8+P_1$.

Table 1 summarizes the verified lollipop benchmarks alongside the optimal spanning-tree limit over all single-edge cycle cuts, the half-perimeter surrogate, and the uniform conductance baseline.

| Graph | $V$ | $E$ | Exact $\mathrm{diam}_R^*$ | Tree limit | Half-perim. | Uniform $1/\|E\|$ |
|:---|:---:|:---:|---:|---:|---:|---:|
| $C_3 + P_1$ | 4 | 4 | $5.598076211353$ | $6.000000$ | $6.250000$ | $6.666667$ |
| $C_3 + P_2$ | 5 | 5 | $11.330127018922$ | $11.656854$ | $12.250000$ | $13.333333$ |
| $C_5 + P_1$ | 6 | 6 | $11.809475019311$ | $18.000000$ | $12.250000$ | $13.200000$ |
| $C_5 + P_2$ | 7 | 7 | $19.682458365519$ | $24.000000$ | $20.250000$ | $22.400000$ |
| $C_7 + P_1$ | 8 | 8 | $19.874119674649$ | $38.000000$ | $20.250000$ | $21.714286$ |
| $C_9 + P_3$ | 12 | 12 | $55.780388766178$ | $82.000000$ | $56.250000$ | $62.666667$ |
| $C_4 + P_1$ | 5 | 5 | $9.000000000000$ | $11.656854^*$ | $9.000000$ | $10.000000$ |
| $C_6 + P_2$ | 8 | 8 | $25.000000000000$ | $33.970563^*$ | $25.000000$ | $28.000000$ |

: Verified minimax resistance diameters for lollipops against naive baselines. $^*$Minimum over all single-edge-deleted spanning trees of $C_{2m}+P_r$ (achieved by cutting an edge incident to the antipode, yielding 3-leg trees $(1,1,2)$ and $(2,2,3)$ with exact minimax values $(2+\sqrt{2})^2$ and $(3+2\sqrt{2})^2$).

Table 2 reports verified mixed, odd, and even dumbbells, including $r = 0$ cut-vertex joins, together with the exact algebraic field certified in C99 and the number of vertex pairs attaining $S^2$.

| Dumbbell | $V$ | $E$ | Attaining pairs | Exact $\mathrm{diam}_R^*$ | Uniform $1/\|E\|$ | Algebraic field |
|:---|:---:|:---:|:---:|---:|---:|:---|
| $C_3 - P_1 - C_3$ | 6 | 7 | 4 | $13.928203230276$ | $16.333333$ | $\mathbb{Q}(\sqrt{3})$ |
| $C_3 - P_1 - C_5$ | 8 | 9 | 4 | $23.064170273802$ | $25.800000$ | $\mathbb{Q}(\sqrt{3}, \sqrt{15})$ |
| $C_5 - P_1 - C_5$ | 10 | 11 | 4 | $34.491933384830$ | $37.400000$ | $\mathbb{Q}(\sqrt{15})$ |
| $C_4 - P_1 - C_5$ | 9 | 10 | 2 | $29.555441711726$ | $32.000000$ | $\mathbb{Q}(\sqrt{15})$ |
| $C_4 - P_1 - C_6$ | 10 | 11 | 1 | $36.000000000000$ | $38.500000$ | $\mathbb{Q}$ |
| $C_3 \cdot C_3$ ($r=0$) | 5 | 6 | 4 | $7.464101615138$ | $8.000000$ | $\mathbb{Q}(\sqrt{3})$ |
| $C_3 \cdot C_5$ ($r=0$) | 7 | 8 | 4 | $14.459136120026$ | $14.933333$ | $\mathbb{Q}(\sqrt{3}, \sqrt{15})$ |
| $C_4 \cdot C_5$ ($r=0$) | 8 | 9 | 2 | $19.682458365519$ | $19.800000$ | $\mathbb{Q}(\sqrt{15})$ |

: Verified minimax resistance diameters for unified dumbbells ($r \ge 0$), certified exactly in C99 over the stated field and confirmed to 50 digits.

Together, the 16 Lean 4 scalar theorems, exact C99 quadratic-field certifier, and 50-digit numerical suite confirm the bounds of Theorems \ref{thm:lollipop}, \ref{thm:dumbbell}, and \ref{thm:mechanism} across the tested lollipop and dumbbell benchmarks.

# Concluding remarks {#sec.concluding}

We have established the exact unit-budget minimax resistance diameter on every lollipop graph $C_L + P_r$ ($L \ge 3$, $r \ge 1$) and every unified dumbbell graph $C_{L_1} - P_r - C_{L_2}$ ($L_1, L_2 \ge 3$, $r \ge 0$), unifying even, odd, and mixed cycle parities through the single effective half-height function $h(L)$ in (2). The mechanism rests on three coupled facts: reflection averaging reduces the convex minimax problem to symmetric cycle blocks; an odd cycle $C_{2m+1}$ admits a non-bipartite far-edge balance captured by the quadratic-surd identity (3), forcing strictly positive far-edge conductance $c_{\mathrm{far}}^* > 0$; and the quarter-perimeter excess $1/(4z_m) < 1$ is strictly absorbed by the attached stem or partner cycle, ensuring that every pairwise resistance remains dominated by $S^2$.

This sits cleanly beside total effective resistance (Kirchhoff index) minimization [GBS08; ESVJ11]: whereas minimizing the sum of pairwise resistances balances global Laplacian eigenvalues, minimizing the worst-case pairwise resistance on graphs with odd-cycle bottlenecks selects exact algebraic conductance ratios that depend on cycle parity and break uniqueness precisely along even-cycle arm-asymmetry intervals.

With respect to mathematical scope, Theorems \ref{thm:lollipop} and \ref{thm:dumbbell} cover all single-stem lollipops with $r \ge 1$ and all two-cycle dumbbells with $r \ge 0$ under the unit linear conductance sum constraint $\sum c_e = 1$. Isolated odd cycles ($r = 0$ lollipops), graphs with three or more cycles, graphs with two or more chords on a cycle, and nonlinear conductance cost exponents $\sum c_e^p = 1$ ($p \neq 1$) lie outside the scope of the present theorems.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/odd-lollipop-dumbbell-resistance-diameter-minimax (DOI: 10.5281/zenodo.25822595).

All verification artifacts can be reproduced from the repository root:

- **Lean 4 formalization:** From `lean/`, run `lake build`, `lake env lean AxiomsCheck.lean`, and `lean-challenge-check` against `lean/Challenge.lean`.
- **Exact C99 certifier:** Run `bash code/run_c99.sh`, which compiles `code/certify_odd_lollipop.c` with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin` at `-O0`, `-O2`, and `-fsanitize=undefined` (add `C99_WITH_ASAN=1` for AddressSanitizer), checks `FMA=0` via `objdump -d`, verifies byte-identical SHA-256 outputs, and runs `--selftest` paired sabotage controls.
- **Python verification and figures:** Run `python3 code/verify.py` (requires only `numpy` and `mpmath`) and `python3 code/make_figures.py` (requires `numpy` and `matplotlib`).

All verification scripts exit with status zero upon complete pass, and every figure is checked against curve and label collisions.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Arpita Ghosh, Stephen P. Boyd, and Amin Saberi, whose convex optimization framework in *Minimizing Effective Resistance of a Graph*, *SIAM Review* [GBS08], is the starting point of the edge-conductance resistance optimization problem studied here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search, refereeing and drafting.

# References {#sec.refs .unnumbered}

- [BV04] S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
- [Bal26] N. Balić, "Unbounded Cost-Ratio Gaps and Cost-Gain Separation for Greedy Kirchhoff-Index Edge Augmentation," 2026. arXiv:2612.14559.
- [Bho26] O. Bhoite, V. S. Dhuli, S. Werner, and K. Kansanen, "Budget-Constrained Graph Augmentation for Robust Network Design via Kirchhoff Index Minimization," 2026. arXiv:2609.29790.
- [CRRST96] A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky, and P. Tiwari, "The electrical resistance of a graph captures its commute and cover times," *computational complexity* 6 (1996), 312-340. doi:10.1007/BF01270385.
- [DS84] P. G. Doyle and J. L. Snell, *Random Walks and Electric Networks*, Carus Mathematical Monographs 22, Mathematical Association of America, 1984. arXiv:math/0001057.
- [ESVJ11] W. Ellens, F. M. Spieksma, P. Van Mieghem, A. Jamakovic, and R. E. Kooij, "Effective graph resistance," *Linear Algebra and its Applications* 435 (2011), 2491-2506. doi:10.1016/j.laa.2011.02.024.
- [GBS08] A. Ghosh, S. Boyd, and A. Saberi, "Minimizing Effective Resistance of a Graph," *SIAM Review* 50 (2008), 37-66. doi:10.1137/050645452.
- [KR93] D. J. Klein and M. Randić, "Resistance distance," *Journal of Mathematical Chemistry* 12 (1993), 81-95. doi:10.1007/BF01164627.
