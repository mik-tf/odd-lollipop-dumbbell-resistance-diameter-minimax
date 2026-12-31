# Exact Resistance Diameter Minimax on Odd/Even Lollipops and Unified Dumbbells Under Unit Conductance Budget

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822595](https://doi.org/10.5281/zenodo.25822595))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822595.svg)](https://doi.org/10.5281/zenodo.25822595)

For any connected graph $G = (V, E)$, the resistance diameter $\mathrm{diam}_R(G, c) = \max_{u, v \in V} R_{\mathrm{eff}}(u, v; c)$ measures the worst-case effective electrical resistance across positive edge conductances summing to one. We determine the exact minimax resistance diameter on all odd-cycle and even-cycle lollipops $C_L + P_r$ ($L \ge 3$, $r \ge 1$) and all unified odd, even, and mixed dumbbells $C_{L_1} - P_r - C_{L_2}$ ($L_1, L_2 \ge 3$, $r \ge 0$, including the cut-vertex join $r = 0$).

## Main results

- **Cycle effective half-height.** Define $h(2m) = m$ for even cycles ($m \ge 2$) and $h(2m+1) = (1 + \sqrt{4m^2 - 1})/2$ for odd cycles ($m \ge 1$).
- **Lollipops.** On $C_L + P_r$ ($r \ge 1$), the exact minimax resistance diameter is $(r + h(L))^2$. On odd cycles $C_{2m+1} + P_r$, the unique minimizer assigns $1/(r + h(2m+1))$ to each stem edge, $m/(d(r + h(2m+1)))$ to each of the $2m$ arm edges, and strictly positive conductance $z/(d(r + h(2m+1))) > 0$ to the far edge, where $d = \sqrt{4m^2 - 1}$ and $z = (d - 1)/2$. This strictly beats every zero-far-edge spanning-tree limit and the half-perimeter surrogate $(r + m + 1/2)^2$.
- **Unified dumbbells.** On $C_{L_1} - P_r - C_{L_2}$ ($r \ge 0$), the exact minimax resistance diameter is $(r + h(L_1) + h(L_2))^2$, uniquely attained whenever both cycles are odd.
- **Even-cycle plateaus.** Whenever an even cycle $C_{2m}$ is present, the symmetric allocation attains the minimum while arm conductances admit a compact flat plateau parameterized by $\alpha_1 \in [2(m-1)/(2m-1), 2m/(2m-1)]$.

The theorems cover single-stem lollipops ($r \ge 1$) and two-cycle dumbbells ($r \ge 0$) under the linear unit conductance sum constraint $\sum c_e = 1$; isolated odd cycles ($r = 0$ lollipops), graphs with three or more cycles, multi-chord cycle networks, and nonlinear conductance budgets lie outside scope.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `odd-lollipop-dumbbell-resistance-diameter-minimax.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | a plain-language introduction |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`OddLollipopMinimax` and `Challenge.lean`) |
| `code/` | zero-libm exact-field C99 certifier, 50-digit verification, and figure generator |
| `figures/` | the two figures as PNG |
| `results/` | outputs of the C99, Python, boundary-scan, and Lean checks, and checksums |
| `PROVENANCE.md` | how the research paper was built, audited, and verified |

## Verification

```
pip install -r code/requirements.txt
make -B check   # forces C99 (-O0 == -O2 == UBSan, FMA=0, selftest) and 50-digit Python checks
make figures    # redraws the figures
make pdf        # compiles the research paper and introduction PDFs
make lean       # builds the Lean 4 scalar proof library
```

The Lean 4 library `OddLollipopMinimax` builds with zero `sorry`s and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and its 16 scalar algebraic and variational statements (surd identity, arm Cauchy-Schwarz, conditional block bounds, stem/bridge coupling, and perimeter domination) are audited against `lean/Challenge.lean`; the graph-Laplacian reduction, cut-point assembly, and Kirchhoff uniqueness proofs live on paper. The C99 certifier verifies exact $\mathbb{Q}(\sqrt{D_1}, \sqrt{D_2})$ grounded-Laplacian attainment across 16 conductance allocations on 15 benchmark graphs and 5 paired sabotage controls (`C99_WITH_ASAN=1` adds AddressSanitizer).

## Cite as

Michaël Perreault, *Exact Resistance Diameter Minimax on Odd/Even Lollipops and Unified Dumbbells Under Unit Conductance Budget*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
