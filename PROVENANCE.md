# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | `a76b0d0` | Initial formulation, Lean 4 scalar library, exact C99 certifier, 50-digit checks, figures, paper, and introduction |
| 2026-12-30 | `4ecfb36` | Referee rounds 1-3 fixes: all-cuts spanning-tree baselines, Theorem 3 parity restriction, Rayleigh potential scaling, expanded unformalized inventory, priority credit to `[GBS08, Section 8]`, C99/CFF schema fixes, Figure 1 box padding, and companion intro notation |
| 2026-12-30 | `778a029` | Referee round 4 fixes (all-cuts attribution and nonnegative domain consistency); independent ChatGPT (OpenAI) Round 5 ACCEPT (`CONVERGING: yes`) |
| 2026-12-30 | `e83f2c1` | Gate-compliance updates (`MT-433`, `MT-401`, `MT-416`, `MT-365`, `MT-310`, `MT-282`, `MT-13`, `MT-19`) verified by ChatGPT (OpenAI) Round 6 ACCEPT (`CONVERGING: yes`) |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)` and `ChatGPT (OpenAI)`), checked by an independent cross-family referee.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Thomson and Rayleigh variational principles and flow convexity (Eq. (5)) | cited | Finite-dimensional graph-Laplacian pseudoinverse and flow/potential duality from `[DS84; GBS08]` | ChatGPT (OpenAI) |
| Cut-point additivity across bridges and joints | cited | Graph-Laplacian decomposition at cut-vertices from `[KR93, Lemma E]` | ChatGPT (OpenAI) |
| Lemma 1 (Reflection averaging on `Aut(G)`) | new | Automorphism invariance on general finite graph incidence sets; midpoint convexity lemmas are formalized in Lean 4 | ChatGPT (OpenAI) |
| Block resistance formulas (Eq. (6)) and `R_ja = A_1 A_2 / (A_1 + A_2)` | new | Parallel-series network reduction on `C_{2m+1}` and `C_{2m}` | ChatGPT (OpenAI) |
| Even-cycle block equality (Lemma 3) and plateau bound (Eq. (9)) | new | General-`m` vertex resistance formula on `C_{2m}`; certified for `m = 2` in C99 and `m = 2, 3, 4` to 50 digits in Python | ChatGPT (OpenAI) |
| Lemma 4 (Stem/bridge coupling equality characterization) | new | Inequality is formalized in Lean 4 (`lollipop_lower_bound`, `dumbbell_lower_bound`); equality forcing from `sum s_k^{-1} + R_i = W^2` is proved on paper | ChatGPT (OpenAI) |
| Full vertex-pair classification and bridge-interior bounds | new | Discrete graph-distance indexing across stem, bridge, joint-to-cycle, and intra-cycle vertex pairs | ChatGPT (OpenAI) |
| Kirchhoff current-law uniqueness step in Theorems 1 and 2 | new | Degree-2 harmonic potential propagation across graph cut-vertices and cycle arms | ChatGPT (OpenAI) |
| Spanning-tree comparison bounds `R_tree` and isolated-cycle bound `m(m+1)` | new | Optimal 3-leg spider cuts across `C_L + P_r` and cyclic symmetry on `C_{2m+1}` | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited (proof bodies and intermediate estimates checked): `[GBS08]` (`doi:10.1137/050645452`, Section 8 p. 65 and barbell/symmetry sections), `[ESVJ11]` (`doi:10.1016/j.laa.2011.02.024`, Eq. 14 and Section 3.6), `[CRRST96]` (`doi:10.1007/BF01270385`, Theorems 2.2 and 2.4), `[KR93]` (`doi:10.1007/BF01164627`, Lemma E), `[DS84]` (`arXiv:math/0001057`, Section 1.3), `[Bal26]` (`arXiv:2612.14559`, Section 5), `[Bho26]` (`arXiv:2609.29790`, Theorems 5 and 7).
- Scope note: Inspected full proof bodies and intermediate estimates of the seven cited works, not merely title/abstract keyword searches.
- Verdict: CLEAR. `[GBS08, Section 8, p. 65]` notes that minimizing maximum pair resistance over nonnegative conductances summing to one can be cast as a convex SDP, while its closed-form symmetry and barbell calculations treat total effective resistance (Kirchhoff index). None of the audited works establishes the closed-form quadratic-surd minimax resistance diameter formula on odd-cycle lollipops or unified odd/even/mixed dumbbells.
