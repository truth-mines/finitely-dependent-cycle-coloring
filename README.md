# Symmetric Finitely Dependent Proper Colorings of Cycles and the Mallows Cycle Analogue

Standalone Lean 4.35.0 formalization over Mathlib resolving the Mallows cycle-analogue open
problem posed by Alexander E. Holroyd, Tom Hutchcroft, and Avi Levy in *Finitely dependent cycle
coloring* (*Electronic Communications in Probability* **23** (2018), Paper No. 64, §6, Problem 1,
p. 11, [DOI `10.1214/18-ECP118`](https://doi.org/10.1214/18-ECP118),
[`arXiv:1707.09374v1`](https://arxiv.org/abs/1707.09374), §6, Open Problem (i), p. 13), using the
Mallows coloring marginals of Holroyd, Hutchcroft, and Levy, *Mallows permutations and finite
dependence* (*The Annals of Probability* **48** (2020), no. 1, 343–379,
[DOI `10.1214/19-AOP1363`](https://doi.org/10.1214/19-AOP1363),
[`arXiv:1706.09526v1`](https://arxiv.org/abs/1706.09526), §2–§3).

## Main Results (`Challenge.lean`)

The length of a word `w : List α` is the cycle size $n = |w|$. Although §6(i) is posed for cycle
lengths $n \ge 3$, both theorems hold uniformly for all $n \ge 2$ (reading the 2-cycle edge in both
directions), and hence for all $n \ge 3$.

| Audited Lean theorem (`Challenge.lean`) | Statement |
| :--- | :--- |
| `CycleColoring.one_dependent_cycles` | For every $q \ge 5$, there exist $p, c : \mathrm{List}\,(\mathrm{Fin}\,q) \to \mathbb{R}$ satisfying `CycleLaws p c`: a dihedral- and $S_q$-invariant family of one-dependent proper $q$-colorings across all cycles $n \ge 2$ with common marginals $c$ on contiguous intervals leaving at least $1$ unobserved site on the cycle ($|w| + 1 \le n$, and jointly across intervals separated by at least $1$ unobserved site). |
| `CycleColoring.mallows_k_dependent_cycles` | For every $k \ge 1$ and $q \ge 3$ with $2(k + 1) < q k$ (including $(1, 5)$, $(2, 4)$, $(3, 3)$), there exist $t \in (0, 1)$ solving $q t [k]_t = (1 + t)[k + 1]_t$ and $p : \mathrm{List}\,(\mathrm{Fin}\,q) \to \mathbb{R}$ satisfying `KCycleLaws k p (mallowsColoring q t)`: dihedral- and $S_q$-invariant $k$-dependent proper $q$-colorings of all cycles $n \ge 2$ whose marginals on contiguous intervals leaving at least $k$ unobserved sites on the cycle ($|w| + k \le n$, and jointly across intervals separated by gaps of at least $k$ unobserved sites) equal $P^{\mathrm{col}}_{t, q}(w) = B_t(w) / Z(t, q, |w|)$. |

All 10 pure definitions (`marginal`, `qInt`, `invCount`, `IsProperBuilding`, `buildingNumber`,
`mallowsPartition`, `mallowsColoring`, `sumGap`, `kmarginal`, `cycleLength`) and both headline
theorems are explicitly listed in `comparator.json`; the two inductive structures (`CycleLaws`,
`KCycleLaws`) are compared transitively through the theorem statements.

## Proof Architecture (`CycleColoringImpl/`)

All 14 internal modules under `CycleColoringImpl/Results/CycleColoring/` are self-contained over
Mathlib and carry over the exact transitive closure of `TruthMines.Results.CycleColoring.Solution`:

| Module | Role |
| :--- | :--- |
| `Statement.lean` | Internal definitions matching `Challenge.lean`. |
| `Series.lean`, `Recursion.lean` | Real noncommutative word series algebra `Series α`, homogeneous degree scaling, triangular recursion solver (`Triangular.solve` / `unique`), and series inversion. |
| `Interval.lean`, `Translation.lean`, `Substitution.lean`, `Gap.lean` | General `Tuning q` ($0 < t < 1$), $k = 1$ tuning (`exists_tuning` for $q \ge 5$), fractional-linear translation `trans` (`untranslate_eqn`), letter expansion `expand`, $S_q$-invariance, and $k = 1$ cycle gap factorization (`marginal_cycle`). |
| `Cyclic.lean`, `Positivity.lean` | Euler-log cycle trace `cyc` on `cyclicSeries`, matrix conjugation expansion (`InvPair`, `Bmat`), nonnegativity (`cyc_cyclicSeries_nonneg`), proper-coloring support (`cyc_cyclicSeries_proper`), and strict positivity of the cycle normalizing constant $Z_{\mathrm{cyc}}(n) > 0$ for all $q \ge 3$ and $n \ge 2$ (`sum_cyc_cyclicSeries_pos`). |
| `MallowsPerm.lean`, `MallowsBuilding.lean` | $t$-factorials/`t`-binomials, Mallows tuning existence (`exists_mallows_tuning` for $2(k+1) < qk$), building-number recurrences (`buildingNumber_rec`, `buildingNumber_rec_sub`), one-site consistency (`sum_buildingNumber_snoc` / `cons`), partition positivity (`mallowsPartition_pos`), tuned partition formula (`mallowsPartition_tuned`), and line $k$-gap factorization (`sum_mallowsColoring_k_gap`). |
| `MallowsSeries.lean`, `KGap.lean` | Skew-derivation `Lt`, universal series solution `solves_Cmal`, degree proportionality `cf_solves_mallows`, untranslated series `Chat` with single-block factorization (`Chat_single_block`) and `none^k` cancellation (`Chat_vanish_none_k`), cycle $k$-gap factorization (`kmarginal_cycle`), and `mallows_k_cycle_laws`. |
| `Solution.lean` | Proves `one_dependent_cycles` and `mallows_k_dependent_cycles`, bridged directly by `Solution.lean` at the repository root. |

## Building and Verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

Both headline theorems in `Solution.lean` depend only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry` in the verified `Solution` development
(`Challenge.lean` contains only the deliberate Comparator theorem placeholders), zero
`native_decide`, and zero `_private` constants in `Challenge.lean`.

## Provenance and License

Adapted from `tomato414941/truth-mines` (`TruthMines/Results/CycleColoring` at commit
`d757277106f188caf9a0363edda7b6af52a6d2eb`, PR `#1375` and PR `#1397`). Released under the MIT
License (`LICENSE`).
