module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-!
# Symmetric Finitely Dependent Proper Colorings of Cycles and the Mallows Cycle Analogue

Self-contained Mathlib-only problem statement for the Palomar submission.

Holroyd, Hutchcroft, and Levy, *Finitely dependent cycle coloring* (*Electron. Commun. Probab.*
**23** (2018), Paper No. 64, §6, Problem 1, p. 11; `arXiv:1707.09374v1`, §6, Open Problem (i),
p. 13), asked for a cycle analogue of the finitely dependent Mallows coloring process of
Holroyd, Hutchcroft, and Levy, *Mallows permutations and finite dependence* (*Ann. Probab.* **48**
(2020), no. 1, 343–379; `arXiv:1706.09526v1`, §2–§3).

The length of a word `w : List α` is the cycle size `n = w.length`. Although §6(i) is posed for
cycle lengths `n ≥ 3`, both theorems hold uniformly for all `n ≥ 2` (with the 2-cycle edge read
in both directions), and hence in particular for all `n ≥ 3`.

Headline theorems:
1. `one_dependent_cycles`: for every `q ≥ 5`, there exist dihedral- and color-symmetric
   one-dependent proper `q`-colorings of all cycles (`n ≥ 2`) with common marginals `c` on
   contiguous intervals leaving at least one unobserved site on the cycle (`|w| + 1 ≤ n`).
2. `mallows_k_dependent_cycles`: for every `k ≥ 1` and `q ≥ 3` satisfying `2 * (k + 1) < q * k`
   (including `(1, 5)`, `(2, 4)`, `(3, 3)`), there exist `t ∈ (0, 1)` solving the Mallows tuning
   equation `q * t * [k]_t = (1 + t) * [k + 1]_t` and dihedral- and color-symmetric `k`-dependent
   proper `q`-colorings of all cycles (`n ≥ 2`) whose marginals on contiguous intervals leaving at
   least `k` unobserved sites on the cycle (`|w| + k ≤ n`, and jointly across intervals separated by
   gaps of length at least `k`) equal the Mallows coloring law `mallowsColoring q t`.
-/

@[expose] public section

namespace CycleColoring

variable {α : Type} [Fintype α]

/-- Cylinder weight after summing over single missing sites in cyclic order.
The prefix is used only to accumulate the completed part of the word. -/
noncomputable def marginal (p : List α → ℝ) : List α → List (List α) → ℝ
  | u, [] => p u
  | u, w :: ws => ∑ i : α, marginal p (u ++ i :: w) ws

/-- A single dihedral- and color-invariant family of one-dependent proper colorings across all
cycle sizes `n ≥ 2`. The `independent` field expresses one-dependence in joint cylinder form; in
particular, taking `blocks = List.replicate n []` with `empty : c [] = 1` yields total mass `1`
on every cycle of size `n ≥ 2`. -/
structure CycleLaws (p c : List α → ℝ) : Prop where
  empty : c [] = 1
  nonneg (w) : 0 ≤ p w
  rotate (i w) : p (i :: w) = p (w ++ [i])
  reverse (w) : p w.reverse = p w
  proper (i w) : p (i :: i :: w) = 0
  symmetric (e : Equiv.Perm α) (w) : p (w.map e) = p w
  independent (blocks : List (List α))
      (h : 2 ≤ blocks.length + blocks.flatten.length) :
    marginal p [] blocks = (blocks.map c).prod

/-- The `t`-integer `[m]_t = 1 + t + ⋯ + t^{m - 1}`. -/
def qInt (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, t ^ j

/-- Inversion count `#{ (i, j) ∈ [n]² | i < j ∧ σ j < σ i }` of `σ ∈ S_n`. -/
def invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- Proper building relation `σ ⊢ w` of Holroyd–Hutchcroft–Levy (`arXiv:1706.09526v1`, §2):
for every arrival threshold `m`, the subword `(w_i : σ(i) ≤ m)` has no adjacent equal colors. -/
def IsProperBuilding {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → α) : Prop :=
  ∀ m : Fin n,
    (((List.finRange n).filter fun i => decide (σ i ≤ m)).map w).IsChain (· ≠ ·)

/-- Building number `B_t(w) = ∑_{σ ∈ S_{|w|}} 1[σ ⊢ w] t^{inv(σ)}` (`arXiv:1706.09526v1`, §3). -/
noncomputable def buildingNumber (t : ℝ) (w : List α) : ℝ :=
  letI := Classical.propDecidable
  ∑ σ : Equiv.Perm (Fin w.length),
    if IsProperBuilding σ w.get then t ^ invCount σ else 0

/-- Partition function `Z(t, q, n) = ∑_{w ∈ [q]^n} B_t(w)` (`arXiv:1706.09526v1`, §3). -/
noncomputable def mallowsPartition (q : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin q, buildingNumber t (List.ofFn w)

/-- Finite-interval marginal `P^{col}_{t, q}(w) = B_t(w) / Z(t, q, |w|)` of the
Holroyd–Hutchcroft–Levy Mallows coloring process (`arXiv:1706.09526v1`, §3, eq. (8)). -/
noncomputable def mallowsColoring (q : ℕ) (t : ℝ) (w : List (Fin q)) : ℝ :=
  buildingNumber t w / mallowsPartition q t w.length

/-- Sum a word weight over `g` consecutive unspecified sites inserted between `u` and `v`. -/
noncomputable def sumGap (p : List α → ℝ) : ℕ → List α → List α → ℝ
  | 0, u, v => p (u ++ v)
  | g + 1, u, v => ∑ i : α, sumGap p g (u ++ [i]) v

/-- Joint cylinder weight on a cycle after summing over a run of `g` unspecified sites
preceding each observed interval `w` in `(g, w) :: ws`. -/
noncomputable def kmarginal (p : List α → ℝ) : List α → List (ℕ × List α) → ℝ
  | u, [] => p u
  | u, (g, w) :: ws => sumGap (fun pref => kmarginal p pref ws) g u w

/-- Total cycle length `(g₁ + |w₁|) + ⋯ + (gₘ + |wₘ|)` of a gap-and-interval specification. -/
def cycleLength : List (ℕ × List α) → ℕ
  | [] => 0
  | (g, w) :: ws => g + w.length + cycleLength ws

/-- A single dihedral- and color-invariant family of `k`-dependent proper colorings across
all cycle sizes `n ≥ 2` (in particular all `n ≥ 3`) with common interval marginal `c`.
Each entry `(g, w)` of `blocks` specifies `g ≥ k` consecutive unspecified sites followed by
an observed interval `w` in cyclic order. -/
structure KCycleLaws (k : ℕ) (p c : List α → ℝ) : Prop where
  empty : c [] = 1
  nonneg (w) : 0 ≤ p w
  total (n : ℕ) (hn : 2 ≤ n) : (∑ w : Fin n → α, p (List.ofFn w)) = 1
  rotate (i w) : p (i :: w) = p (w ++ [i])
  reverse (w) : p w.reverse = p w
  proper (i w) : p (i :: i :: w) = 0
  symmetric (e : Equiv.Perm α) (w) : p (w.map e) = p w
  independent (blocks : List (ℕ × List α))
      (hgap : ∀ b ∈ blocks, k ≤ b.1)
      (hlen : 2 ≤ cycleLength blocks) :
    kmarginal p [] blocks = (blocks.map fun b => c b.2).prod

/-- For every `q ≥ 5`, there exist dihedral- and color-symmetric one-dependent proper
`q`-colorings of all cycles (`n ≥ 2`), with common marginals on contiguous intervals leaving at
least one unobserved site on the cycle (`|w| + 1 ≤ n`). -/
theorem one_dependent_cycles :
    ∀ (q : ℕ), 5 ≤ q → ∃ p c : List (Fin q) → ℝ, CycleLaws p c := by
  sorry

/-- Affirmative resolution of the Mallows cycle-analogue question in Holroyd, Hutchcroft,
and Levy (*Electron. Commun. Probab.* **23** (2018), Paper No. 64, §6, Problem 1;
`arXiv:1707.09374v1`, §6, Open Problem (i)): for every `k ≥ 1` and `q ≥ 3` with
`2 * (k + 1) < q * k`, there exist `t ∈ (0, 1)` solving the Mallows tuning equation
`q * t * [k]_t = (1 + t) * [k + 1]_t` and dihedral- and color-symmetric `k`-dependent proper
`q`-colorings of all cycles (`n ≥ 2`, hence all `n ≥ 3`) whose marginals on contiguous intervals
leaving at least `k` unobserved sites on the cycle (`|w| + k ≤ n`, and jointly across intervals
separated by gaps of length at least `k`) equal `mallowsColoring q t`. -/
theorem mallows_k_dependent_cycles :
    ∀ (k q : ℕ), 1 ≤ k → 3 ≤ q → 2 * (k + 1) < q * k →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t ∧
        ∃ p : List (Fin q) → ℝ, KCycleLaws k p (mallowsColoring q t) := by
  sorry

end CycleColoring
