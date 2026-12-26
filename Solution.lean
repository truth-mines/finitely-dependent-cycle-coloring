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
import CycleColoringImpl.Results.CycleColoring.Solution

/-!
# Solution module matching `Challenge.lean`

Repeats the exact audited Mathlib-only definitions and structures from `Challenge.lean` and proves
both headline theorems by delegating to `CycleColoringImpl.Results.CycleColoring.Solution`.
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

end CycleColoring

end

namespace CycleColoring

private theorem marginal_eq {α : Type} [Fintype α] (p : List α → ℝ) :
    ∀ (u : List α) (blocks : List (List α)),
      marginal p u blocks = CycleColoringImpl.Results.CycleColoring.marginal p u blocks
  | _, [] => rfl
  | u, w :: ws => by
    simp only [marginal, CycleColoringImpl.Results.CycleColoring.marginal]
    exact Finset.sum_congr rfl fun i _ => marginal_eq p (u ++ i :: w) ws

private theorem sumGap_eq {α : Type} [Fintype α] (p q : List α → ℝ) (hpq : ∀ x, p x = q x) :
    ∀ (g : ℕ) (u v : List α),
      sumGap p g u v = CycleColoringImpl.Results.CycleColoring.sumGap q g u v
  | 0, u, v => hpq (u ++ v)
  | g + 1, u, v => by
    simp only [sumGap, CycleColoringImpl.Results.CycleColoring.sumGap]
    exact Finset.sum_congr rfl fun i _ => sumGap_eq p q hpq g (u ++ [i]) v

private theorem kmarginal_eq {α : Type} [Fintype α] (p : List α → ℝ) :
    ∀ (u : List α) (blocks : List (ℕ × List α)),
      kmarginal p u blocks = CycleColoringImpl.Results.CycleColoring.kmarginal p u blocks
  | _, [] => rfl
  | u, (g, w) :: ws => by
    simp only [kmarginal, CycleColoringImpl.Results.CycleColoring.kmarginal]
    exact sumGap_eq _ _ (fun pref => kmarginal_eq p pref ws) g u w

private theorem cycleLength_eq {α : Type} :
    ∀ (blocks : List (ℕ × List α)),
      cycleLength blocks = CycleColoringImpl.Results.CycleColoring.cycleLength blocks
  | [] => rfl
  | (g, w) :: ws => by
    simp only [cycleLength, CycleColoringImpl.Results.CycleColoring.cycleLength, cycleLength_eq ws]

private theorem buildingNumber_eq {α : Type} (t : ℝ) (w : List α) :
    buildingNumber t w = CycleColoringImpl.Results.CycleColoring.buildingNumber t w := by
  unfold buildingNumber CycleColoringImpl.Results.CycleColoring.buildingNumber
  refine Finset.sum_congr (by ext σ; simp) fun σ _ => ?_
  have hiff : IsProperBuilding σ w.get ↔
      CycleColoringImpl.Results.CycleColoring.IsProperBuilding σ w.get := Iff.rfl
  by_cases h : IsProperBuilding σ w.get
  · have h' := hiff.mp h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' := mt hiff.mpr h
    simp only [h, h', ↓reduceIte]

private theorem mallowsColoring_eq (q : ℕ) (t : ℝ) (w : List (Fin q)) :
    mallowsColoring q t w = CycleColoringImpl.Results.CycleColoring.mallowsColoring q t w := by
  unfold mallowsColoring CycleColoringImpl.Results.CycleColoring.mallowsColoring
    mallowsPartition CycleColoringImpl.Results.CycleColoring.mallowsPartition
  have hnum : buildingNumber t w =
      CycleColoringImpl.Results.CycleColoring.buildingNumber t w :=
    buildingNumber_eq t w
  have hden :
      (∑ v : Fin w.length → Fin q, buildingNumber t (List.ofFn v)) =
      (∑ v : Fin w.length → Fin q,
        CycleColoringImpl.Results.CycleColoring.buildingNumber t (List.ofFn v)) :=
    Finset.sum_congr rfl fun v _ => buildingNumber_eq t (List.ofFn v)
  rw [hnum, hden]

public theorem one_dependent_cycles :
    ∀ (q : ℕ), 5 ≤ q → ∃ p c : List (Fin q) → ℝ, CycleLaws p c := by
  intro q hq
  obtain ⟨p, c, h⟩ := CycleColoringImpl.Results.CycleColoring.one_dependent_cycles q hq
  exact ⟨p, c,
    { empty := h.empty
      nonneg := h.nonneg
      rotate := h.rotate
      reverse := h.reverse
      proper := h.proper
      symmetric := h.symmetric
      independent := fun blocks hlen => by
        rw [marginal_eq]
        exact h.independent blocks hlen }⟩

public theorem mallows_k_dependent_cycles :
    ∀ (k q : ℕ), 1 ≤ k → 3 ≤ q → 2 * (k + 1) < q * k →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t ∧
        ∃ p : List (Fin q) → ℝ, KCycleLaws k p (mallowsColoring q t) := by
  intro k q hk hq hbound
  obtain ⟨t, ht0, ht1, htune, p, h⟩ :=
    CycleColoringImpl.Results.CycleColoring.mallows_k_dependent_cycles k q hk hq hbound
  exact ⟨t, ht0, ht1, htune, p,
    { empty := by rw [mallowsColoring_eq]; exact h.empty
      nonneg := h.nonneg
      total := h.total
      rotate := h.rotate
      reverse := h.reverse
      proper := h.proper
      symmetric := h.symmetric
      independent := fun blocks hgap hlen => by
        rw [kmarginal_eq]
        rw [cycleLength_eq] at hlen
        simpa only [mallowsColoring_eq] using h.independent blocks hgap hlen }⟩

end CycleColoring
