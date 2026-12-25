module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Copyright (c) 2026 Gonzalo Olivares Velázquez.
Lean code and modifications by G. Du are licensed under Apache-2.0 (see LICENSE).
Upstream CH96a code by Anders Houlberg is licensed under MIT (see LICENSE-MIT).
Upstream FeedbackFiveSixths by Gonzalo Olivares Velázquez is licensed under Apache-2.0.
-/

public import CH96a.FeedbackFiveSixths
public import CH96a.FinitePullback
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Upgraded `β(D) ≤ (5/6) γ(D)` Feedback Arc Set Bound & Cone Positivity

Adapts `FiveSixths.exists_rank` (Apache-2.0, Gonzalo Olivares Velázquez) into the exact
`CH96a` `Finset` / `ℝ` signature:
1. `css56_feedback_arc_set`: `12 * #{backward arcs} ≤ 5 * #{ordered distinct non-adjacent pairs}`.
2. `css56_minOutDeg_sq_le_with_replacement`: `6 * (d * d) ≤ 5 * #{(a, b) ∈ S × S | ¬ E a b ∧ ¬ E b a}`.
3. `css56_cone_sum_nonneg`: for every `p, w, μ : ℕ` with `μ * μ ≤ 4 * p * w`,
   `0 ≤ ∑ a, ∑ b, (5 * p * m + 6 * (if F0 a ∧ F0 b ∧ ¬ E a b ∧ ¬ E b a then w * m else 0) + 6 * μ * ((if S2 a then m else 0) - d))`.
-/

@[expose] public section

namespace CH96a

open scoped BigOperators

section CSSFiveSixths

variable {V : Type*} [DecidableEq V]

/-- `FiveSixths.exists_rank` bridged into exact `Nat` `Finset` cardinalities:
`12 * #{backward arcs} ≤ 5 * #{ordered distinct non-adjacent pairs}` (i.e. `β(D) ≤ (5/6) γ(D)`). -/
theorem css56_feedback_arc_set
    (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (S : Finset V) :
    ∃ ρ : V → ℕ,
      12 * ((S ×ˢ S).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)).card ≤
        5 * ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card := by
  classical
  have hirr : ∀ u, ¬ E u u := fun u h => hE u u h h
  obtain ⟨r, hr⟩ := FiveSixths.exists_rank hirr hE h3 S
  refine ⟨r, ?_⟩
  have hbad : FiveSixths.bad E r S =
      (((S ×ˢ S).filter (fun p => E p.1 p.2 ∧ r p.2 ≤ r p.1)).card : ℝ) := by
    unfold FiveSixths.bad FiveSixths.e FiveSixths.ind
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Nat.cast_sum,
               Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : E a b ∧ r b ≤ r a <;> simp [h]
  have hnad : FiveSixths.e (FiveSixths.Nad E) S S =
      (((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card : ℝ) := by
    unfold FiveSixths.e FiveSixths.Nad FiveSixths.ind
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Nat.cast_sum,
               Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a ≠ b ∧ ¬ E a b ∧ ¬ E b a <;> simp [h]
  rw [hbad, hnad] at hr
  exact_mod_cast hr

/-- Upgraded degree-squared bound: `6 * d * (d + 1) ≤ 5 * #{ordered distinct non-adjacent pairs}`. -/
theorem css56_minOutDeg_sq_le_five_gamma
    (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (S : Finset V) (hSne : S.Nonempty) (d : ℕ)
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (fun w => E u w)).card) :
    6 * (d * (d + 1)) ≤
      5 * ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card := by
  classical
  obtain ⟨ρ, hρ⟩ := css56_feedback_arc_set E hE h3 S
  suffices hback : ∀ (T : Finset V) (m : ℕ), m ≤ T.card →
      (∀ u ∈ T, m ≤ (T.filter (fun w => E u w)).card) →
      m * (m + 1) ≤ 2 * ((T ×ˢ T).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)).card by
    have hd_le : d ≤ S.card := by
      rcases hSne with ⟨u0, hu0⟩
      exact (hdeg u0 hu0).trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hb := hback S d hd_le hdeg
    omega
  intro T m hmT hdegT
  clear hE h3 hρ hSne S d hdeg
  induction m generalizing T with
  | zero => simp
  | succ d ih =>
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huT, huMax⟩ : ∃ u ∈ T, ∀ x ∈ T, ρ x ≤ ρ u := by
      obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup T hTne ρ
      exact ⟨u, hu, fun x hx => heq ▸ Finset.le_sup (f := ρ) hx⟩
    let T' := T.erase u
    have hdeg' : ∀ x ∈ T', d ≤ (T'.filter (fun w => E x w)).card := by
      intro x hx
      have hxT : x ∈ T := Finset.mem_of_mem_erase hx
      have h1 : d + 1 ≤ (T.filter (fun w => E x w)).card := hdegT x hxT
      have hsub : T.filter (fun w => E x w) ⊆ insert u (T'.filter (fun w => E x w)) := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        by_cases hwu : w = u
        · exact hwu ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hw.1⟩, hw.2⟩)
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le u (T'.filter (fun w => E x w))
      omega
    have hT'_card : d ≤ T'.card := by
      rw [Finset.card_erase_of_mem huT]; omega
    have hih := ih T' hT'_card hdeg'
    let backT := (T ×ˢ T).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)
    let backT' := (T' ×ˢ T').filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)
    let outU := (T.filter (fun w => E u w)).image (fun w => (u, w))
    have hsub : backT' ∪ outU ⊆ backT := by
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_union.mp hxy with h1 | h2
      · simp only [backT', backT, Finset.mem_filter, Finset.mem_product] at h1 ⊢
        exact ⟨⟨Finset.mem_of_mem_erase h1.1.1, Finset.mem_of_mem_erase h1.1.2⟩, h1.2⟩
      · simp only [outU, Finset.mem_image, Finset.mem_filter] at h2
        rcases h2 with ⟨w, ⟨hwT, hEuw⟩, heq⟩
        cases heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huT, hwT⟩, hEuw, huMax y hwT⟩
    have hdisj : Disjoint backT' outU := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [backT', Finset.mem_filter, Finset.mem_product] at h1
      simp only [outU, Finset.mem_image] at h2
      rcases h2 with ⟨w, _, heq⟩
      exact (Finset.mem_erase.mp h1.1.1).1 (congrArg Prod.fst heq).symm
    have hout_card : d + 1 ≤ outU.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
      exact hdegT u huT
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hmul : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
    change (d + 1) * (d + 1 + 1) ≤ 2 * backT.card
    change d * (d + 1) ≤ 2 * backT'.card at hih
    omega

/-- With-replacement `β = 5/6` version: `6 * (d * d) ≤ 5 * #{(a, b) ∈ S × S | ¬ E a b ∧ ¬ E b a}`. -/
theorem css56_minOutDeg_sq_le_with_replacement
    (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (S : Finset V) (hSne : S.Nonempty) (d : ℕ)
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (fun w => E u w)).card) :
    6 * (d * d) ≤ 5 * ((S ×ˢ S).filter (fun p => ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card := by
  have h1 := css56_minOutDeg_sq_le_five_gamma E hE h3 S hSne d hdeg
  have hsub : (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1) ⊆
      (S ×ˢ S).filter (fun p => ¬ E p.1 p.2 ∧ ¬ E p.2 p.1) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  have h2 := Finset.card_le_card hsub
  have h3' : d * d ≤ d * (d + 1) := Nat.mul_le_mul_left d (Nat.le_succ d)
  omega

/-- Exact `β = 5/6` AM–GM quadratic inequality:
for `μ² ≤ 4 p w` and `6 * d₀² ≤ 5 * chi`, we have
`0 ≤ 5 * p * m² + 6 * w * chi - 6 * μ * m * d₀`. -/
theorem css56_amgm_quad {p w μ m d0 chi : ℕ}
    (hamgm : μ * μ ≤ 4 * p * w) (hchi : 6 * (d0 * d0) ≤ 5 * chi) :
    (0 : ℤ) ≤ 5 * (p : ℤ) * (m : ℤ) * (m : ℤ) + 6 * (w : ℤ) * (chi : ℤ) -
      6 * (μ : ℤ) * (m : ℤ) * (d0 : ℤ) := by
  have h1 : (μ : ℤ) * (μ : ℤ) ≤ 4 * (p : ℤ) * (w : ℤ) := by exact_mod_cast hamgm
  have h2 : 6 * ((d0 : ℤ) * (d0 : ℤ)) ≤ 5 * (chi : ℤ) := by exact_mod_cast hchi
  have hscaled : 0 ≤ 25 * (p : ℤ) * (m : ℤ) * (m : ℤ) + 36 * (w : ℤ) * (d0 : ℤ) * (d0 : ℤ) -
      30 * (μ : ℤ) * (m : ℤ) * (d0 : ℤ) := by
    by_cases hp : p = 0
    · subst hp
      have hμ0 : μ = 0 := by nlinarith
      subst hμ0
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, sub_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg d0)) (Nat.cast_nonneg d0)
    · have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      have hsq : 0 ≤ (5 * (p : ℤ) * (m : ℤ) - 3 * (μ : ℤ) * (d0 : ℤ)) ^ 2 := sq_nonneg _
      have hdisc : 0 ≤ (36 * (p : ℤ) * (w : ℤ) - 9 * (μ : ℤ) * (μ : ℤ)) * ((d0 : ℤ) * (d0 : ℤ)) :=
        mul_nonneg (by nlinarith) (mul_self_nonneg _)
      have hcomb : (p : ℤ) * (25 * (p : ℤ) * (m : ℤ) * (m : ℤ) + 36 * (w : ℤ) * (d0 : ℤ) * (d0 : ℤ) -
          30 * (μ : ℤ) * (m : ℤ) * (d0 : ℤ)) =
          (5 * (p : ℤ) * (m : ℤ) - 3 * (μ : ℤ) * (d0 : ℤ)) ^ 2 +
          (36 * (p : ℤ) * (w : ℤ) - 9 * (μ : ℤ) * (μ : ℤ)) * ((d0 : ℤ) * (d0 : ℤ)) := by ring
      nlinarith
  have hw0 : (0 : ℤ) ≤ (w : ℤ) := Nat.cast_nonneg w
  nlinarith

/-- Upgraded `β = 5/6` finite CSS AM-GM feedback-arc-set cone: for any sink root tuple
`θ : Fin (k + 1) → X` and `(p, w, μ) : ℕ × ℕ × ℕ` satisfying `μ * μ ≤ 4 * p * w`,
`0 ≤ ∑ a, ∑ b, (5 * p * m + 6 * (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then w * m else 0) + 6 * μ * ((if isS2 E θ a then m else 0) - d))`. -/
theorem css56_cone_sum_nonneg {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ} (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (θ : Fin (k + 1) → X)
    (hsink : ∀ r : Fin (k + 1), r ≠ 0 → E (θ r) (θ 0))
    (p w μ : ℕ) (hamgm : μ * μ ≤ 4 * p * w) :
    0 ≤ ∑ a : X, ∑ b : X,
      (5 * (p : ℤ) * (m : ℤ) +
       6 * (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
       6 * (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))) := by
  classical
  let F0 : Finset X := Finset.univ.filter (fun y => isF0 E θ y)
  let S2 : Finset X := Finset.univ.filter (fun y => isS2 E θ y)
  let Chi : Finset (X × X) := (F0 ×ˢ F0).filter (fun q => ¬ E q.1 q.2 ∧ ¬ E q.2 q.1)
  have hsum :
      (∑ a : X, ∑ b : X,
        (5 * (p : ℤ) * (m : ℤ) +
         6 * (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
         6 * (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ)))) =
      (m : ℤ) * (5 * (p : ℤ) * (m : ℤ) * (m : ℤ) + 6 * (w : ℤ) * (Chi.card : ℤ) +
        6 * (μ : ℤ) * (m : ℤ) * (S2.card : ℤ) - 6 * (μ : ℤ) * (m : ℤ) * (d : ℤ)) := by
    have h1 : (∑ _a : X, ∑ _b : X, 5 * (p : ℤ) * (m : ℤ)) = 5 * (p : ℤ) * (m : ℤ) * (m : ℤ) * (m : ℤ) := by
      simp only [Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]; ring
    have h2 : (∑ a : X, ∑ b : X,
        6 * (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0)) =
        6 * (Chi.card : ℤ) * ((w : ℤ) * (m : ℤ)) := by
      simp_rw [← Finset.mul_sum]
      rw [← Fintype.sum_prod_type' (fun a b =>
        if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun x : X × X =>
          isF0 E θ x.1 ∧ isF0 E θ x.2 ∧ ¬ E x.1 x.2 ∧ ¬ E x.2 x.1)) = Chi := by
        ext ⟨a, b⟩
        simp only [Chi, F0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      rw [hfilt]; ring
    have h3s : (∑ a : X, ∑ _b : X, 6 * (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))) =
        6 * (m : ℤ) * (μ : ℤ) * ((S2.card : ℤ) * (m : ℤ) - (m : ℤ) * (d : ℤ)) := by
      simp only [Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, hm, nsmul_eq_mul, nsmul_eq_mul]
      change (m : ℤ) * (6 * (μ : ℤ) * ((S2.card : ℤ) * (m : ℤ) - (m : ℤ) * (d : ℤ))) = _
      ring
    simp only [Finset.sum_add_distrib, h1, h2, h3s]
    ring
  rw [hsum]
  refine mul_nonneg (Nat.cast_nonneg m) ?_
  by_cases hdle : d ≤ S2.card
  · have hS2 : (d : ℤ) ≤ (S2.card : ℤ) := by exact_mod_cast hdle
    have h1 : (0 : ℤ) ≤ 5 * (p : ℤ) * (m : ℤ) * (m : ℤ) := by positivity
    have h2 : (0 : ℤ) ≤ 6 * (w : ℤ) * (Chi.card : ℤ) := by positivity
    have h3' : (0 : ℤ) ≤ 6 * (μ : ℤ) * (m : ℤ) * ((S2.card : ℤ) - (d : ℤ)) := by
      have : (0 : ℤ) ≤ (S2.card : ℤ) - (d : ℤ) := by linarith
      positivity
    linarith
  · push Not at hdle
    let s : ℕ := d - S2.card
    have hs_pos : 0 < s := by omega
    have hF0_ne : F0.Nonempty := by
      by_contra hempty
      have hF0_none : ∀ y : X, ¬ isF0 E θ y := fun y hy =>
        hempty ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      have hsub : Finset.univ.filter (fun y => E (θ 0) y) ⊆ S2 := by
        intro y hy
        have hE0y : E (θ 0) y := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hF0_none y⟩
        intro r hEyr
        by_cases hr0 : r = 0
        · rw [hr0] at hEyr; exact hE (θ 0) y hE0y hEyr
        · exact h3 (θ r) (θ 0) y (hsink r hr0) hE0y hEyr
      have : d ≤ S2.card := by rw [← hreg (θ 0)]; exact Finset.card_le_card hsub
      omega
    have hdeg_F0 : ∀ u ∈ F0, s ≤ (F0.filter (fun y => E u y)).card := by
      intro u huF0
      have hu_all : ∀ r : Fin (k + 1), E (θ r) u := (Finset.mem_filter.mp huF0).2
      have hsub : Finset.univ.filter (fun y => E u y) ⊆ (F0.filter (fun y => E u y)) ∪ S2 := by
        intro y hy
        have hEuy : E u y := (Finset.mem_filter.mp hy).2
        have hno_in : ∀ r : Fin (k + 1), ¬ E y (θ r) := fun r h => h3 (θ r) u y (hu_all r) hEuy h
        by_cases hyF0 : isF0 E θ y
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyF0⟩, hEuy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in, hyF0⟩)
      have hcard : d ≤ (F0.filter (fun y => E u y)).card + S2.card := by
        rw [← hreg u]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hcss : 6 * (s * s) ≤ 5 * Chi.card :=
      css56_minOutDeg_sq_le_with_replacement E hE h3 F0 hF0_ne s hdeg_F0
    have hq := css56_amgm_quad (p := p) (w := w) (μ := μ) (m := m) (d0 := s) (chi := Chi.card) hamgm hcss
    have hsZ : (s : ℤ) = (d : ℤ) - (S2.card : ℤ) := by omega
    rw [hsZ] at hq
    linarith

/-- `css56_cone_sum_nonneg` allowing the sink vertex to sit at ANY index `s0 : Fin (k + 1)` of `θ`. -/
theorem css56_cone_sum_nonneg_at {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ} (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (θ : Fin (k + 1) → X) (s0 : Fin (k + 1))
    (hsink : ∀ r : Fin (k + 1), r ≠ s0 → E (θ r) (θ s0))
    (p w μ : ℕ) (hamgm : μ * μ ≤ 4 * p * w) :
    0 ≤ ∑ a : X, ∑ b : X,
      (5 * (p : ℤ) * (m : ℤ) +
       6 * (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
       6 * (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))) := by
  let σ := Equiv.swap (0 : Fin (k + 1)) s0
  let θ' : Fin (k + 1) → X := fun r => θ (σ r)
  have hsink' : ∀ r : Fin (k + 1), r ≠ 0 → E (θ' r) (θ' 0) := by
    intro r hr
    have hσ0 : σ 0 = s0 := Equiv.swap_apply_left 0 s0
    have hσr : σ r ≠ s0 := fun heq => hr (σ.injective (heq.trans hσ0.symm))
    simp only [θ', hσ0]
    exact hsink (σ r) hσr
  have hF0 : ∀ y, isF0 E θ' y ↔ isF0 E θ y := fun y =>
    ⟨fun h r => by simpa [θ'] using h (σ.symm r), fun h r => h (σ r)⟩
  have hS2 : ∀ y, isS2 E θ' y ↔ isS2 E θ y := fun y => by
    unfold isS2
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun r => by simpa [θ'] using h1 (σ.symm r), fun hf => h2 ((hF0 y).mpr hf)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun r => h1 (σ r), fun hf => h2 ((hF0 y).mp hf)⟩
  have hcongr :
      (∑ a : X, ∑ b : X,
        (5 * (p : ℤ) * (m : ℤ) +
         6 * (if isF0 E θ' a ∧ isF0 E θ' b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
         6 * (μ : ℤ) * ((if isS2 E θ' a then (m : ℤ) else 0) - (d : ℤ)))) =
      (∑ a : X, ∑ b : X,
        (5 * (p : ℤ) * (m : ℤ) +
         6 * (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
         6 * (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ)))) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hS2 a, hF0 a, hF0 b]
  rw [← hcongr]
  exact css56_cone_sum_nonneg m d hm E hE h3 hreg θ' hsink' p w μ hamgm

end CSSFiveSixths

end CH96a
