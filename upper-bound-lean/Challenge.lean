module

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Modified by G. Du (2026).
Released under MIT license as described in the file LICENSE-MIT.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Caccetta-Haggkvist Directed Triangle Constant (`96a`)

Defines `CH96a.minOutDegree` and `CH96a.C96`, and states the finite threshold
`CH96a.exists_directed_triangle`, exact rational upper bound
`CH96a.C96_le : C96 <= 1691803 / 5000000`, corollary
`CH96a.C96_lt_33866`, and lower bound `CH96a.one_third_le_C96`.
-/


namespace CH96a

/-- Minimum out-degree of a directed relation `E` on `Fin n`. -/
noncomputable def minOutDegree {n : ℕ} (E : Fin n → Fin n → Prop) : ℕ :=
  ⨅ v : Fin n, {w : Fin n | E v w}.ncard

/-- The Caccetta–Häggkvist directed triangle constant `C₉₆`: supremum of
`δ⁺(D) / |V(D)|` over all nonempty finite simple oriented graphs `D` containing no
directed 3-cycle `C₃`. Note that asymmetry `∀ u v, E u v → ¬ E v u` automatically
excludes both loops (`u = v`) and directed 2-cycles, and ensures any `u → v → w → u`
has pairwise distinct vertices. -/
noncomputable def C96 : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (E : Fin n → Fin n → Prop), 0 < n ∧
    (∀ u v, E u v → ¬ E v u) ∧ (¬ ∃ u v w, E u v ∧ E v w ∧ E w u) ∧
    r = (minOutDegree E : ℝ) / (n : ℝ)}

/-- Finite Caccetta–Häggkvist upper threshold: every nonempty finite simple oriented graph
on `n ≥ 1` vertices with every out-degree at least `(1691803 / 5000000) * n = 0.3383606 * n`
contains a directed triangle `C₃`. -/
theorem exists_directed_triangle (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (1691803 / 5000000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u := by sorry

/-- Exact rational upper bound `C₉₆ ≤ 1691803 / 5000000 = 0.3383606`. -/
theorem C96_le : C96 ≤ 1691803 / 5000000 := by sorry

/-- Corollary of `C96_le`: `C₉₆ < 33866 / 100000 = 0.33866`. -/
theorem C96_lt_33866 : C96 < 33866 / 100000 := by sorry

/-- Non-vacuity lower bound: `1 / 3 ≤ C₉₆` (via circulant oriented graphs `C_{3r+1}(1..r)`). -/
theorem one_third_le_C96 : 1 / 3 ≤ C96 := by sorry

end CH96a
