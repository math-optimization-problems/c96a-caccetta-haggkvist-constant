module

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Modified by G. Du (2026).
Released under MIT license as described in the file LICENSE-MIT.
-/

public import CH96a.MainCore
public import CH96a.CertData.F6EvalAll
import Mathlib.Tactic.NormNum

@[expose] public section

namespace CH96a

/-- Proof of the finite Caccetta–Häggkvist threshold
`1691803 / 5000000 = 0.3383606`. -/
theorem exists_directed_triangle_proof (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (1691803 / 5000000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u :=
  exists_directed_triangle_of_F6_cert CertData.all_F6_strict_neg n hn E hE hdeg

/-- Exact rational upper bound `C₉₆ ≤ 1691803 / 5000000 = 0.3383606`. -/
theorem C96_le_proof : C96 ≤ 1691803 / 5000000 :=
  C96_le_of_finite exists_directed_triangle_proof

/-- Corollary of `C96_le_proof`: `C₉₆ < 33866 / 100000 = 0.33866`. -/
theorem C96_lt_33866_proof : C96 < 33866 / 100000 :=
  lt_of_le_of_lt C96_le_proof (by norm_num)

end CH96a
