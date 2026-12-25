module

/-
Copyright (c) 2026 G. Du (new certificate data and Lean 4 code: Apache-2.0, see LICENSE).
Copyright (c) 2026 Anders Houlberg (upstream Lean 4 structure: MIT, see LICENSE-MIT).
Copyright (c) 2026 Chucheng Xiang (adapted basis indexing/table layout: CC-BY-4.0).
See THIRD_PARTY_NOTICES.md and NOTICE for the exact file-by-file license boundary.
-/

public import CH96a.GraphCore
public import CH96a.Kronecker
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CH96a.PSD

open scoped BigOperators

/-- Universal Kronecker base `B = 2^70`. Exceeds `2^62 + 120 * (2^31)^2 = 121 * 2^62 < 2^69 < 2^70`
for all 43 PSD blocks (`max|Q| ≤ 2^62`, `max|V| ≤ 2^31`, `max_r ≤ 120`). -/
def KBASE : Nat := 1180591620717411303424

theorem KBASE_pos : 0 < KBASE := by decide +kernel

/-- Extract a single base-`KBASE` signed digit from a lower-triangular shifted column word
`(vp, vm)` storing rows `i = k .. m - 1` starting at bit 0. -/
@[inline] def unpackSValShift (vp vm i k : Nat) : SVal :=
  if i < k then SVal.zero
  else ⟨(vp / KBASE ^ (i - k)) % KBASE, (vm / KBASE ^ (i - k)) % KBASE⟩

/-- Single-pass Horner packing AND magnitude bound check of `f : Nat → SVal`. -/
def hornerPairBounded (B bound : Nat) (f : Nat → SVal) : Nat → Nat → Nat × Nat × Bool
  | _, 0 => (0, 0, true)
  | lo, n + 1 =>
    let (p, m, ok) := hornerPairBounded B bound f (lo + 1) n
    let v := f lo
    (v.pos + B * p, v.neg + B * m, Nat.ble (v.pos + v.neg) bound && ok)

theorem hornerPairBounded_eq (B bound : Nat) (f : Nat → SVal) (lo n : Nat) :
    (hornerPairBounded B bound f lo n).1 = ∑ i : Fin n, (f (lo + i.val)).pos * B ^ i.val ∧
    (hornerPairBounded B bound f lo n).2.1 = ∑ i : Fin n, (f (lo + i.val)).neg * B ^ i.val ∧
    ((hornerPairBounded B bound f lo n).2.2 = true →
      ∀ i : Fin n, (f (lo + i.val)).pos + (f (lo + i.val)).neg ≤ bound) := by
  induction n generalizing lo with
  | zero =>
    refine ⟨by simp [hornerPairBounded], by simp [hornerPairBounded], fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨hp, hm, hok⟩ := ih (lo + 1)
    unfold hornerPairBounded
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [hp, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [show lo + 1 + i.val = lo + (i.val + 1) by omega]; ring
    · rw [hm, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [show lo + 1 + i.val = lo + (i.val + 1) by omega]; ring
    · intro h i
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      cases i using Fin.cases with
      | zero => simpa using h.1
      | succ k =>
        have hk := hok h.2 k
        simpa [show lo + 1 + k.val = lo + (k.val + 1) by omega] using hk

theorem sum_unpack_eq {B : Nat} (hB : 0 < B) : ∀ (m p : Nat), p < B ^ m →
    ∑ i : Fin m, (p / B ^ i.val) % B * B ^ i.val = p
  | 0, p, hp => by simp only [pow_zero] at hp; simp; omega
  | m + 1, p, hp => by
    have hp' : p / B < B ^ m := by
      rw [pow_succ'] at hp
      exact Nat.div_lt_of_lt_mul hp
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have h0 : p / 1 = p := Nat.div_one p
    have htail :
        ∑ k : Fin m, (p / B ^ (k.val + 1)) % B * B ^ (k.val + 1) =
        B * ∑ k : Fin m, ((p / B) / B ^ k.val) % B * B ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd : p / B ^ (k.val + 1) = (p / B) / B ^ k.val := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hd, pow_succ']
      ring
    rw [h0, htail, sum_unpack_eq hB m (p / B) hp', Nat.mod_add_div]

theorem sum_unpack_shift_eq {B : Nat} (hB : 0 < B) (m k p : Nat) (hkm : k ≤ m) (hp : p < B ^ (m - k)) :
    ∑ i : Fin m, (if i.val < k then 0 else (p / B ^ (i.val - k)) % B) * B ^ i.val = p * B ^ k := by
  have hsub :
      ∑ i : Fin m, (if i.val < k then 0 else (p / B ^ (i.val - k)) % B) * B ^ i.val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.val), (p / B ^ (i.val - k)) % B * B ^ i.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < k
    · have : ¬ k ≤ i.val := by omega
      simp [h, this]
    · have : k ≤ i.val := by omega
      simp [h, this]
  rw [hsub]
  have hbij :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.val), (p / B ^ (i.val - k)) % B * B ^ i.val =
      ∑ t : Fin (m - k), (p / B ^ t.val) % B * B ^ t.val * B ^ k := by
    refine Finset.sum_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.val)) =>
      ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    · intro t _
      exact ⟨⟨t.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hexp : B ^ i.val = B ^ (i.val - k) * B ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hexp]; ring
  rw [hbij, ← Finset.sum_mul, sum_unpack_eq hB (m - k) p hp]

/-- Check every base-`B` digit pair `(p_i, n_i)` satisfies `p_i + n_i ≤ bound` and no digits remain above `len`. -/
def checkColBound (B bound : Nat) : Nat → Nat → Nat → Bool
  | 0, p, n => Nat.beq p 0 && Nat.beq n 0
  | i + 1, p, n =>
    Nat.ble (p % B + n % B) bound &&
    checkColBound B bound i (p / B) (n / B)

theorem checkColBound_sound {B bound : Nat} (hB : 0 < B) :
    ∀ (len p n : Nat), checkColBound B bound len p n = true →
      p < B ^ len ∧ n < B ^ len ∧
      ∀ i : Fin len, (p / B ^ i.val) % B + (n / B ^ i.val) % B ≤ bound
  | 0, p, n, h => by
    simp only [checkColBound, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨by simp [h.1], by simp [h.2], fun i => Fin.elim0 i⟩
  | len + 1, p, n, h => by
    simp only [checkColBound, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hpl, hnl, hrest⟩ := checkColBound_sound hB len (p / B) (n / B) h.2
    have hplt : p < B ^ (len + 1) := by
      rw [pow_succ']
      have := Nat.mod_add_div p B
      have := Nat.mod_lt p hB
      nlinarith
    have hnlt : n < B ^ (len + 1) := by
      rw [pow_succ']
      have := Nat.mod_add_div n B
      have := Nat.mod_lt n hB
      nlinarith
    refine ⟨hplt, hnlt, fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.div_one]
      exact h.1
    | succ k =>
      have h1 : p / B ^ (k.val + 1) = (p / B) / B ^ k.val := by rw [pow_succ', Nat.div_div_eq_div_mul]
      have h2 : n / B ^ (k.val + 1) = (n / B) / B ^ k.val := by rw [pow_succ', Nat.div_div_eq_div_mul]
      have hk := hrest k
      simpa only [Fin.val_succ, h1, h2] using hk

/-- Check all `r` shifted lower-triangular columns (column `k` has length `m - k`). -/
def checkAllColsBoundShift (B bound m : Nat) (vp vm : Nat → Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkColBound B bound (m - k) (vp k) (vm k) && checkAllColsBoundShift B bound m vp vm k

theorem checkAllColsBoundShift_sound {B bound m : Nat} (hB : 0 < B) (vp vm : Nat → Nat) :
    ∀ (r : Nat), checkAllColsBoundShift B bound m vp vm r = true →
      ∀ k : Fin r,
        vp k.val < B ^ (m - k.val) ∧ vm k.val < B ^ (m - k.val) ∧
        ∀ i : Fin m,
          (if i.val < k.val then 0 else (vp k.val / B ^ (i.val - k.val)) % B) +
          (if i.val < k.val then 0 else (vm k.val / B ^ (i.val - k.val)) % B) ≤ bound
  | 0, _ => fun k => Fin.elim0 k
  | r + 1, h => by
    simp only [checkAllColsBoundShift, Bool.and_eq_true] at h
    have hlast := checkColBound_sound hB (m - r) (vp r) (vm r) h.1
    have hprev := checkAllColsBoundShift_sound hB vp vm r h.2
    intro k
    by_cases hk : k.val < r
    · exact hprev ⟨k.val, hk⟩
    · have heq : k.val = r := by omega
      rw [heq]
      refine ⟨hlast.1, hlast.2.1, fun i => ?_⟩
      by_cases hi : i.val < r
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact hlast.2.2 ⟨i.val - r, by omega⟩

/-- Check that row `j` of `Q` matches packed literals `(qp, qm)` AND every entry satisfies `pos + neg ≤ bound`
in a SINGLE `R8Tree` pass. -/
def checkQRowPairBounded (bound : Nat) (Q : Nat → Nat → SVal) (j m qp qm : Nat) : Bool :=
  let (p, n, ok) := hornerPairBounded KBASE bound (fun i => Q j i) 0 m
  ok && Nat.beq p qp && Nat.beq n qm

/-- Sum `k ∈ [0, n)` of shifted packed Kronecker terms for row `j` (`k ≤ j`),
multiplying each column by `pw k = KBASE ^ k` and extracting digit `j - k` via `pw (j - k)`. -/
def sumKronPackedShift (pw vp vm : Nat → Nat) (j : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let (l, r) := sumKronPackedShift pw vp vm j k
    let pk := pw k
    let pjk := pw (j - k)
    let ap := vp k * pk
    let am := vm k * pk
    let cp := (vp k / pjk) % KBASE
    let cm := (vm k / pjk) % KBASE
    (l + (ap * cm + am * cp), r + (ap * cp + am * cm))

theorem sumKronPackedShift_eq_sum (pw vp vm : Nat → Nat) (j n : Nat)
    (hpw : ∀ t, t ≤ j → pw t = KBASE ^ t) (hn : n ≤ j + 1) :
    sumKronPackedShift pw vp vm j n =
      (∑ k : Fin n,
        ((vp k.val * KBASE ^ k.val) * ((vm k.val / KBASE ^ (j - k.val)) % KBASE) +
         (vm k.val * KBASE ^ k.val) * ((vp k.val / KBASE ^ (j - k.val)) % KBASE)),
       ∑ k : Fin n,
        ((vp k.val * KBASE ^ k.val) * ((vp k.val / KBASE ^ (j - k.val)) % KBASE) +
         (vm k.val * KBASE ^ k.val) * ((vm k.val / KBASE ^ (j - k.val)) % KBASE))) := by
  induction n with
  | zero => simp [sumKronPackedShift]
  | succ n ih =>
    rw [sumKronPackedShift, ih (by omega)]
    dsimp only
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hpw n (by omega), hpw (j - n) (by omega)]

/-- Check one packed row `j` of `Q = V * V^T` (shifted lower-triangular `V`, so `k` stops at `j`). -/
def checkPackedColShift (pw vp vm : Nat → Nat) (j qp qm : Nat) : Bool :=
  let (l, r) := sumKronPackedShift pw vp vm j (j + 1)
  Nat.beq (qp + l) (qm + r)

/-- End-to-end soundness for a shifted lower-triangular packed PSD block. -/
theorem checkPackedBlockShift_sound {m r : Nat} (pw : Nat → Nat)
    (hpw : ∀ k, k < r → pw k = KBASE ^ k)
    (hmr : m = r) (hr : r ≤ 120)
    (Q : Nat → Nat → SVal) (vp vm qp qm : Nat → Nat)
    (hvb : checkAllColsBoundShift KBASE 2147483648 m vp vm r = true)
    (hqr : ∀ j : Fin m, checkQRowPairBounded 4611686018427387904 Q j.val m (qp j.val) (qm j.val) = true)
    (hcol : ∀ j : Fin m, checkPackedColShift pw vp vm j.val (qp j.val) (qm j.val) = true) :
    ∀ (j i : Fin m),
      (Q j.val i.val).toInt =
        ∑ k : Fin r, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).toInt *
                     (unpackSValShift (vp k.val) (vm k.val) j.val k.val).toInt := by
  have hv_all := checkAllColsBoundShift_sound KBASE_pos vp vm r hvb
  intro j
  have hrow := hqr j
  unfold checkQRowPairBounded at hrow
  obtain ⟨hpeq, hmeq, hqb⟩ := hornerPairBounded_eq KBASE 4611686018427387904 (fun i => Q j.val i) 0 m
  simp only [Bool.and_eq_true, Nat.beq_eq] at hrow
  have hQp_eq : ∑ i : Fin m, (Q j.val i.val).pos * KBASE ^ i.val = qp j.val := by
    rw [← hrow.1.2, hpeq]; simp only [Nat.zero_add]
  have hQm_eq : ∑ i : Fin m, (Q j.val i.val).neg * KBASE ^ i.val = qm j.val := by
    rw [← hrow.2, hmeq]; simp only [Nat.zero_add]
  have hQbound : ∀ i : Fin m, (Q j.val i.val).pos + (Q j.val i.val).neg ≤ 4611686018427387904 := by
    intro i; simpa only [Nat.zero_add] using hqb hrow.1.1 i
  have hcolj := hcol j
  unfold checkPackedColShift at hcolj
  rw [sumKronPackedShift_eq_sum pw vp vm j.val (j.val + 1) (fun t ht => hpw t (by omega)) (by omega)] at hcolj
  dsimp only at hcolj
  have hcol_eq := Nat.eq_of_beq_eq_true hcolj
  have hext : ∀ (side : Fin r → Nat),
      (∀ k : Fin r, j.val < k.val → side k = 0) →
      ∑ k : Fin (j.val + 1), side ⟨k.val, by omega⟩ = ∑ k : Fin r, side k := by
    intro side hzero
    symm
    have hsub : (∑ k : Fin r, side k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.val < j.val + 1), side k := by
      refine (Finset.sum_filter_of_ne ?_).symm
      intro k _ hne
      by_contra hlt
      exact hne (hzero k (by omega))
    rw [hsub]
    refine Finset.sum_bij (fun (k : Fin r) (hk : k ∈ Finset.univ.filter (fun k : Fin r => k.val < j.val + 1)) =>
      ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    · intro _ _; rfl
  have hl_eq :
      ∑ k : Fin (j.val + 1),
        ((vp k.val * KBASE ^ k.val) * ((vm k.val / KBASE ^ (j.val - k.val)) % KBASE) +
         (vm k.val * KBASE ^ k.val) * ((vp k.val / KBASE ^ (j.val - k.val)) % KBASE)) =
      ∑ k : Fin r,
        ((vp k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg +
         (vm k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos) := by
    rw [← hext (fun k =>
        (vp k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg +
        (vm k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos)
      (fun k hk => by simp [unpackSValShift, hk, SVal.zero])]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnk : ¬ j.val < k.val := by omega
    simp [unpackSValShift, hnk]
  have hr_eq :
      ∑ k : Fin (j.val + 1),
        ((vp k.val * KBASE ^ k.val) * ((vp k.val / KBASE ^ (j.val - k.val)) % KBASE) +
         (vm k.val * KBASE ^ k.val) * ((vm k.val / KBASE ^ (j.val - k.val)) % KBASE)) =
      ∑ k : Fin r,
        ((vp k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos +
         (vm k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg) := by
    rw [← hext (fun k =>
        (vp k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos +
        (vm k.val * KBASE ^ k.val) * (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg)
      (fun k hk => by simp [unpackSValShift, hk, SVal.zero])]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnk : ¬ j.val < k.val := by omega
    simp [unpackSValShift, hnk]
  rw [hl_eq, hr_eq, ← hQp_eq, ← hQm_eq] at hcol_eq
  have hvp_eq : ∀ k : Fin r,
      vp k.val * KBASE ^ k.val = ∑ i : Fin m, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos * KBASE ^ i.val := by
    intro k
    simpa only [unpackSValShift, apply_ite SVal.pos, SVal.zero] using
      (sum_unpack_shift_eq KBASE_pos m k.val (vp k.val) (by omega) (hv_all k).1).symm
  have hvm_eq : ∀ k : Fin r,
      vm k.val * KBASE ^ k.val = ∑ i : Fin m, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg * KBASE ^ i.val := by
    intro k
    simpa only [unpackSValShift, apply_ite SVal.neg, SVal.zero] using
      (sum_unpack_shift_eq KBASE_pos m k.val (vm k.val) (by omega) (hv_all k).2.1).symm
  have hkron :
      (∑ t : Fin 1, ∑ i : Fin m, (Q j.val i.val).pos * KBASE ^ (i.val + m * t.val)) +
      (∑ k : Fin r,
        ((∑ i : Fin m, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos * KBASE ^ i.val) *
          (∑ t : Fin 1, (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg * KBASE ^ (m * t.val)) +
         (∑ i : Fin m, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg * KBASE ^ i.val) *
          (∑ t : Fin 1, (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos * KBASE ^ (m * t.val)))) =
      (∑ t : Fin 1, ∑ i : Fin m, (Q j.val i.val).neg * KBASE ^ (i.val + m * t.val)) +
      (∑ k : Fin r,
        ((∑ i : Fin m, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos * KBASE ^ i.val) *
          (∑ t : Fin 1, (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos * KBASE ^ (m * t.val)) +
         (∑ i : Fin m, (unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg * KBASE ^ i.val) *
          (∑ t : Fin 1, (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg * KBASE ^ (m * t.val)))) := by
    simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, add_zero, pow_zero, mul_one]
    simp_rw [← hvp_eq, ← hvm_eq]
    exact hcol_eq
  have hb : ∀ (i : Fin m) (_t : Fin 1),
      ((Q j.val i.val).pos : ℤ) + ((Q j.val i.val).neg : ℤ) +
        ∑ k : Fin r, (((unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos : ℤ) +
                      ((unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg : ℤ)) *
          (((unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos : ℤ) +
           ((unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg : ℤ)) < (KBASE : ℤ) := by
    intro i _
    have hq : ((Q j.val i.val).pos : ℤ) + ((Q j.val i.val).neg : ℤ) ≤ 4611686018427387904 := by exact_mod_cast hQbound i
    have hsum_le :
        ∑ k : Fin r, (((unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos : ℤ) +
                      ((unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg : ℤ)) *
          (((unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos : ℤ) +
           ((unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg : ℤ)) ≤
        ∑ _k : Fin r, (4611686018427387904 : ℤ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : ((unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos : ℤ) +
                ((unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg : ℤ) ≤ 2147483648 := by
        have := (hv_all k).2.2 i
        exact_mod_cast (by simpa only [unpackSValShift, apply_ite SVal.pos, apply_ite SVal.neg, SVal.zero] using this)
      have h2 : ((unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos : ℤ) +
                ((unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg : ℤ) ≤ 2147483648 := by
        have := (hv_all k).2.2 j
        exact_mod_cast (by simpa only [unpackSValShift, apply_ite SVal.pos, apply_ite SVal.neg, SVal.zero] using this)
      have h1nn : (0 : ℤ) ≤ ((unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos : ℤ) +
                             ((unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg : ℤ) := by positivity
      have h2nn : (0 : ℤ) ≤ ((unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos : ℤ) +
                             ((unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg : ℤ) := by positivity
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hrZ : (r : ℤ) ≤ 120 := by exact_mod_cast hr
    have hK : (KBASE : ℤ) = 1180591620717411303424 := rfl
    nlinarith
  intro i
  exact kronecker_block_eq
    (fun i k => (unpackSValShift (vp k.val) (vm k.val) i.val k.val).pos)
    (fun i k => (unpackSValShift (vp k.val) (vm k.val) i.val k.val).neg)
    (fun _ k => (unpackSValShift (vp k.val) (vm k.val) j.val k.val).pos)
    (fun _ k => (unpackSValShift (vp k.val) (vm k.val) j.val k.val).neg)
    (fun i _ => (Q j.val i.val).pos)
    (fun i _ => (Q j.val i.val).neg)
    hb hkron i ⟨0, by omega⟩

end CH96a.PSD
