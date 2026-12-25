# CH96a: Upper Bound `C₉₆ ≤ 1691803/5000000 = 0.3383606` (`96a`)

Lean `v4.36.0` / Mathlib `v4.36.0` formalization of the exact rational upper bound

$$C_{96} \le \frac{1691803}{5000000} = 0.3383606$$

for the Caccetta–Häggkvist directed triangle constant (`constants/96a.md` in
Terence Tao's `teorth/optimizationproblems` database), together with the
non-vacuity lower bound $\frac{1}{3} \le C_{96}$ via circulant oriented graphs.
This improves on prior unstarred bounds (`0.3390` `[dJdV2018]`, `0.33866`
`[Hou2026-96a]`) and the prior starred Python-checked bound (`0.338396*`
`[Tir2026-96a-v2]`) listed in `constants/96a.md`.

## Main Theorems (`Challenge.lean` / `Solution.lean`)

- `CH96a.exists_directed_triangle`: Every nonempty finite simple oriented graph
  on `Fin n` (`0 < n`, `∀ u v, E u v → ¬ E v u`) with every out-degree at least
  `(1691803 / 5000000 : ℝ) * n` contains a directed 3-cycle `u → v → w → u`.
- `CH96a.C96_le`: `C96 ≤ 1691803 / 5000000`.
- `CH96a.C96_lt_33866`: `C96 < 33866 / 100000` (corollary of `C96_le`).
- `CH96a.one_third_le_C96`: `1 / 3 ≤ C96`.

## Proof Architecture

1. **Feedback-Arc Bound `β(D) ≤ (5/6) γ(D)` (`CH96a/FeedbackFiveSixths.lean`, `CH96a/CSSFiveSixths.lean`):**
   - Unlike `[CSS2008]` (which proved `β ≤ γ`), this proof uses the stronger
     `β(D) ≤ (5/6) γ(D)` inequality for every finite `C₃`-free simple oriented
     graph `D`. It is proved in Lean inside `CH96a/FeedbackFiveSixths.lean`
     (adapted from `GurdjieffTrader/lean-aportes`, not cited as an external
     axiom), tightening the CSS sink-cone AM-GM inequality from `(p, w, μ)` to
     `(5p, 6w, 6μ)` (`CH96a/CSSFiveSixths.lean`).
   - `CH96a/CSS2008.lean` is retained because `CH96a/FinitePullback.lean` still
     imports it, though the main `1691803/5000000` chain uses `FiveSixths`.
2. **Extremal Regular Reduction & Finite Pullback (`CH96a/Extremal.lean`, `CH96a/FinitePullback.lean`, `CH96a/MainCore.lean`):**
   - Retains the elementary induced-subgraph regular reduction and exact uniform
     with-replacement finite pullback over all `m^6` ordered 6-tuples, adapted
     from `[Hou2026-96a]`.
   - Scales the integer certificate by `6` so that non-cone terms carry an exact
     integer factor of `6` and each CSS sink cone uses `(5p, 6w, 6μ)`.
3. **Packed-Column Base-`2^70` PSD Verification & Exhaustive `F₆` Coverage (`CH96a/PSD/*`, `CH96a/CertData/*`, `CH96a/Coverage/*`):**
   - No `native_decide`/`ofReduceBool`/`Float`, zero `sorry` outside
     `Challenge.lean`; axioms: `propext`, `Classical.choice`, `Quot.sound`.
   - Certifies 43 Cholesky PSD blocks (`Q = V Vᵀ`, denominator scale `2,000,000`)
     via shifted lower-triangular base-`2^70` packed column identities
     (`checkPackedBlockShift_sound`), 236 `g₂` + 6 `g₃` CSS sink AM-GM cones,
     317 `F₅` tables, exhaustive `F₆` coverage (`exists_iso_F6`), and strict
     negativity on all 6,583 triangle-free 6-vertex oriented graphs for
     `c = 1691803/5000000`.

## Build & Verification

```bash
lake exe cache get
lake --wfail build CH96a Solution
```

Target `comparator.json` pairs `Challenge.lean` with `Solution.lean`.

## AI Assistance

Prepared with AI assistance.

## License & Attribution

Modifications and new certificate code/data by G. Du (2026) are licensed under
Apache-2.0 (`LICENSE`). Upstream Lean 4 code by Anders Houlberg (`[Hou2026-96a]`,
commit `8e45dce68bef02c196f1c9ee8a7b311cd7a301df`) remains under the MIT License
(`LICENSE-MIT`). Adapted order-6 basis graph indexing and table layout from
Chucheng Xiang (`[Xia2026b]`, commit `9e7d378a9abc53816c71663adf40506f0a810d36`)
remain under `CC-BY-4.0`. Upstream `FeedbackFiveSixths`
(`GurdjieffTrader/lean-aportes`, commit
`e6989dd26b2aa13fc83c991c558b2b930b26c282`) is licensed under Apache-2.0.

See `THIRD_PARTY_NOTICES.md` for the file-by-file license matrix, plus `NOTICE`
and `ATTRIBUTION.md`.
