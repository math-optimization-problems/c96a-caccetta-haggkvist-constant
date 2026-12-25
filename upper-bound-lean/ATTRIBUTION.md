# Attribution and Upstream Provenance

Contributions and modifications by G. Du (2026) are released under the Apache
License, Version 2.0 (`LICENSE`). Upstream MIT-licensed code remains under the
MIT License (`LICENSE-MIT`), and adapted basis/certificate data from Chucheng
Xiang remains under `CC-BY-4.0`. See `NOTICE` and `THIRD_PARTY_NOTICES.md` for
the file-by-file license matrix.

## 1. Upstream Lean 4 Base: Anders Houlberg (`[Hou2026-96a]`)

- **Author:** Anders Houlberg
- **Repository:** `https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar`
- **Pinned commit:** `8e45dce68bef02c196f1c9ee8a7b311cd7a301df`
- **Palomar ID:** `PALOMAR-2026-12-23-000081` (v1)
- **License:** MIT License (`LICENSE-MIT`; upstream `LICENSE` lists `Copyright (c) 2026 Anders Houlberg` and `Copyright (c) 2026 Chucheng Xiang`)
- **Reused/Adapted:** Core `CH96a` formalization structure (`Defs`, `Extremal`,
  `LowerBound`, `FinitePullback`, `CSS2008`, `BasisData`, `BasisF6`, `Coverage/*`,
  `F6Eval_0..39`, `CertSpec`, `CertBridge*`, `MainCore`, `Main`, `Challenge`,
  `Solution`), extended here to `β ≤ (5/6) γ` and the tightened certificate
  `1691803/5000000 = 0.3383606`.

## 2. Upstream Feedback-Arc Bound `β ≤ (5/6) γ`: `FeedbackFiveSixths`

- **Authors:** Gonzalo Olivares Velázquez and The Formal Conjectures Authors
- **Repository:** `https://github.com/GurdjieffTrader/lean-aportes`
- **Pinned commit:** `e6989dd26b2aa13fc83c991c558b2b930b26c282`
- **Module:** `LeanAportes/FeedbackFiveSixths`
- **License:** Apache License, Version 2.0 (`LICENSE`)
- **Usage:** Adapted into `CH96a/FeedbackFiveSixths.lean` (Lean 4.36.0 `module`
  header and `namespace FiveSixths`) and wrapped into the CSS sink-cone AM-GM
  inequality `css56_cone_sum_nonneg(_at)` in `CH96a/CSSFiveSixths.lean`.

## 3. Upstream Order-6 Basis Indexing: Chucheng Xiang (`[Xia2026b]`)

- **Author:** Chucheng Xiang
- **Paper:** *Improved Out-Degree Density Thresholds for the Caccetta–Häggkvist
  Conjecture via Exact-Rational Order-6 Flag Algebra Certificates*
  (`doi:10.5281/zenodo.24792731`)
- **Repository:** `https://github.com/xccElephant/caccetta-haggkvist-f6`
- **Pinned commit:** `9e7d378a9abc53816c71663adf40506f0a810d36`
- **Upstream Licenses:** MIT License (verification scripts) and `CC-BY-4.0`
  (basis graph data and certificates, `https://creativecommons.org/licenses/by/4.0/`).
- **Usage:** Order-6 flag-algebra inequality family and canonical `F₆` basis
  indexing order (`CH96a/BasisF6.lean`, `CH96a/BasisData.lean`, table layout in
  `CH96a/CertData/SmallTables.lean`, `F5Tables.lean`, and `CH96a/PSD/*`).

## 4. Modifications and New Contributions (G. Du, 2026)

1. **Tightened exact-rational bound `1691803/5000000 = 0.3383606` (`β ≤ (5/6) γ`):**
   Constructed an exact-integer certificate (denominator scale `2,000,000`, `43`
   PSD blocks, `236 g₂ + 6 g₃ = 242` AM-GM cones) using the `β ≤ (5/6) γ` bound,
   improving on prior unstarred bounds (`0.3390` `[dJdV2018]`, `0.33866`
   `[Hou2026-96a]`) and the prior starred Python-checked bound (`0.338396*`
   `[Tir2026-96a-v2]`).
2. **Exact integer `× 6` scaling and CSS-5/6 bridge:**
   Updated `CertSpec`, `F5CheckCore`, `F6EvalCore`, and `CertBridge*` to use
   exact integer scaling `× 6` with cone replacement `(p, w, μ) → (5p, 6w, 6μ)`
   and proved `css56_cone_sum_nonneg` / `css56_cone_sum_nonneg_at`.
3. **Shifted lower-triangular base-`2^70` packed-column PSD verification:**
   Replaced `R8Tree.get4`-based Kronecker reduction with single-pass bounded
   Horner row packing (`hornerPairBounded`) and shifted lower-triangular packed
   column literals (`checkPackedBlockShift_sound`) for the 43 Cholesky PSD blocks
   (`r = m ≤ 109`, base `2^70`).

## 5. Foundational References

- M. Chudnovsky, P. Seymour, and B. Sullivan, *Cycles in dense digraphs*,
  Combinatorica 28 (2008), 1–18 (`[CSS2008]`, `doi:10.1007/s00493-008-2331-z`).
- R. de Joannis de Verclos, *Applications des limites de structures
  combinatoires en géométrie et en théorie des graphes*, Ph.D. thesis,
  Université Grenoble Alpes, 2018 (`[dJdV2018]`, prior unstarred bound `0.3390`).
- N. Tiruviluamala, *Exact rational/integer certificate for C_96a*
  (`[Tir2026-96a-v2]`, `https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_96a_v2`,
  prior starred bound `84599/250000 = 0.338396*`).
- Terence Tao, `teorth/optimizationproblems`, `constants/96a.md`
  (`https://github.com/teorth/optimizationproblems/blob/main/constants/96a.md`).

No upstream author has been contacted regarding this repository or endorses its
modifications.
