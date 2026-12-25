# Third-Party Notices

This package combines components under three explicit licenses:

- **Apache License, Version 2.0** (`LICENSE`): new contributions and modifications by G. Du (2026), and upstream `FeedbackFiveSixths`.
- **MIT License** (`LICENSE-MIT`): upstream Lean 4 formalization code by Anders Houlberg (2026).
- **Creative Commons Attribution 4.0 International** (`CC-BY-4.0`, https://creativecommons.org/licenses/by/4.0/): adapted order-6/5/4/3 basis graph indexing and inequality data layout from Chucheng Xiang (`[Xia2026b]`). CC-BY-4.0 data is not relicensed under Apache-2.0 or MIT.

## File-by-File License Matrix

| Path(s) | Copyright / Origin | License |
| --- | --- | --- |
| `CH96a.lean`, `CH96a/Defs.lean`, `CH96a/Extremal.lean`, `CH96a/LowerBound.lean`, `CH96a/FinitePullback.lean`, `CH96a/CSS2008.lean`, `CH96a/Kronecker.lean`, `CH96a/Perm6Partitions.lean`, `CH96a/PermListBridge.lean`, `CH96a/PermPartitions.lean`, `CH96a/R8Tree.lean`, `CH96a/CertSpec.lean`, `CH96a/CertBridgeEval1..3.lean`, `CH96a/CertBridgeNonneg*.lean`, `CH96a/Coverage/*.lean`, `CH96a/CertData/F5Check.lean`, `CH96a/CertData/F5Eval_0..7.lean`, `CH96a/CertData/F6Eval_0..39.lean`, `CH96a/CertData/SmallTablesCheck.lean` | Anders Houlberg (2026); modified files marked in header (`G. Du, 2026`) | MIT (`LICENSE-MIT`); modifications by G. Du under Apache-2.0 (`LICENSE`) |
| `Challenge.lean`, `Solution.lean`, `CH96a/GraphCore.lean`, `CH96a/Main.lean`, `CH96a/MainCore.lean`, `CH96a/CertData/F5CheckCore.lean`, `CH96a/CertData/F6EvalCore.lean`, `CH96a/CertData/F6EvalAll.lean`, `CH96a/PSD/PSDAll.lean` | Anders Houlberg (2026), modified by G. Du (2026) | MIT (`LICENSE-MIT`) for upstream code; Apache-2.0 (`LICENSE`) for G. Du modifications |
| `CH96a/BasisData.lean`, `CH96a/BasisF6.lean` | Anders Houlberg (2026) Lean wrapper; Chucheng Xiang (2026) adapted basis graph indexing | MIT (`LICENSE-MIT`) for Lean code; `CC-BY-4.0` for basis indexing data |
| `CH96a/CertData/SmallTables.lean`, `CH96a/CertData/F5Tables.lean`, `CH96a/PSD/KPowers.lean`, `CH96a/PSD/PSDCore.lean`, `CH96a/PSD/PSDBlocks_0..10.lean` | G. Du (2026) new certificate coefficients and packed-column Lean code; Anders Houlberg (2026) upstream structure; Chucheng Xiang (2026) adapted basis indexing/table layout | Apache-2.0 (`LICENSE`) for G. Du code and new coefficients; MIT (`LICENSE-MIT`) for Houlberg structure; `CC-BY-4.0` for Xiang indexing/layout data |
| `CH96a/FeedbackFiveSixths.lean` | The Formal Conjectures Authors (2026); Gonzalo Olivares Velázquez (2026); adapted by G. Du (2026) for Lean 4.36.0 `module` header / namespace | Apache-2.0 (`LICENSE`) |
| `CH96a/CSSFiveSixths.lean` | G. Du (2026), adapting Anders Houlberg (2026) and Gonzalo Olivares Velázquez (2026) | Apache-2.0 (`LICENSE`); upstream Houlberg structure MIT (`LICENSE-MIT`) |

## Upstream Sources

1. `joangorting/ainders-caccetta-haggkvist-96a-palomar` (`PALOMAR-2026-12-23-000081` v1, commit `8e45dce68bef02c196f1c9ee8a7b311cd7a301df`), Copyright (c) 2026 Anders Houlberg (with `Copyright (c) 2026 Chucheng Xiang` in upstream `LICENSE`), MIT License (`LICENSE-MIT`).
2. `GurdjieffTrader/lean-aportes` (`LeanAportes/FeedbackFiveSixths`, commit `e6989dd26b2aa13fc83c991c558b2b930b26c282`), Copyright 2026 Gonzalo Olivares Velázquez and Copyright 2026 The Formal Conjectures Authors, Apache License, Version 2.0 (`LICENSE`).
3. `xccElephant/caccetta-haggkvist-f6` (`[Xia2026b]`, `doi:10.5281/zenodo.24792731`, commit `9e7d378a9abc53816c71663adf40506f0a810d36`), Chucheng Xiang, `CC-BY-4.0` (basis graph and certificate data) and MIT License (verification scripts).
