module

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE-MIT.
Adapted order-6 inequality structure derives from Chucheng Xiang ([Xia2026b], CC-BY-4.0).
-/

public import CH96a.CertData.F5CheckCore
import CH96a.Coverage.CovF6_19

@[expose] public section

namespace CH96a.CertData


theorem canon5_match_6 : checkCanon5Range 237 40 = true := by decide +kernel
theorem canon5_distinct_6 : checkCanon5DistinctPair 237 40 = true := by decide +kernel
theorem f5_tables_ok_237 : checkF5TablesRange 237 20 = true := by decide +kernel
theorem f5_tables_ok_257 : checkF5TablesRange 257 20 = true := by decide +kernel
theorem a5b5_match_237 : checkA5B5Range 237 10 = true := by decide +kernel
theorem a5b5_match_247 : checkA5B5Range 247 10 = true := by decide +kernel
theorem a5b5_match_257 : checkA5B5Range 257 10 = true := by decide +kernel
theorem a5b5_match_267 : checkA5B5Range 267 10 = true := by decide +kernel

end CH96a.CertData
