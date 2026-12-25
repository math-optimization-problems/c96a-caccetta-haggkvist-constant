module

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE-MIT.
Adapted order-6 inequality structure derives from Chucheng Xiang ([Xia2026b], CC-BY-4.0).
-/

public import CH96a.CertData.F5CheckCore
import CH96a.Coverage.CovF6_11

@[expose] public section

namespace CH96a.CertData


theorem canon5_match_4 : checkCanon5Range 158 40 = true := by decide +kernel
theorem canon5_distinct_4 : checkCanon5DistinctPair 158 40 = true := by decide +kernel
theorem f5_tables_ok_158 : checkF5TablesRange 158 20 = true := by decide +kernel
theorem f5_tables_ok_178 : checkF5TablesRange 178 20 = true := by decide +kernel
theorem a5b5_match_158 : checkA5B5Range 158 10 = true := by decide +kernel
theorem a5b5_match_168 : checkA5B5Range 168 10 = true := by decide +kernel
theorem a5b5_match_178 : checkA5B5Range 178 10 = true := by decide +kernel
theorem a5b5_match_188 : checkA5B5Range 188 10 = true := by decide +kernel

end CH96a.CertData
