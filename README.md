# CH96a: Caccetta–Häggkvist Constant `96a` Upper Bound

Lean `v4.36.0` / Mathlib `v4.36.0` formalization of the exact rational upper bound

$$C_{96} \le \frac{1691803}{5000000} = 0.3383606$$

for constant `96a` in Terence Tao's `teorth/optimizationproblems` database, together
with the non-vacuity lower bound $1/3 \le C_{96}$.

## Layout

- `upper-bound-lean/`: Palomar-structured Lean 4.36.0 package (`Challenge.lean`,
  `Solution.lean`, `CH96a.lean`, `CH96a/`, `comparator.json`,
  `formalization.yaml`, `LICENSE`, `LICENSE-MIT`, `SHA256SUMS.txt`).

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for theorem
statements, proof architecture, build instructions, and third-party notices.

## Build & Verification

```bash
cd upper-bound-lean
lake exe cache get
lake --wfail build CH96a Solution
```

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Modifications and new contributions are released under
Apache-2.0 (`upper-bound-lean/LICENSE`); upstream code by Anders Houlberg is
under MIT (`upper-bound-lean/LICENSE-MIT`); adapted basis data from Chucheng
Xiang is under `CC-BY-4.0`. See `upper-bound-lean/THIRD_PARTY_NOTICES.md`,
`upper-bound-lean/NOTICE`, and `upper-bound-lean/ATTRIBUTION.md`.
