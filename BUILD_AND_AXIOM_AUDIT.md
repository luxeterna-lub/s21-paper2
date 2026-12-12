# Paper II v1.0.0 verification report

**13 December 2026 · Windows x86-64 and Ubuntu 24.04 x86-64 (WSL2)**

## Frozen proof package

The release was prepared from the accepted source archive with SHA-256 `89d40dedd69b8cb81462f97d6e2b82caabab4fd10cbc4e5faad46ee2accb8537`. All 14 proof modules, the library root, the audit driver, the toolchain file, Lake configuration, dependency manifest, validator and prior verification logs retain their original bytes. This includes all 25 original files under `lean-bundle/`. Two new platform build logs accompany them.

| Component | Verified value |
|---|---|
| Lean | v4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | v4.36.0, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Public theorem inventory | 164 declarations, 164 requests, 164 matching results |
| Axiom union | `propext`, `Classical.choice`, `Quot.sound` |
| Disallowed dependencies | 0, including `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` and custom axioms |
| Unfinished proof tokens | 0 occurrences of `sorry` or `admit` in the audited Lean sources |
| Kernel transcript SHA-256 | `6a793c093ae897c17d354d6720adf58db7d705b895b33954fda037ddf636bc7c` |

The [Windows build](lean-bundle/logs/windows-build.log) used a fresh project copy and pinned dependency cache. The [Ubuntu build](lean-bundle/logs/ubuntu-build.log) used a separate Elan installation, a clean copy of the source and `lake exe cache get`. Both compiled all 14 proof modules and the library root. Each fresh `lake env lean Audit.lean` transcript matched the [frozen log](lean-bundle/logs/axioms.log) byte for byte after standardizing line endings to LF. The [validator](lean-bundle/audit_axioms.py) passed on both transcripts. It rejects missing, duplicated or reordered requests and dependencies outside the allowlist.

The [README](README.md) maps statements to declarations and gives the build commands. The [workflow](.github/workflows/verify.yml) runs the proof audit, numerical checks, complete E1 regeneration and integrity check on Ubuntu. The reported platform results were obtained locally.

## Independent numerical checks

The standard-library [Python run](reproduction/reproduce_paper2.log) was repeated on Ubuntu with Python 3.12.3. Its output matched the reference bytes. It enumerates the six primes 7, 13, 17, 31, 43 and 61 and all 172 coefficient charts. At 61, the guarded sheet has rank counts 1,513, 1,486 and 249. The two common fixed-law transcripts leave one point each. The fourth query for the joint targets depends on the first reply and resolves those two targets only.

The standalone [C++17 implementation](reproduction/joint_census.cpp) was compiled with GCC 13.3.0. It enumerates states in lexicographic order of coupling, shape and two momentum coordinates. A failed word emits a tagged local time and mask. Successful transitions retain the coupling and pass a normalized successor. Every successful edge is checked against its inverse. Full signature comparison resolves hash collisions. Old singleton classes cannot split, and all classes are numbered in order of first occurrence each round. Forward viability is computed separately by successive deletion of states with no live forward successor.

| Prime | Joint states | Round two | Stable classes | Rounds | Ambiguous at unit coupling |
|---:|---:|---:|---:|---:|---:|
| 17 | 73,695 | 73,185 | 73,619 | 5 | 36 |
| 31 | 863,939 | 840,318 | 863,615 | 9 | 78 |
| 43 | 3,259,787 | 3,157,326 | 3,258,805 | 14 | 114 |
| 61 | 13,391,879 | 13,011,487 | 13,389,053 | 23 | 168 |

Both the two-field comparison at 17 and 31 and the [complete four-field run](reproduction/joint_census.log) passed. The full 93,616-byte JSON array, including every refinement count, per-law row, partition checksum and saved example, was identical to [E1](reproduction/e1.json). Its SHA-256 is `364045e359158c63a323919f192ae35c9301d7676284a077806f78da68f0978e`. The new program reads no reference data. The [Python comparator](reproduction/verify_e1.py) authenticates the reference and compares the regenerated output. The reference array omits elapsed time and memory allocation. Its class-count ratio measures convergence of the partition.

## Proof boundaries and manuscript

The joint census and Propositions 3 and 4 in Section 4 are outside this Lean inventory. Proposition 3 has a prime-uniform algebraic proof in the text. Proposition 4 is a finite certificate. The legal-chart rank counts and intermediate candidate counts are numerical results. Lean verifies the five fixed-law witness transcripts and uniqueness implications. The decision-tree inequality and attainable budget are formalized on the first line and transported by reflection in the paper. The transcript bound declaration checks the numerical inequality.

Two pdfLaTeX passes on the single signed TeX file produced ten pages. A second isolated build from just that source gave a byte-identical PDF. The final logs had zero warnings, missing characters, overfull boxes and underfull boxes. The bibliography is inline. The manuscript is excluded from the MIT license as specified in [paper/COPYRIGHT.txt](paper/COPYRIGHT.txt).
