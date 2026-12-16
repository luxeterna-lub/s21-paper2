# First-Collision Observability in a Finite-Field Three-Body System

**Kota Akima · FICTOSYNTH · Paper II · v1.0.1 · December 2026**

[Paper (PDF)](paper/S21_Paper2_Manuscript.pdf) · [Markdown](paper/S21_Paper2_Manuscript.md) · [TeX](paper/S21_Paper2_Manuscript.tex) · [Build and axiom audit](BUILD_AND_AXIOM_AUDIT.md) · [Citation](CITATION.cff)

> **Editorial revision.** The Lean sources and reproduction data match v1.0.0. The archived audits and original approvals refer to v1.0.0.

A reset returns the particles to the same hidden state with the same coupling. A query reports the first collision time and all colliding pairs, or survival through the entire query. At unit coupling, one repeated inverse word separates the members of a family that no forward query can distinguish. A second family has the same property with a different inverse word.

Even with both directions available, at least $3(p-5)$ states remain ambiguous for every prime $p \ge 7$ at unit coupling. With the coupling also hidden, the census finds equality for states whose true coupling is one in the four fields tested.

The [interactive specimen](https://fictosynth.com/echo/) illustrates the observation convention. The earlier viability-language model appears in [Paper I](https://doi.org/10.5281/zenodo.25074552).

## Scope and evidence

| Evidence | Scope |
| --- | --- |
| Lean proofs | The response model, the fixed-law families, the first-line word budget and immediate collision classification. |
| Computation | The joint census reaches the lower bound at $p=17,31,43,61$. Proposition 4 isolates two specified targets at $p=61$. |
| Arguments in the paper | Section 2 transfers the budget bound by reflection. Proposition 3 proves a mixed-law ambiguity bound algebraically. |
| Limits | Exhaustion at every prime remains open. The four-reset certificate addresses only its two named targets. |
| Axiom audit | 164 public theorems in the [v1.0.0 audit](BUILD_AND_AXIOM_AUDIT.md). The dependency union is `propext`, `Classical.choice` and `Quot.sound`. |

## Results and formal scope

The [Lean package](lean-bundle/) uses the namespace `Echo`. The complete inventory of 164 public theorems is in [Audit.lean](lean-bundle/Audit.lean). Both Lean and Mathlib are pinned to v4.36.0.

| Statement | Principal declarations |
|---|---|
| Reversible steps and stopping | `inverse_step`, `word_len`, `concat`, `stopped`, `survival` |
| Proposition 1 | `projective`, `exact_fiber`, `mask_exact`, `rows_vanish`, `rank_certificate` |
| Theorem 2(1) | `class_H1`, `class_H2`, `classA_H3`, `reg_card`, `line_size` |
| Theorem 2(2) | `inverse_matrix`, `square_zero`, `power`, `long_H1`, `long_H2`, `hit_H1`, `hit_H2`, `singleton_H1`, `singleton_H2` |
| Theorem 2(3) | `class_H3`, `class_Jp`, `class_Jm`, `terminal_count`, `terminal_ambiguous` |
| Proposition 2 | `short_H1`, `short_H2`, `generic_echo`, `capacity`, `linear_budget`, `attainable` |
| Theorem 3 | `back_cases`, `classify_one`, `one_card`, `classify`, `mask_injective`, `empty_mod`, `two_only`, `two_iff` |
| Fixed-coupling certificates | `witness0` through `witness4` and `unique0` through `unique4`, plus `transcript_limit` |

The budget formalization charges the specified word lengths along each realized branch on the first line. The paper transfers the bound to the reflected line. The joint census and Propositions 3 and 4 in Section 4 are outside this Lean inventory.

## Reproduce the release

Run from the repository root on Ubuntu with Git, Elan, Python 3.10 or later and a C++17 compiler. The Python programs use only the standard library. Keep Python assertions enabled.

### 1. Verify the published files

```sh
sha256sum -c SHA256SUMS
```

The manifest covers all tracked files except itself. The distribution ZIP has a separate digest.

### 2. Build and check the Lean proofs

```sh
cd lean-bundle
lake exe cache get
lake build
lake env lean Audit.lean > fresh.log
python3 audit_axioms.py fresh.log
cmp logs/axioms.log fresh.log
cd ..
```

The expected dependency union is `propext`, `Classical.choice` and `Quot.sound`. The validator compares every theorem request with both the source inventory and the kernel output.

### 3. Reproduce the finite experiments

```sh
python3 reproduction/reproduce_paper2.py
python3 reproduction/verify_e1.py
```

The [Python program](reproduction/reproduce_paper2.py) uses absolute positions and momenta. It exhausts the signed opening tests for six primes and every coupling. It checks the guarded reversal sheet, class signatures, long queries, the two specified hidden-law targets and the E1 digest. The [reference transcript](reproduction/reproduce_paper2.log) ends with `PASS`.

### 4. Rebuild the complete E1 array

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic reproduction/joint_census.cpp -o joint_census
python3 reproduction/verify_e1.py --binary ./joint_census --primes 17 31
python3 reproduction/verify_e1.py --binary ./joint_census
```

The full run visits 17,589,300 joint states. Allow about 2 GiB of free memory. The executable takes prime arguments and writes compact JSON to standard output. It never reads the reference array. To retain the regenerated bytes, run

```sh
./joint_census 17 31 43 61 > reproduction/regenerated.json
cmp reproduction/e1.json reproduction/regenerated.json
```

The [verifier](reproduction/verify_e1.py) checks complete rows including round counts, per-law statistics, class labels summarized by the partition checksum and all saved examples. The SHA-256 of [e1.json](reproduction/e1.json) is `364045e359158c63a323919f192ae35c9301d7676284a077806f78da68f0978e`. No WebAssembly binary is required.

### 5. Typeset the manuscript

The TeX source includes its bibliography and needs no external figures. Run pdfLaTeX twice in a temporary directory containing just that source.

```sh
mkdir -p build/paper
cp paper/S21_Paper2_Manuscript.tex build/paper/
cd build/paper
pdflatex -halt-on-error S21_Paper2_Manuscript.tex
pdflatex -halt-on-error S21_Paper2_Manuscript.tex
```

## Rights and authorship

The [MIT license](LICENSE) applies to code, formal proofs and verification data. **All material in `paper/` is excluded.** The author reserves all rights in the manuscript under the [separate copyright notice](paper/COPYRIGHT.txt). The license grants no rights in other FICTOSYNTH assets.

[AI contributions](AI_CONTRIBUTIONS.md) · [Repository](https://github.com/luxeterna-lub/s21-paper2) · [Contact](mailto:contact@fictosynth.com)
