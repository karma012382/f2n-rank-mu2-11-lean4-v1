# A Classification-Free Lower Bound $\mu_2(11) \ge 32$ and General Three-Axis Bounds for Finite-Field Multiplication

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

30 December 2026 · v1.0.0 · DOI [10.5281/zenodo.25778300](https://doi.org/10.5281/zenodo.25778300) · [GitHub](https://github.com/karma012382/f2n-rank-mu2-11-lean4-v1)

## Overview

Let $\mu_q(n)$ denote the general (possibly asymmetric) bilinear complexity of multiplication in $\mathbb{F}_{q^n}$ over $\mathbb{F}_q$. We prove

$$\mu_2(11) \ge 32.$$

To our knowledge, $\mu_2(11) \ge 32$ improves on the published lower bound $31$.

Unlike single-axis coding bounds that stop at the shortest binary $[r, 11, \ge 11]_2$ linear code ($r = 31$), our proof derives the weight-divisibility and all-ones properties of even binary $[32, 11, \ge 12]_2$ codes directly from Walsh–Hadamard moment inequalities—without relying on any external code classification—and combines them with a three-axis relation-space and twisted fourth-power orbit obstruction. We also establish:

- a general binary three-axis rank inequality $r + d_A + d_B + d_C \ge 3n + 1 + [2 \mid n]$ for decompositions whose three axes contain the all-ones word, without weight-divisibility hypotheses, where $d_A, d_B, d_C$ are the $\mathbb{F}_2$-ranks of the self-inner-product Gram maps on the three axes;
- a sharpened $q$-ary common-coordinate frame bound using Gaussian binomial coefficients; and
- explicit flip-free tower decompositions of ranks $30$ and $42$ for $\mathbb{F}_{2^9}$ and $\mathbb{F}_{2^{12}}$, together with exact integer interpolation cost bounds for genus-$0$ and genus-$1$ menus.

## Formalization Scope

The lower bound `Mu2Rank11.mu2_11_ge32`, the finite-field slice reciprocal identity `Mu2Rank11.reciprocal`, the binary three-axis rank inequality `Mu2Rank11.Units.defect_bound`, and the degree-$9$ and degree-$12$ tower tensor identities `Mu2Rank11.TowerCheck.nine` and `Mu2Rank11.TowerCheck.twelve` are formalized in Lean 4.37.1 with Mathlib v4.37.1 (tag `v4.37.1`, commit `58f6e1ab`) using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`. The $q$-ary common-coordinate frame bound `Mu2Rank11.Common.frameBound` is formalized in Lean 4.37.1 with the finite-field linear Kneser inequality as the Lean hypothesis `Mu2Rank11.Common.HLX`, whose proof for finite field extensions is given in Section 2.2 of `MANUSCRIPT.md` / `MANUSCRIPT.pdf`.

## Contents

- `MANUSCRIPT.md`, `MANUSCRIPT.tex`, `MANUSCRIPT.pdf` — full mathematical exposition and proofs
- `Mu2Rank11.lean`, `Mu2Rank11/*.lean` — Lean 4.37.1 formalization (`DualFrame`, `Walsh`, `Puncture`, `Dual19`, `Parity`, `Weights`, `Energy`, `High`, `Direct11`, `Gram`, `Common`, `TowerCheck`, `Axioms`)
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Lean 4.37.1 / Mathlib v4.37.1 project configuration and pinned manifest
- `verify.py` — exact-integer Python 3 verifier (`FloatOps=0`, standard library only)
- `replay_lean.py` — Lean 4.37.1 build, axiom check, `leanchecker --fresh`, and `lean4export` + `nanoda_bin` replay script
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `RELEASE_NOTES.md`, `SHA256SUMS.txt`

## Reproduction

### Exact integer checks

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Expected output of the normal run ends with `FloatOps=0 BAD=0 EXIT=0`. The `--force-fail` control injects a single failure and exits with status `1`.

### Lean 4.37.1 build and kernel replay

With Lean 4.37.1 (`elan`), `lake`, `leanchecker`, and optionally `lean4export` and `nanoda_bin` on `PATH`:

```sh
lake exe cache get
lake build Mu2Rank11 Mu2Rank11.Axioms
lake env leanchecker -v --fresh Mu2Rank11.Axioms
```

Or via the replay script:

```sh
python -I -B -X utf8 replay_lean.py
```

### Checksums

```sh
sha256sum -c SHA256SUMS.txt
```

## AI-Assistance Disclosure

This preprint has not been peer reviewed. Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.

## License

Code, Lean 4 formalization, and verification scripts are licensed under the MIT License. Manuscript files (`MANUSCRIPT.md`, `MANUSCRIPT.tex`, `MANUSCRIPT.pdf`) are licensed under CC BY 4.0. See `LICENSE`.

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
