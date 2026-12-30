# Version 1.0.0

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

30 December 2026 · DOI: https://doi.org/10.5281/zenodo.25778300 (concept DOI: https://doi.org/10.5281/zenodo.25778299) · Repository: https://github.com/karma012382/f2n-rank-mu2-11-lean4-v1

## Summary

- **Lower bound $\mu_2(11) \ge 32$ (`Mu2Rank11.mu2_11_ge32`).** To our knowledge, $\mu_2(11) \ge 32$ improves on the published lower bound $31$ for general (possibly asymmetric) bilinear multiplication in $\mathbb{F}_{2^{11}}$ over $\mathbb{F}_2$. Together with the known upper bound $39$, this narrows $\mu_2(11)$ to $[32, 39]$.
- **Classification-free binary code structure (`Mu2Rank11.codeDirect`).** Walsh–Hadamard second, third, and fourth moment bounds prove directly—without external code classifications—that every even binary $[32, 11, \ge 12]_2$ code is doubly-even and contains the all-ones word.
- **General binary three-axis rank inequality (`Mu2Rank11.Units.defect_bound`).** We prove $r + d_A + d_B + d_C \ge 3n + 1 + [2 \mid n]$ for decompositions whose three axes contain the all-ones word, without weight-divisibility hypotheses, accompanied by explicit degree-$3$ boundary decompositions.
- **Sharpened $q$-ary common-coordinate frame bound (`Mu2Rank11.Common.frameBound`).** Counting linearly independent frames inside defect kernels sharpens the matrix-ball bound to a Gaussian binomial factor for every $0 < h < t$. The Lean formalization takes the finite-field linear Kneser inequality as the hypothesis `HLX k L`; its proof for finite field extensions is included in Section 2.2 of the manuscript.
- **Tower decompositions and interpolation menu (`Mu2Rank11.TowerCheck`).** Explicit $30$-term ($\mathbb{F}_{2^9}$) and $42$-term ($\mathbb{F}_{2^{12}}$) tower decompositions are verified in Lean and in `verify.py`, together with exact integer dynamic programming over genus-$0$ and genus-$1$ place menus.

## Verification

- Lean 4.37.1 with Mathlib v4.37.1 (`lake build Mu2Rank11 Mu2Rank11.Axioms`): 23 verified declarations using only `[propext, Classical.choice, Quot.sound]`, zero `sorry`.
- Kernel replay via `leanchecker -v --fresh Mu2Rank11.Axioms` and `nanoda_bin` over `lean4export 3.1.0`.
- Exact integer verifier `verify.py`: `FloatOps=0 BAD=0 EXIT=0`.

## AI-Assistance Disclosure

This preprint has not been peer reviewed. Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
