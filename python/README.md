# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Rankin–Selberg Goldbach and $\mathrm{GL}_2$ Hecke-Eigenvalue Orthogonality*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothRankinSelbergGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_rankin_selberg_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothRankinSelbergGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Exact Ramanujan $\tau(1\dots 2000)$, Satake Euler Product & Shifted Rankin–Selberg Saddle Audit**: Computes exact $\tau(1\dots 2000)$ via the modular logarithmic derivative recurrence, extends $\lambda_\Delta(s)$ multiplicatively to $X = 150{,}000$, verifies the Satake Euler product $Z_{\Delta \times \Delta, p}(x) = \frac{1+x}{(1-x)(1-(\lambda_\Delta(p)^2-2)x+x^2)}$ (`max_err < 1e-13`), confirms fixed-$\alpha_1$ drifts by `+3.8%` to `+8.5%` while the true shifted saddle $\alpha_\Delta(X, y)$ tracks empirical $\Psi_{|\lambda_\Delta|^2}(150\text{k}, y)$ to `0.9953x`–`1.0178x`, and verifies `99.6%`–`99.9%` signed Hecke cancellation (matching Table 1).
2. **Kim (2003) $\mathrm{Sym}^4$ Shiu Parseval Bypass & Vinogradov–Korobov Crushing Margins**: Verifies the $\mathrm{SU}(2)$ Clebsch–Gordan fourth-power identity $\lambda^4 = 2 + 3(\lambda^2 - 1) + (\lambda^4 - 3\lambda^2 + 1)$, finite-$X$ $\sum |\lambda_\Delta(s)|^4 / (X \log X)$ scaling, and Table 2 VK margins comparing non-CM $\mathrm{Sym}^4$ (`71.66x` at $\log X = 10^{12}$), CM (`68.02x`), and crude Deligne $d^4$ (`41.00x`).
3. **Phase I Coprime Bilinear Thresholds vs. Phase II Degree-4 Moment Wall**: Verifies exact rational thresholds $\theta \ge \frac{3}{4}$, ternary $\eta > \frac{1}{2} + \frac{1}{v}$, and the degree-4 $L^2$-moment abscissa $\sigma_{\mathrm{MV}}(4) = 1 - \frac{1}{4} = \frac{3}{4} > \frac{1}{2}$ (Table 3).
4. **Exact Sato–Tate Local Factors, Zero Primorial Dip & Ramanujan $\tau(2) = -24$ $K = 2$ Parity Bias**: Verifies $\mu_{|\lambda_\Delta|^2}(p; \alpha)$ against truncated $p$-adic sums (`max_err < 1e-13`), unit-mean conservation (`max_err < 1e-14`), zero Mertens primorial dip (`RS_\Delta(z=2000) = 2.5966` vs. $d_2$'s `0.0737`), and exact $\mathbb{Q}(\sqrt{2})$ $K = 2$ parity bias $\frac{27\sqrt{2} - 4}{68 - 27\sqrt{2}} = \frac{593 + 864\sqrt{2}}{1583} = 1.14648\times$.
5. **Non-CM Universal Single-Channel Siegel Closure (`p_clear^univ = 7`) & Brute-Force Character Sums**: Verifies exact `Fraction` cutoff $p_{\mathrm{clear}}^{\mathrm{univ}} = 7$ (fails at $p = 3, 5$; clears at $p = 7$ with $5/12 < 1/2$), Ramanujan $\Delta$ clearance from $p = 3$, and `54` brute-force binary + ternary character-sum cases (including $p \mid N$) obeying `max_ratio = 1.000000`.
6. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits every numerical constant, decimal expansion, and inequality in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
7. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`58`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints in `paper/refs.bib`), and `0` raw PII hits across all 9 package files.
8. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothRankinSelbergGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
