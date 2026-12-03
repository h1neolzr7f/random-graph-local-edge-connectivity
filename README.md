# Formally Verified Asymptotic Local Edge Connectivity of Two Fixed Vertices in Erdős–Rényi Random Graphs

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/random-graph-local-edge-connectivity/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/random-graph-local-edge-connectivity/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770554.svg)](https://doi.org/10.5281/zenodo.24770554)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](reports/verification_report.json)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 131310](https://mathoverflow.net/questions/131310) (statement formalized in Lean 4 by `@strickvl` as `OMA.S_mo_131310.main`; proof submitted as PR #186018)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_131310.lean`](lean/OMAStatements/S_mo_131310.lean) (third-party frozen statement by `@strickvl`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
  (∀ (p : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
    Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop atTop →
    ∀ ε : ℝ, 0 < ε → Tendsto (cutProbability p ε) atTop (𝓝 1)) ∧
  (∀ (r : ℕ), 0 < r → ∀ ε : ℝ, 0 < ε →
    Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1)) := by
  sorry
```

## Main Result

For the Erdős–Rényi–Gilbert random graph $G(n, p(n))$ on $n = m + 2$ vertices with two fixed terminals $0$ and $1$:

1. **General diverging-degree regime (`part1`):** Whenever $0 \le p(n) \le 1$ eventually and $n p(n) \to +\infty$, for every $\varepsilon > 0$, with probability tending to $1$ as $m \to \infty$, the local edge connectivity $\lambda_G(0, 1)$ equals $\min(\deg_G(0), \deg_G(1))$ and satisfies $|\lambda_G(0,1) - np| < \varepsilon np$.
2. **Polylogarithmic regime (`part2`):** For every integer $r \ge 1$ and $p_r(n) = (\ln n)^r / n$ (in particular $c = \ln n$ and $c = (\ln n)^2$ from MathOverflow #131310), $\lambda_G(0, 1) = \min(\deg_G(0), \deg_G(1)) = (1 + o(1))(\ln n)^r$ asymptotically almost surely.
3. **Explicit non-asymptotic bound (`cutProbability_lower_bound`):** Whenever $x = (m+2)p > \max(2/\varepsilon, 64 e^3)$,
   $$\mathbb{P}\!\bigl(\text{success}(0, 1, \varepsilon, x)\bigr) \ge 1 - \frac{128 e^3 + 8/\varepsilon^2}{x}.$$

### Proof Architecture & Kernel Hygiene
- **Finite Product-Bernoulli Algebra (`BondAlgebra`):** Exact multilinearity identity (`sum_prod_ite`), variance & Chebyshev bound (`chebyshev_card_inter`), and disjoint tree-and-small-cut exponential tilt (`prob_tree_and_small_cut`) requiring zero measure theory.
- **BFS Parent-Map Witness Reduction (`GraphCombinatorics`):** Canceling edges from terminal $v$ to $S^c$ forces $|D \cap \mathrm{cutPairs}(S, v)| < k = |S| - 1$ alongside a $k$-edge BFS spanning tree `parentEdges pf` (`not_exact_implies_witness`).
- **Lean 4 Hygiene:** 1,107 lines (54,613 bytes), 34 theorems/lemmas, 3 definitions, SHA-256 `ac5f7f90bf59e1cba11fb2c7d3b18c8c2868d19c385522a81f3134a751cb83c2`, zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Independent Reproduction (< 3 seconds)

```bash
# 1. Static Lean hygiene + exhaustive n=4,5 check + Edmonds-Karp Monte Carlo (2,200 graphs) + analytical bounds
python3 scripts/01_verify_independent.py lean/mo-131310.lean reports/verification_report.json

# 2. Automated Claim-Evidence, Lean Traceability, LaTeX QA, and 100-point Zenodo Readiness Audit
python3 scripts/03_review_harness.py .

# 3. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_131310
lake env lean mo-131310.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to OMA.S_mo_131310.main for Erdos-Renyi G(n,p) local edge connectivity.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_131310.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-131310.lean`, `lean/OMAStatements/S_mo_131310.lean` | Self-contained Lean 4.33.1 proof & upstream statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python verifier (exact small-$n$ + Edmonds–Karp MC + bounds) |
| `scripts/02_audit_prior_art.py` | Primary-source Left-to-Solve / Zenodo / arXiv / OpenAlex auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG preview renderer |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Machine-stamped independent verification, prior-art, & review reports |
