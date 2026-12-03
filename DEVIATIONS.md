# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-131310`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/131310](https://mathoverflow.net/questions/131310) (MathOverflow answered; non-asymptotic Lean 4 mechanization)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_131310.lean`](lean/OMAStatements/S_mo_131310.lean)
- **Statement Author**: `@strickvl` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_131310.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_131310.main` (`proof`)
- **Proof SHA-256**: `ac5f7f90bf59e1cba11fb2c7d3b18c8c2868d19c385522a81f3134a751cb83c2`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_131310.lean`)

```lean
theorem main :
  (∀ (p : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
    Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop atTop →
    ∀ ε : ℝ, 0 < ε → Tendsto (cutProbability p ε) atTop (𝓝 1)) ∧
  (∀ (r : ℕ), 0 < r → ∀ ε : ℝ, 0 < ε →
    Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1)) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_131310.main for Erdos-Renyi G(n,p) local edge connectivity.
- **Proof Technique Summary**: BondAlgebra cut decomposition and explicit Chernoff concentration bounds (1,107 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-131310.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_131310.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
