# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-441514`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/441514](https://mathoverflow.net/questions/441514) (MO comments (Shapiro/Carlson) already noted naturality alone is too weak)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_441514.lean`](lean/OMAStatements/S_mo_441514.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_441514.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main)` (`disproof`)
- **Proof SHA-256**: `6c197657ea1074500ba713bbc725451d64b54c9a0052ab08103b1f6853561f88`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_441514.lean`)

```lean
theorem main : ∀ (P : Signature) (M : PolyMonad P), HasQuine M → IsFree M := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Refutes the literal natural-section freeness statement OMA.S_mo_441514.main using a Boolean-OR writer monad.
- **Proof Technique Summary**: Explicit non-free polynomial monad admitting a nontrivial natural Quine section (157 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-441514.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_441514.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
