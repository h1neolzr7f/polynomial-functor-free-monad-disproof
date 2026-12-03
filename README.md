# Formally Verified Non-Free Polynomial Monad with a Nontrivial Quine Transformation

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/polynomial-functor-free-monad-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/polynomial-functor-free-monad-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774307.svg)](https://doi.org/10.5281/zenodo.24774307)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 441514](https://mathoverflow.net/questions/441514) (posed by David Spivak on 2023-02-24; formalized in Lean 4 as `OMA.S_mo_441514.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_441514.lean`](lean/OMAStatements/S_mo_441514.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (P : Signature) (M : PolyMonad P), HasQuine M → IsFree M := by sorry
```

## Main Result (`OMA.disproof`)

We formally **disprove** `OMA.S_mo_441514.main` (`OMA.disproof`) in Lean 4, showing that admitting a nontrivial natural section of the free-monad evaluation map (a "quine transformation") does **not** force a polynomial monad on $\mathbf{Set}$ to be free:

- **Cartesian Counterexample Monad:** Let $P$ be the linear polynomial signature `Shape := Bool`, `Pos _ := Unit` ($P(X) \cong \mathrm{Bool} \times X$), equipped with the writer polynomial monad $M$ of the two-element idempotent monoid $(\mathrm{Bool}, \lor, \mathrm{false})$. Both $\eta$ and $\mu$ are Cartesian natural transformations.
- **Explicit Cartesian Nontrivial Quine (`hasQuine_M`):** Define `beta` by sending $\langle\mathrm{false}, \mathrm{args}\rangle \mapsto \mathrm{Term.leaf}\;(\mathrm{args}\;())$ (depth $0$) and $\langle\mathrm{true}, \mathrm{args}\rangle \mapsto \mathrm{Term.node}\;\mathrm{true}\;(\lambda\_.\,\mathrm{Term.leaf}\;(\mathrm{args}\;()))$ (depth $1$). Then `beta` is a Cartesian natural section of `Term.interpret M` and differs from `Term.lift` at $X = \mathrm{Unit}$, $v = \langle\mathrm{false}, \lambda\_.\,()\rangle$.
- **Non-Freeness via Functorial Cardinality Gap (`not_isFree_M`):** Any polynomial signature $Q$ with $P.\mathrm{Obj} \simeq \mathrm{Term}\;Q$ must satisfy $\mathrm{Term}\;Q\;\mathrm{Empty} = \emptyset$, ruling out nullary shapes. If $Q.\mathrm{Shape}$ is empty then $|\mathrm{Term}\;Q\;\mathrm{Unit}| = 1 \neq 2$; if $Q.\mathrm{Shape}$ is nonempty then every shape $s$ has a position $p : Q.\mathrm{Pos}\;s$, yielding the injective unary tower `tower Q s : Nat -> Term Q Unit` whose first three levels ($n = 0, 1, 2$) contradict $|\mathrm{Bool}| = 2$ by pigeonhole.
- **Monad-Map Obstruction & Landscape:** Complementing the Lean disproof, we classify all natural sections of $M$ via Yoneda ($342$ sections / $341$ nontrivial quines of depth $\le 5$, vs.\ $992$ for $\mathbb{Z}/2\mathbb{Z}$) and prove that requiring $\beta$ to be a *monad morphism* (as raised by Brandon Shapiro and Kevin Carlson on MathOverflow 441514) eliminates all nontrivial finite writer monads via tree-depth growth ($1 \neq 2$).
- **Kernel Hygiene:** `lean/mo-441514.lean` ($157$ lines, $4{,}767$ bytes, $6$ theorems/lemmas, $4$ definitions/abbrevs; SHA-256 `6c197657ea1074500ba713bbc725451d64b54c9a0052ab08103b1f6853561f88`), zero `sorry`, zero `axiom`, zero `native_decide`; standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, 2,056 PolyMonad checks, 180 Cartesian pullback squares,
#    314 quine checks, 35 finite signatures, depth-<=5 section counts, and order 1-3 monoid landscape
python3 scripts/01_verify_artifact.py lean/mo-441514.lean lean/OMAStatements/S_mo_441514.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_441514
lake env lean mo-441514.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Refutes the literal natural-section freeness statement OMA.S_mo_441514.main using a Boolean-OR writer monad.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_441514.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-441514.lean`, `lean/OMAStatements/S_mo_441514.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python verifier (0.02s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / MO / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
