# Strongly rainbow-connected tournament systems without a transversal Hamilton cycle

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive:** Concept DOI [https://doi.org/10.5281/zenodo.24962957](https://doi.org/10.5281/zenodo.24962957) · Version 1 DOI [https://doi.org/10.5281/zenodo.24962958](https://doi.org/10.5281/zenodo.24962958)  
**Source Problem:** [arXiv:2307.00912](https://arxiv.org/abs/2307.00912)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](proof-overview.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/raw/main/proof-overview.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/raw/main/NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24962957)

In Section 5 of Hamilton transversals in tournaments (Combinatorica 44(6), 2024; arXiv:2307.00912), Chakraborti, Kim, Lee, and Seo conjectured that for every sufficiently large n, every strongly rainbow-connected color-indexed family of n tournaments on n vertices (allowing repeated orientations) has a transversal Hamilton cycle. We disprove this conjecture by constructing, for every n >= 7, a strongly rainbow-connected color-indexed family of n tournaments on n vertices (with repeated orientations) that has no transversal Hamilton cycle. In addition to the self-contained proof, the disproof is machine-checked in Lean 4 using only standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 5 Lean modules (1,467 lines total), including the 115-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (115 lines, SHA-256 `a27357a7dedd2566…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `ChakrabortiKimLeeSeo2307.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `ChakrabortiKimLeeSeo2307.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `ChakrabortiKimLeeSeo2307.IsTournament` | Tournament orientation on a vertex set V |
| `ChakrabortiKimLeeSeo2307.HasRainbowPath` | Rainbow directed path between two vertices |
| `ChakrabortiKimLeeSeo2307.IsStronglyRainbowConnected` | Strong rainbow-connectivity of a color-indexed tournament family |
| `ChakrabortiKimLeeSeo2307.HasRainbowHamiltonCycle` | Existence of a transversal (rainbow) directed Hamilton cycle |
| `ChakrabortiKimLeeSeo2307.StronglyRainbowConnectedConjecture` | Section 5 conjecture of Chakraborti, Kim, Lee, and Seo (Combinatorica 2024, arXiv:2307.00912) |
| `ChakrabortiKimLeeSeo2307.ladderRel` | Explicit layered color-indexed family T^(n) of n tournaments on Fin n (allowing repeated orientations) for n >= 7 |
| `ChakrabortiKimLeeSeo2307.ladderRel_isTournament` | Every color slice of T^(n) is a tournament |
| `ChakrabortiKimLeeSeo2307.ladderRel_src` | Lemma 2: T^(n) is strongly rainbow-connected for every n >= 7 |
| `ChakrabortiKimLeeSeo2307.ladderRel_not_rhc` | Lemma 3: T^(n) has no transversal Hamilton cycle for every n >= 7 |
| `ChakrabortiKimLeeSeo2307.main_target` | Selected target theorem: negative resolution of the Section 5 conjecture (answer = false, yielding counterexamples at arbitrarily large orders; derived from the stronger n >= 7 family T^(n)) |

**Scope:** The selected theorem `ChakrabortiKimLeeSeo2307.main_target` (with `answer := false`) proves `¬ StronglyRainbowConnectedConjecture`, establishing that counterexamples (strongly rainbow-connected color-indexed families of `n` tournaments on `Fin n`, allowing repeated orientations, with no transversal Hamilton cycle) exist at arbitrarily large orders `n`. Separately, the supporting Lean results in `Lane4LadderDisproof.lean` (`ladderRel`, `ladderRel_isTournament`, `ladderRel_src`, `ladderRel_not_rhc`) prove the stronger all-orders statement giving an explicit counterexample at every order `n ≥ 7`, from which `main_target` is derived. Checked using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Mechanization boundary:** The full disproof (Theorem 1 and Lemmas 1–3) is mechanized in Lean 4 using only standard axioms across the 5 Lean modules in this repository (1,467 lines total): `Challenge.lean`, `Defs.lean`, `RainbowBasics.lean`, `Lane4LadderDisproof.lean`, and `Solution.lean`. Three earlier alternative Lean disproof modules (`Lane1HeightDisproof.lean`, `Lane2Disproof.lean`, `Lane3Disproof.lean`) are archived at immutable commit [`8e9ca26823260c035bad0fd6a96c0f2dd19cb7df`](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/tree/8e9ca26823260c035bad0fd6a96c0f2dd19cb7df) and were pruned from `main` in commit `af3b21c0dacc007883223f20bdb92f2867d5214a` so the submitted tree contains only the active proof chain imported by `Solution.lean`.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=5 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `a27357a7dedd2566…`, `Defs.lean` `f0d8ba7693f08f0a…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected
cd chakraborti-kim-lee-seo-strongly-rainbow-connected
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms ChakrabortiKimLeeSeo2307.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Lane4LadderDisproof.lean`](Lane4LadderDisproof.lean), [`RainbowBasics.lean`](RainbowBasics.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata (listing Zenodo Concept DOI `10.5281/zenodo.24962957` and Version 1 DOI `10.5281/zenodo.24962958`) is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_chakraborti_kim_lee_seo_strongly_rainbow_connected,
  author       = {Linh V. H. Le},
  title        = {Strongly rainbow-connected tournament systems without a transversal Hamilton cycle},
  year         = {2026},
  doi          = {10.5281/zenodo.24962957},
  url          = {https://doi.org/10.5281/zenodo.24962957}
}
```
