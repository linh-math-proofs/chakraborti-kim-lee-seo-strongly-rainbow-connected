# Review guide: Strongly rainbow-connected tournament systems without a transversal Hamilton cycle

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive:** Zenodo Concept DOI [https://doi.org/10.5281/zenodo.24962957](https://doi.org/10.5281/zenodo.24962957) · Version 1 DOI [https://doi.org/10.5281/zenodo.24962958](https://doi.org/10.5281/zenodo.24962958)
- **Source problem:** [arXiv:2307.00912](https://arxiv.org/abs/2307.00912)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 115 | `a27357a7dedd2566fd7840b3ccac42ab78cc24fd9c6692cc407c44a866fde90c` |
| [`Defs.lean`](Defs.lean) | 59 | `f0d8ba7693f08f0a88afcdba135bcb44b13123a41060e161452328fbc88bab7b` |
| [`comparator.json`](comparator.json) | 15 | `5c9707bfb2c8c7a0e89a2529ee6e5db21c4308a57fe5041514dabc9dd1557432` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `ChakrabortiKimLeeSeo2307.main_target`
- **Exported answer/definition(s):** `ChakrabortiKimLeeSeo2307.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace ChakrabortiKimLeeSeo2307

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

/-- A binary relation `T` on `V` is a tournament if it is irreflexive and between every pair of
distinct vertices `u ≠ v`, exactly one of `T u v` or `T v u` holds. -/
def IsTournament {V : Type} (T : V → V → Prop) : Prop :=
  (∀ v : V, ¬ T v v) ∧ ∀ u v : V, u ≠ v → (T u v ↔ ¬ T v u)

/-- There exists a rainbow directed path from `x` to `y` in the `ι`-indexed digraph system `T`:
a sequence of `l + 1` pairwise distinct vertices from `x` to `y` and `l` pairwise distinct
colors `c : Fin l → ι` such that step `j` is an arc in `T (c j)`. -/
def HasRainbowPath {V ι : Type} (T : ι → V → V → Prop) (x y : V) : Prop :=
  ∃ (l : ℕ) (v : Fin (l + 1) → V) (c : Fin l → ι),
    Function.Injective v ∧
    Function.Injective c ∧
    v ⟨0, Nat.succ_pos l⟩ = x ∧
    v ⟨l, Nat.lt_succ_self l⟩ = y ∧
    ∀ j : Fin l, T (c j) (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- A digraph/tournament collection `T` is strongly rainbow-connected if for every pair of
distinct vertices `x ≠ y`, there is a rainbow directed path from `x` to `y` in `T`. -/
def IsStronglyRainbowConnected {V ι : Type} (T : ι → V → V → Prop) : Prop :=
  ∀ x y : V, x ≠ y → HasRainbowPath T x y

/-- An `n`-tournament system `T : Fin n → Fin n → Fin n → Prop` on `Fin n` contains a
transversal (rainbow) directed Hamilton cycle if `3 ≤ n` and there exist a cyclic vertex
ordering bijection `v : Fin n → Fin n` and a color bijection `c : Fin n → Fin n` such that
every directed cycle edge `(v i, v (cyclicNext i))` belongs to `T (c i)`. -/
def HasRainbowHamiltonCycle {n : ℕ} (T : Fin n → Fin n → Fin n → Prop) : Prop :=
  3 ≤ n ∧
  ∃ (v c : Fin n → Fin n),
    Function.Bijective v ∧
    Function.Bijective c ∧
    ∀ i : Fin n, T (c i) (v i) (v (cyclicNext i))

/-- Conjecture of Chakraborti, Kim, Lee, and Seo (*Combinatorica* 44(6) (2024), 1381–1400;
`arXiv:2307.00912v2`, Section 5, p. 15): for every sufficiently large `n`, every strongly
rainbow-connected collection of `n` tournaments on `n` vertices contains a transversal
directed Hamilton cycle. -/
def StronglyRainbowConnectedConjecture : Prop :=
  ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
    ∀ T : Fin n → Fin n → Fin n → Prop,
      (∀ i : Fin n, IsTournament (T i)) →
      IsStronglyRainbowConnected T →
      HasRainbowHamiltonCycle T

/-- Sanity anchor 1 (Section 5 observation, p. 15): every collection admitting a rainbow
Hamilton cycle is strongly rainbow-connected. -/
theorem sanity_rhc_implies_src {n : ℕ} (T : Fin n → Fin n → Fin n → Prop)
    (h : HasRainbowHamiltonCycle T) : IsStronglyRainbowConnected T := by
  sorry

/-- Sanity anchor 2 (Figure 1 / Section 5, pp. 2–3, 15): at `n = 3`, two cyclic triangles and
one reversed triangle form a strongly rainbow-connected tournament collection with no
transversal Hamilton cycle. -/
theorem sanity_fig1_n3 :
    ∃ T : Fin 3 → Fin 3 → Fin 3 → Prop,
      (∀ i : Fin 3, IsTournament (T i)) ∧
      IsStronglyRainbowConnected T ∧
      ¬ HasRainbowHamiltonCycle T := by
  sorry

/-- Sanity anchor 3 (Proposition 1.5 at `n = 4`, p. 3): two transitive tournaments and two
almost-transitive tournaments on 4 vertices fail both strong rainbow-connectivity and
rainbow Hamiltonicity. -/
theorem sanity_prop15_n4 :
    ∃ T : Fin 4 → Fin 4 → Fin 4 → Prop,
      (∀ i : Fin 4, IsTournament (T i)) ∧
      ¬ IsStronglyRainbowConnected T ∧
      ¬ HasRainbowHamiltonCycle T := by
  sorry

/-- Sanity anchor 4 (non-vacuous positive witness at `n = 4`): four copies of a strongly
connected 4-vertex tournament satisfy both strong rainbow-connectivity and rainbow
Hamiltonicity. -/
theorem sanity_positive_n4 :
    ∃ T : Fin 4 → Fin 4 → Fin 4 → Prop,
      (∀ i : Fin 4, IsTournament (T i)) ∧
      IsStronglyRainbowConnected T ∧
      HasRainbowHamiltonCycle T := by
  sorry

/-- Sanity anchor 5 (Gate 0 `n = 5` counterexample): there is a strongly rainbow-connected
collection of 5 tournaments on 5 vertices with no transversal Hamilton cycle, showing any
threshold `N₀` in `StronglyRainbowConnectedConjecture` must satisfy `N₀ ≥ 6`. -/
theorem sanity_n5_counterexample :
    ∃ T : Fin 5 → Fin 5 → Fin 5 → Prop,
      (∀ i : Fin 5, IsTournament (T i)) ∧
      IsStronglyRainbowConnected T ∧
      ¬ HasRainbowHamiltonCycle T := by
  sorry

/-- Open truth value of `StronglyRainbowConnectedConjecture`. -/
def answer : Bool := sorry

/-- Main target theorem: settles `StronglyRainbowConnectedConjecture` affirmatively or
negatively according to `answer`. -/
theorem main_target :
    if answer then StronglyRainbowConnectedConjecture
    else ¬ StronglyRainbowConnectedConjecture := by
  sorry

end ChakrabortiKimLeeSeo2307

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** The selected theorem `ChakrabortiKimLeeSeo2307.main_target` (with `answer := false`) proves `¬ StronglyRainbowConnectedConjecture`, establishing that counterexamples (strongly rainbow-connected color-indexed families of `n` tournaments on `Fin n`, allowing repeated orientations, with no transversal Hamilton cycle) exist at arbitrarily large orders `n`. Separately, the supporting Lean results in `Lane4LadderDisproof.lean` (`ladderRel`, `ladderRel_isTournament`, `ladderRel_src`, `ladderRel_not_rhc`) prove the stronger all-orders statement giving an explicit counterexample at every order `n ≥ 7`, from which `main_target` is derived. Checked using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mechanization boundary:** The full disproof (Theorem 1 and Lemmas 1–3) is mechanized in Lean 4 using only standard axioms across the 5 Lean modules in this repository (1,467 lines total): `Challenge.lean`, `Defs.lean`, `RainbowBasics.lean`, `Lane4LadderDisproof.lean`, and `Solution.lean`. Three earlier alternative Lean disproof modules (`Lane1HeightDisproof.lean`, `Lane2Disproof.lean`, `Lane3Disproof.lean`) are archived at immutable commit [`8e9ca26823260c035bad0fd6a96c0f2dd19cb7df`](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/tree/8e9ca26823260c035bad0fd6a96c0f2dd19cb7df) and were pruned from `main` in commit `af3b21c0dacc007883223f20bdb92f2867d5214a` so the submitted tree contains only the active proof chain imported by `Solution.lean`.
- **Statement divergences from source paper:** None; formalizes the exact Section 5 conjecture from Chakraborti, Kim, Lee, and Seo (Combinatorica 2024, arXiv:2307.00912) verbatim in Challenge.lean (with 0-indexed vertices Fin n corresponding to 1..n in NOTE.pdf).

## 3. Proof architecture and module map

`Defs.lean` defines tournaments, rainbow paths, strong rainbow-connectivity, transversal Hamilton cycles, and `StronglyRainbowConnectedConjecture` (matching `Challenge.lean`). `RainbowBasics.lean` establishes walk-to-path reduction, cyclic shift and cut-exit lemmas, and the 3-into-2 pigeonhole contradiction. `Lane4LadderDisproof.lean` defines the layered color-indexed `n`-tournament family `ladderRel` (allowing repeated orientations) for all `n ≥ 7`, proves strong rainbow-connectivity via two explicit rainbow spanning paths, and rules out transversal Hamilton cycles via layer-crossing exhaustion and the 3-into-2 color obstruction. `Solution.lean` exports `answer := false` and `main_target`.

Total Lean source: **5 modules** (**1,467 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 115 | `cyclicNext` (L11), `IsTournament` (L16), `HasRainbowPath` (L22), `IsStronglyRainbowConnected` (L32), `HasRainbowHamiltonCycle` (L39), `StronglyRainbowConnectedConjecture` (L50), +7 more |
| [`Defs.lean`](Defs.lean) | 59 | `cyclicNext` (L11), `IsTournament` (L16), `HasRainbowPath` (L22), `IsStronglyRainbowConnected` (L32), `HasRainbowHamiltonCycle` (L39), `StronglyRainbowConnectedConjecture` (L50) |
| [`Lane4LadderDisproof.lean`](Lane4LadderDisproof.lean) | 812 | Closed-form singleton-spine ladder counterexample for all `n ≥ 7` — `pairFlip` (L12), `ladderFlip` (L39), `ladderRel` (L47), `ladderRel_isTournament` (L60), `ladderRel_src` (L256), `ladderRel_not_rhc` (L463), `not_stronglyRainbowConnectedConjecture` (L805) |
| [`RainbowBasics.lean`](RainbowBasics.lean) | 459 | Tournament fundamentals, symmetric pair-flip construction, walk-to-path reduction, and cut-exit / 3-into-2 lemmas — `IsTournament.irrefl` (L13), `IsTournament.asymm` (L17), `IsTournament.total` (L24), `symPair` (L48), +26 more |
| [`Solution.lean`](Solution.lean) | 22 | `answer` (L11), `main_target` (L14) |

*Historical note:* Three earlier alternative Lean disproof modules (`Lane1HeightDisproof.lean`, `Lane2Disproof.lean`, `Lane3Disproof.lean`) are preserved in git history at immutable commit [`8e9ca26823260c035bad0fd6a96c0f2dd19cb7df`](https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected/tree/8e9ca26823260c035bad0fd6a96c0f2dd19cb7df) and are not part of the current tree.

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms ChakrabortiKimLeeSeo2307.main_target'
```
