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
