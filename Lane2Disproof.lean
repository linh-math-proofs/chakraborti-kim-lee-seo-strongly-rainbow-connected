module

public import Defs

@[expose] public section

namespace ChakrabortiKimLeeSeo2307

/-! ### 1. Closed-Form Infinite Counterexample Family `counterT n` (`n ≥ 7`) -/

/-- Unordered pair test `{x, y} = {a, b}` on `ℕ`. -/
private def uPair (a b x y : ℕ) : Bool :=
  (x == a && y == b) || (x == b && y == a)

private lemma uPair_symm (a b x y : ℕ) : uPair a b x y = uPair a b y x := by
  dsimp [uPair]
  cases (x == a) <;> cases (y == b) <;> cases (x == b) <;> cases (y == a) <;>
    simp_all [beq_iff_eq]

/-- Symmetric arc-flip specification relative to the pure descending tournament `v < u`:
- `c ∈ {0, 1}` (Type A): pure descending `v < u`.
- `c ∈ {2, 3}` (Type B): flips `{0,1}`, `{2,3}`, and `{n-2, n-1}` to ascending.
- `c = 4` (`H₀`): flips `{1, 2}` and `{n-3, n-1}`.
- `c = 5` (`H₁`): flips `{0, 3}` and `{3, 4}`.
- `c = 6` (`H₂`): flips `{2, 4}` and `{4, 5}`.
- `c ≥ 7` (`H_{c-4}`): flips `{c-3, c-2}` and `{c-2, c-1}`. -/
private def bridgeFlip (n c x y : ℕ) : Bool :=
  if c < 2 then
    false
  else if c < 4 then
    uPair 0 1 x y || uPair 2 3 x y || uPair (n - 2) (n - 1) x y
  else if c == 4 then
    uPair 1 2 x y || uPair (n - 3) (n - 1) x y
  else if c == 5 then
    uPair 0 3 x y || uPair 3 4 x y
  else if c == 6 then
    uPair 2 4 x y || uPair 4 5 x y
  else
    uPair (c - 3) (c - 2) x y || uPair (c - 2) (c - 1) x y

private lemma bridgeFlip_symm (n c x y : ℕ) :
    bridgeFlip n c x y = bridgeFlip n c y x := by
  dsimp [bridgeFlip]
  split_ifs
  · rfl
  · rw [uPair_symm 0 1 x y, uPair_symm 2 3 x y, uPair_symm (n - 2) (n - 1) x y]
  · rw [uPair_symm 1 2 x y, uPair_symm (n - 3) (n - 1) x y]
  · rw [uPair_symm 0 3 x y, uPair_symm 3 4 x y]
  · rw [uPair_symm 2 4 x y, uPair_symm 4 5 x y]
  · rw [uPair_symm (c - 3) (c - 2) x y, uPair_symm (c - 2) (c - 1) x y]

/-- Counterexample tournament collection on `Fin n` for `n ≥ 7`. -/
private def counterT (n : ℕ) (c u v : Fin n) : Prop :=
  if bridgeFlip n c.val u.val v.val then u.val < v.val else v.val < u.val

private lemma counterT_isTournament (n : ℕ) (c : Fin n) :
    IsTournament (counterT n c) := by
  refine ⟨fun v => by dsimp [counterT]; split_ifs <;> omega, ?_⟩
  intro u v huv
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  dsimp [counterT]
  rw [bridgeFlip_symm n c.val v.val u.val]
  cases bridgeFlip n c.val u.val v.val <;> dsimp <;> omega

/-! ### 2. Strong Rainbow Connectivity (`IsStronglyRainbowConnected (counterT n)`) -/

private lemma counterT_of_flip_true {n : ℕ} {c u w : Fin n} {cv uv wv : ℕ}
    (hc : c.val = cv) (hu : u.val = uv) (hw : w.val = wv)
    (hflip : bridgeFlip n cv uv wv = true) (hlt : uv < wv) :
    counterT n c u w := by
  unfold counterT
  rw [hc, hu, hw, hflip]
  dsimp
  exact hlt

private lemma counterT_of_flip_false {n : ℕ} {c u w : Fin n} {cv uv wv : ℕ}
    (hc : c.val = cv) (hu : u.val = uv) (hw : w.val = wv)
    (hflip : bridgeFlip n cv uv wv = false) (hlt : wv < uv) :
    counterT n c u w := by
  unfold counterT
  rw [hc, hu, hw, hflip]
  dsimp
  exact hlt

private def stepColorA (u : ℕ) : ℕ :=
  if u = 0 then 2 else if u = 1 then 4 else if u = 2 then 3 else u + 2

private lemma stepColorA_lt {n u : ℕ} (hn : 7 ≤ n) (hu : u ≤ n - 3) :
    stepColorA u < n := by
  dsimp [stepColorA]; split_ifs <;> omega

private lemma unit_step_colorA {n : ℕ} (hn : 7 ≤ n) {u : ℕ} (hu : u ≤ n - 3) :
    counterT n ⟨stepColorA u, stepColorA_lt hn hu⟩ ⟨u, by omega⟩ ⟨u + 1, by omega⟩ := by
  apply counterT_of_flip_true (cv := stepColorA u) (uv := u) (wv := u + 1) rfl rfl rfl _ (by omega)
  by_cases h0 : u = 0
  · subst h0; rfl
  · by_cases h1 : u = 1
    · subst h1; rfl
    · by_cases h2 : u = 2
      · subst h2; rfl
      · by_cases h3 : u = 3
        · subst h3; rfl
        · by_cases h4 : u = 4
          · subst h4; rfl
          · have hu5 : 5 ≤ u := by omega
            have hsc : stepColorA u = u + 2 := by dsimp [stepColorA]; split_ifs <;> omega
            rw [hsc]
            have hc2 : ¬ (u + 2 < 2) := by omega
            have hc4 : ¬ (u + 2 < 4) := by omega
            have hc_ne4 : (u + 2 == 4) = false := beq_false_of_ne (by omega)
            have hc_ne5 : (u + 2 == 5) = false := beq_false_of_ne (by omega)
            have hc_ne6 : (u + 2 == 6) = false := beq_false_of_ne (by omega)
            have hsub2 : u + 2 - 2 = u := by omega
            dsimp [bridgeFlip]
            rw [if_neg hc2, if_neg hc4, hc_ne4, hc_ne5, hc_ne6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hsub2]
            dsimp [uPair]
            simp

private lemma path_desc {n : ℕ} (hn : 7 ≤ n) {x y : Fin n} (hyx : y.val < x.val) :
    HasRainbowPath (counterT n) x y := by
  refine ⟨1, fun j => if j.val = 0 then x else y, fun _ => ⟨0, by omega⟩, ?_, ?_, rfl, rfl, ?_⟩
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp at hij
    split_ifs at hij <;> first | (apply Fin.ext; omega) | (have := congrArg Fin.val hij; omega)
  · intro i j _
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext; omega
  · intro j
    have hj0 : j.val = 0 := by have := j.isLt; omega
    dsimp only
    rw [if_pos hj0, if_neg (by omega : ¬ (j.val + 1 = 0))]
    exact counterT_of_flip_false rfl rfl rfl rfl hyx

private lemma path_asc_to_n2 {n : ℕ} (hn : 7 ≤ n) {x y : Fin n}
    (hxy : x.val < y.val) (hy : y.val ≤ n - 2) :
    HasRainbowPath (counterT n) x y := by
  let l : ℕ := y.val - x.val
  refine ⟨l,
    fun j => ⟨x.val + j.val, by have := j.isLt; dsimp [l] at *; omega⟩,
    fun j => ⟨stepColorA (x.val + j.val),
      stepColorA_lt hn (by have := j.isLt; dsimp [l] at *; omega)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := congrArg Fin.val hij; dsimp at this; apply Fin.ext; omega
  · intro i j hij
    have hval := congrArg Fin.val hij
    have hi : x.val + i.val ≤ n - 3 := by have := i.isLt; dsimp [l] at *; omega
    have hj : x.val + j.val ≤ n - 3 := by have := j.isLt; dsimp [l] at *; omega
    apply Fin.ext
    dsimp [stepColorA] at hval
    split_ifs at hval <;> try omega
  · apply Fin.ext; dsimp; try omega
  · apply Fin.ext; dsimp [l]; omega
  · intro j
    have hj : x.val + j.val ≤ n - 3 := by have := j.isLt; dsimp [l] at *; omega
    dsimp only
    have hv_eq : (⟨x.val + (j.val + 1), by have := j.isLt; dsimp [l] at *; omega⟩ : Fin n) =
        ⟨x.val + j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hv_eq]
    exact unit_step_colorA hn hj

private def stepColorB (n u : ℕ) : ℕ :=
  if u = n - 2 then 2 else if u = 1 then 4 else if u = 2 then 3 else u + 2

private lemma stepColorB_lt {n u : ℕ} (hn : 7 ≤ n) (hu1 : 1 ≤ u) (hu2 : u ≤ n - 2) :
    stepColorB n u < n := by
  dsimp [stepColorB]; split_ifs <;> omega

private lemma path_from1_to_top {n : ℕ} (hn : 7 ≤ n) {x y : Fin n}
    (hx1 : 1 ≤ x.val) (hxy : x.val < y.val) (hy : y.val = n - 1) :
    HasRainbowPath (counterT n) x y := by
  let l : ℕ := y.val - x.val
  refine ⟨l,
    fun j => ⟨x.val + j.val, by have := j.isLt; dsimp [l] at *; omega⟩,
    fun j => ⟨stepColorB n (x.val + j.val),
      stepColorB_lt hn (by omega) (by have := j.isLt; dsimp [l] at *; omega)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := congrArg Fin.val hij; dsimp at this; apply Fin.ext; omega
  · intro i j hij
    have hval := congrArg Fin.val hij
    have hi1 : 1 ≤ x.val + i.val := by omega
    have hj1 : 1 ≤ x.val + j.val := by omega
    have hi2 : x.val + i.val ≤ n - 2 := by have := i.isLt; dsimp [l] at *; omega
    have hj2 : x.val + j.val ≤ n - 2 := by have := j.isLt; dsimp [l] at *; omega
    apply Fin.ext
    dsimp [stepColorB] at hval
    split_ifs at hval <;> try omega
  · apply Fin.ext; dsimp; try omega
  · apply Fin.ext; dsimp [l]; omega
  · intro j
    let u := x.val + j.val
    have hu1 : 1 ≤ u := by dsimp [u]; omega
    have hu2 : u ≤ n - 2 := by have := j.isLt; dsimp [u, l] at *; omega
    dsimp only
    have hv_eq : (⟨x.val + (j.val + 1), by have := j.isLt; dsimp [l] at *; omega⟩ : Fin n) =
        ⟨u + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
    rw [hv_eq]
    by_cases htop : u = n - 2
    · apply counterT_of_flip_true (cv := 2) (uv := n - 2) (wv := n - 1)
      · dsimp [stepColorB]; rw [if_pos htop]
      · exact htop
      · dsimp [u]; omega
      · dsimp [bridgeFlip, uPair]; simp
      · omega
    · have hu_le : u ≤ n - 3 := by omega
      have hsc_eq : stepColorB n u = stepColorA u := by
        dsimp [stepColorB, stepColorA]; split_ifs <;> omega
      have hfin_eq : (⟨stepColorB n u, stepColorB_lt hn hu1 hu2⟩ : Fin n) =
          ⟨stepColorA u, stepColorA_lt hn hu_le⟩ := Fin.ext hsc_eq
      rw [hfin_eq]
      exact unit_step_colorA hn hu_le

private lemma path_zero_to_top {n : ℕ} (hn : 7 ≤ n) {x y : Fin n}
    (hx : x.val = 0) (hy : y.val = n - 1) :
    HasRainbowPath (counterT n) x y := by
  let l : ℕ := n - 3
  let vNat : ℕ → ℕ := fun k =>
    if k = 0 then 0
    else if k = 1 then 3
    else if k = 2 then 2
    else if k = n - 3 then n - 1
    else k + 1
  let cNat : ℕ → ℕ := fun j =>
    if j = 0 then 5
    else if j = 1 then 0
    else if j = 2 then 6
    else if j = n - 4 then 4
    else j + 4
  have hv_lt : ∀ j : Fin (l + 1), vNat j.val < n := by
    intro j; have := j.isLt; dsimp [vNat, l] at *; split_ifs <;> omega
  have hc_lt : ∀ j : Fin l, cNat j.val < n := by
    intro j; have := j.isLt; dsimp [cNat, l] at *; split_ifs <;> omega
  refine ⟨l,
    fun j => ⟨vNat j.val, hv_lt j⟩,
    fun j => ⟨cNat j.val, hc_lt j⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hval := congrArg Fin.val hij
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext
    dsimp [vNat, l] at *
    split_ifs at hval <;> omega
  · intro i j hij
    have hval := congrArg Fin.val hij
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext
    dsimp [cNat, l] at *
    split_ifs at hval <;> omega
  · apply Fin.ext; dsimp [vNat]; omega
  · apply Fin.ext
    have hl0 : l ≠ 0 := by dsimp [l]; omega
    have hl1 : l ≠ 1 := by dsimp [l]; omega
    have hl2 : l ≠ 2 := by dsimp [l]; omega
    dsimp [vNat, l]
    split_ifs <;> omega
  · intro j
    have hj : j.val < n - 3 := j.isLt
    dsimp only
    by_cases j0 : j.val = 0
    · apply counterT_of_flip_true (cv := 5) (uv := 0) (wv := 3)
      · dsimp [cNat]; rw [if_pos j0]
      · dsimp [vNat]; rw [if_pos j0]
      · dsimp [vNat]; rw [j0]; dsimp
      · rfl
      · omega
    · by_cases j1 : j.val = 1
      · apply counterT_of_flip_false (cv := 0) (uv := 3) (wv := 2)
        · dsimp [cNat]; rw [j1]; dsimp
        · dsimp [vNat]; rw [j1]; dsimp
        · dsimp [vNat]; rw [j1]; dsimp
        · rfl
        · omega
      · by_cases j2 : j.val = 2
        · apply counterT_of_flip_true (cv := 6) (uv := 2) (wv := 4)
          · dsimp [cNat]; rw [j2]; dsimp
          · dsimp [vNat]; rw [j2]; dsimp
          · dsimp [vNat]; split_ifs <;> omega
          · rfl
          · omega
        · by_cases jlast : j.val = n - 4
          · apply counterT_of_flip_true (cv := 4) (uv := n - 3) (wv := n - 1)
            · dsimp [cNat]; split_ifs <;> omega
            · dsimp [vNat]; split_ifs <;> omega
            · dsimp [vNat]; split_ifs <;> omega
            · dsimp [bridgeFlip, uPair]; simp
            · omega
          · apply counterT_of_flip_true (cv := j.val + 4) (uv := j.val + 1) (wv := j.val + 2)
            · dsimp [cNat]; split_ifs <;> omega
            · dsimp [vNat]; split_ifs <;> omega
            · dsimp [vNat]; split_ifs <;> omega
            · have hc2 : ¬ (j.val + 4 < 2) := by omega
              have hc4 : ¬ (j.val + 4 < 4) := by omega
              have ne4 : (j.val + 4 == 4) = false := beq_false_of_ne (by omega)
              have ne5 : (j.val + 4 == 5) = false := beq_false_of_ne (by omega)
              have ne6 : (j.val + 4 == 6) = false := beq_false_of_ne (by omega)
              have hp : uPair (j.val + 4 - 3) (j.val + 4 - 2) (j.val + 1) (j.val + 2) = true := by
                dsimp [uPair]
                have e1 : (j.val + 1 == j.val + 4 - 3) = true := beq_iff_eq.mpr (by omega)
                have e2 : (j.val + 2 == j.val + 4 - 2) = true := beq_iff_eq.mpr (by omega)
                rw [e1, e2]; rfl
              dsimp [bridgeFlip]
              rw [if_neg hc2, if_neg hc4, ne4, ne5, ne6]
              simp only [Bool.false_eq_true, ↓reduceIte, hp, Bool.true_or]
            · omega

private lemma counterT_isSRC {n : ℕ} (hn : 7 ≤ n) :
    IsStronglyRainbowConnected (counterT n) := by
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hy : y.val ≤ n - 2
    · exact path_asc_to_n2 hn hlt hy
    · have hy_top : y.val = n - 1 := by have := y.isLt; omega
      by_cases hx0 : x.val = 0
      · exact path_zero_to_top hn hx0 hy_top
      · exact path_from1_to_top hn (by omega) hlt hy_top
  · exact path_desc hn hgt

/-! ### 3. Non-Existence of a Transversal Hamilton Cycle (`¬ HasRainbowHamiltonCycle`) -/

private def layer (n x : ℕ) : ℕ :=
  if x ≤ 1 then 0
  else if x ≤ 3 then 1
  else if x ≤ n - 3 then x - 2
  else n - 4

private lemma layer_mono {n x y : ℕ} (hn : 7 ≤ n) (hxy : x ≤ y) :
    layer n x ≤ layer n y := by
  dsimp [layer]; split_ifs <;> omega

private lemma counterT_bulk_noninc {n : ℕ} (hn : 7 ≤ n) {c u v : Fin n}
    (hc : c.val < 4) (harc : counterT n c u v) :
    layer n v.val ≤ layer n u.val := by
  by_cases hle : v.val ≤ u.val
  · exact layer_mono hn hle
  · have hlt : u.val < v.val := by omega
    have hbf : bridgeFlip n c.val u.val v.val = true := by
      unfold counterT at harc
      cases h : bridgeFlip n c.val u.val v.val
      · rw [h] at harc; dsimp at harc; omega
      · rfl
    by_cases hc2 : c.val < 2
    · dsimp [bridgeFlip] at hbf; rw [if_pos hc2] at hbf; contradiction
    · dsimp [bridgeFlip] at hbf
      rw [if_neg hc2, if_pos hc] at hbf
      dsimp [uPair] at hbf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbf
      dsimp [layer]; split_ifs <;> omega

private lemma counterT_layer_step {n : ℕ} (hn : 7 ≤ n) {c u v : Fin n}
    (harc : counterT n c u v) :
    layer n v.val ≤ layer n u.val + 1 := by
  by_cases hle : v.val ≤ u.val
  · exact Nat.le_trans (layer_mono hn hle) (Nat.le_succ _)
  · have hu := u.isLt; have hv := v.isLt; have hc := c.isLt
    have hbf : bridgeFlip n c.val u.val v.val = true := by
      unfold counterT at harc
      cases h : bridgeFlip n c.val u.val v.val
      · rw [h] at harc; dsimp at harc; omega
      · rfl
    dsimp [bridgeFlip, uPair] at hbf
    split_ifs at hbf
    all_goals
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
      dsimp [layer]
      split_ifs <;> omega

private lemma counterT_up_cases {n : ℕ} (hn : 7 ≤ n) {c u v : Fin n}
    (harc : counterT n c u v) (hup : layer n u.val < layer n v.val) :
    (c.val = 4 ∧ ((u.val = 1 ∧ v.val = 2) ∨ (u.val = n - 3 ∧ v.val = n - 1))) ∨
    (c.val = 5 ∧ ((u.val = 0 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 4))) ∨
    (c.val = 6 ∧ ((u.val = 2 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 5))) ∨
    (7 ≤ c.val ∧ ((u.val = c.val - 3 ∧ v.val = c.val - 2) ∨
      (u.val = c.val - 2 ∧ v.val = c.val - 1))) := by
  have hc4 : 4 ≤ c.val := by
    by_contra hlt4
    have := counterT_bulk_noninc hn (by omega) harc
    omega
  have huv : u.val < v.val := by
    by_contra hge
    have := layer_mono hn (by omega : v.val ≤ u.val)
    omega
  have hbf : bridgeFlip n c.val u.val v.val = true := by
    unfold counterT at harc
    cases h : bridgeFlip n c.val u.val v.val
    · rw [h] at harc; dsimp at harc; omega
    · rfl
  dsimp [bridgeFlip] at hbf
  rw [if_neg (by omega : ¬ c.val < 2), if_neg (by omega : ¬ c.val < 4)] at hbf
  by_cases e4 : c.val = 4
  · have b4 : (c.val == 4) = true := beq_iff_eq.mpr e4
    simp [b4, uPair] at hbf
    left; refine ⟨e4, ?_⟩; omega
  · have b4 : (c.val == 4) = false := beq_false_of_ne e4
    simp only [b4, Bool.false_eq_true, ↓reduceIte] at hbf
    by_cases e5 : c.val = 5
    · have b5 : (c.val == 5) = true := beq_iff_eq.mpr e5
      simp [b5, uPair] at hbf
      right; left; refine ⟨e5, ?_⟩; omega
    · have b5 : (c.val == 5) = false := beq_false_of_ne e5
      simp only [b5, Bool.false_eq_true, ↓reduceIte] at hbf
      by_cases e6 : c.val = 6
      · have b6 : (c.val == 6) = true := beq_iff_eq.mpr e6
        simp [b6, uPair] at hbf
        right; right; left; refine ⟨e6, ?_⟩; omega
      · have b6 : (c.val == 6) = false := beq_false_of_ne e6
        simp [b6, uPair] at hbf
        right; right; right; refine ⟨by omega, ?_⟩; omega

private def cycShift {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.val + k) % n, Nat.mod_lt _ hn⟩

private lemma cycNext_shift {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) :
    cyclicNext (cycShift hn a k) = cycShift hn a (k + 1) := by
  apply Fin.ext
  have hmod : (a.val + k) % n < n := Nat.mod_lt _ hn
  change (if h : (a.val + k) % n + 1 < n then (⟨(a.val + k) % n + 1, h⟩ : Fin n)
    else ⟨0, hn⟩).val = (a.val + (k + 1)) % n
  split_ifs with hlt
  · dsimp
    have heq : a.val + (k + 1) = (a.val + k) + 1 := by omega
    conv_rhs => rw [heq, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
  · dsimp
    have h_eq_n : (a.val + k) % n + 1 = n := by omega
    have heq : a.val + (k + 1) = (a.val + k) + 1 := by omega
    conv_rhs => rw [heq, ← Nat.mod_add_mod, h_eq_n, Nat.mod_self]

private lemma cyclicNext_inj {n : ℕ} (hn : 0 < n) : Function.Injective (cyclicNext (n := n)) := by
  intro a b hab
  have hval : (if h : a.val + 1 < n then a.val + 1 else 0) =
      (if h : b.val + 1 < n then b.val + 1 else 0) := by
    have hv := congrArg Fin.val hab
    dsimp [cyclicNext] at hv
    split_ifs at hv ⊢ <;> simp_all
  have ha := a.isLt; have hb := b.isLt
  split_ifs at hval <;> apply Fin.ext <;> omega

private lemma no_inj_succ_to_fin :
    ∀ (m : ℕ) (g : Fin (m + 1) → Fin m), ¬ Function.Injective g
  | 0, g, _ => Fin.elim0 (g ⟨0, Nat.zero_lt_one⟩)
  | m + 1, g, hg => by
    let top : Fin (m + 2) := ⟨m + 1, by omega⟩
    let y : Fin (m + 1) := g top
    have hne_y : ∀ i : Fin (m + 1), (g ⟨i.val, by omega⟩).val ≠ y.val := by
      intro i heq
      have hgi : g ⟨i.val, by omega⟩ = g top := Fin.ext heq
      have hi_eq := congrArg (fun a : Fin (m + 2) => a.val) (hg hgi)
      dsimp [top] at hi_eq
      have := i.isLt
      omega
    let g' : Fin (m + 1) → Fin m := fun i =>
      let z := g ⟨i.val, by omega⟩
      ⟨if z.val < y.val then z.val else z.val - 1, by
        have := y.isLt; have := z.isLt; have := hne_y i; split_ifs <;> omega⟩
    have hg' : Function.Injective g' := by
      intro i₁ i₂ heq
      have hval := congrArg (fun a : Fin m => a.val) heq
      dsimp [g'] at hval
      have h1 := hne_y i₁
      have h2 := hne_y i₂
      have hz_eq : (g ⟨i₁.val, by omega⟩).val = (g ⟨i₂.val, by omega⟩).val := by
        split_ifs at hval <;> omega
      have hfin := hg (Fin.ext hz_eq)
      exact Fin.ext (congrArg (fun a : Fin (m + 2) => a.val) hfin)
    exact no_inj_succ_to_fin m g' hg'

private lemma fin_surjective_of_injective {m : ℕ} {f : Fin m → Fin m}
    (hf : Function.Injective f) : Function.Surjective f := by
  intro y
  cases m with
  | zero => exact Fin.elim0 y
  | succ m =>
    by_contra hno
    push Not at hno
    have hne : ∀ x : Fin (m + 1), (f x).val ≠ y.val :=
      fun x hx => hno x (Fin.ext hx)
    let g : Fin (m + 1) → Fin m := fun x =>
      ⟨if (f x).val < y.val then (f x).val else (f x).val - 1, by
        have := y.isLt; have := (f x).isLt; have := hne x; split_ifs <;> omega⟩
    have hg : Function.Injective g := by
      intro x₁ x₂ heq
      have hval := congrArg (fun a : Fin m => a.val) heq
      dsimp [g] at hval
      have h1 := hne x₁
      have h2 := hne x₂
      have hf_eq : (f x₁).val = (f x₂).val := by
        split_ifs at hval <;> omega
      exact hf (Fin.ext hf_eq)
    exact no_inj_succ_to_fin m g hg

private lemma cyclicNext_surj {n : ℕ} (hn : 0 < n) : Function.Surjective (cyclicNext (n := n)) :=
  fin_surjective_of_injective (cyclicNext_inj hn)

private lemma exists_cut_exit {n : ℕ} (hn : 0 < n) {v : Fin n → Fin n}
    (hv : Function.Bijective v) (P : Fin n → Bool)
    {x y : Fin n} (hx : P x = true) (hy : P y = false) :
    ∃ i : Fin n, P (v i) = true ∧ P (v (cyclicNext i)) = false := by
  rcases hv.surjective x with ⟨a, rfl⟩
  rcases hv.surjective y with ⟨b, rfl⟩
  by_contra hno
  push Not at hno
  have hstep : ∀ i : Fin n, P (v i) = true → P (v (cyclicNext i)) = true := by
    intro i hi
    have := hno i hi
    cases h : P (v (cyclicNext i))
    · exact False.elim (this h)
    · rfl
  have hall : ∀ k : ℕ, P (v (cycShift hn a k)) = true := by
    intro k
    induction k with
    | zero =>
      have hz : cycShift hn a 0 = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [hz]; exact hx
    | succ k ih =>
      rw [← cycNext_shift hn a k]
      exact hstep _ ih
  let k : ℕ := if a.val ≤ b.val then b.val - a.val else b.val + n - a.val
  have hk_eq : cycShift hn a k = b := by
    apply Fin.ext
    dsimp [cycShift, k]
    split_ifs with hle
    · have hs : a.val + (b.val - a.val) = b.val := by omega
      rw [hs, Nat.mod_eq_of_lt b.isLt]
    · have hs : a.val + (b.val + n - a.val) = b.val + 1 * n := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  have hb_true : P (v b) = true := by rw [← hk_eq]; exact hall k
  rw [hy] at hb_true
  contradiction

private lemma layer_eval {n : ℕ} (hn : 7 ≤ n) :
    (∀ x, x ≤ 1 → layer n x = 0) ∧
    (∀ x, 2 ≤ x → x ≤ 3 → layer n x = 1) ∧
    (∀ x, 4 ≤ x → x ≤ n - 3 → layer n x = x - 2) ∧
    (∀ x, n - 2 ≤ x → layer n x = n - 4) := by
  refine ⟨fun x _ => by dsimp [layer]; split_ifs <;> omega,
    fun x _ _ => by dsimp [layer]; split_ifs <;> omega,
    fun x _ _ => by dsimp [layer]; split_ifs <;> omega,
    fun x _ => by dsimp [layer]; split_ifs <;> omega⟩

private lemma up_step_at_s {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (harc : counterT n c u w) {s : ℕ} (hs_lt : s < n - 4)
    (hu_s : layer n u.val = s) (hw_s : layer n w.val = s + 1) :
    if s = 0 then
      (c.val = 4 ∧ u.val = 1 ∧ w.val = 2) ∨ (c.val = 5 ∧ u.val = 0 ∧ w.val = 3)
    else if s = 1 then
      (c.val = 5 ∧ u.val = 3 ∧ w.val = 4) ∨ (c.val = 6 ∧ u.val = 2 ∧ w.val = 4)
    else if s = n - 5 then
      (c.val = n - 1 ∧ u.val = n - 3 ∧ w.val = n - 2) ∨
      (c.val = n - 1 ∧ False) ∨
      (c.val = 4 ∧ u.val = n - 3 ∧ w.val = n - 1)
    else
      (c.val = s + 4 ∧ u.val = s + 2 ∧ w.val = s + 3) ∨
      (c.val = s + 5 ∧ u.val = s + 2 ∧ w.val = s + 3) := by
  have hup : layer n u.val < layer n w.val := by omega
  have hcases := counterT_up_cases hn harc hup
  have hu := u.isLt; have hw := w.isLt; have hc := c.isLt
  rcases layer_eval hn with ⟨hl0, hl1, hlm, hlt⟩
  rcases hcases with ⟨hc4, ⟨hu1, hw2⟩ | ⟨hun3, hwn1⟩⟩ |
      ⟨hc5, ⟨hu0, hw3⟩ | ⟨hu3, hw4⟩⟩ |
      ⟨hc6, ⟨hu2, hw4⟩ | ⟨hu4, hw5⟩⟩ |
      ⟨hc7, ⟨huc3, hwc2⟩ | ⟨huc2, hwc1⟩⟩
  · have hs : s = 0 := by have := hl0 u.val (by omega); omega
    rw [if_pos hs]; exact Or.inl ⟨hc4, hu1, hw2⟩
  · have hs : s = n - 5 := by have := hlm u.val (by omega) (by omega); omega
    split_ifs <;> omega
  · have hs : s = 0 := by have := hl0 u.val (by omega); omega
    rw [if_pos hs]; exact Or.inr ⟨hc5, hu0, hw3⟩
  · have hs : s = 1 := by have := hl1 u.val (by omega) (by omega); omega
    split_ifs <;> omega
  · have hs : s = 1 := by have := hl1 u.val (by omega) (by omega); omega
    split_ifs <;> omega
  · by_cases h7 : n = 7
    · have hs : s = n - 5 := by
        have := hlm u.val (by omega) (by omega); omega
      split_ifs <;> omega
    · have hs : s = 2 := by have := hlm u.val (by omega) (by omega); omega
      split_ifs <;> omega
  · have hs : s = c.val - 5 := by have := hlm u.val (by omega) (by omega); omega
    split_ifs <;> omega
  · have hs : s = c.val - 4 := by have := hlm u.val (by omega) (by omega); omega
    split_ifs <;> omega

private lemma bulk_color_asc {n : ℕ} {c u w : Fin n}
    (hc4 : c.val < 4) (huw : u.val < w.val) (harc : counterT n c u w) :
    c.val = 2 ∨ c.val = 3 := by
  by_cases hc2 : c.val < 2
  · have hb : bridgeFlip n c.val u.val w.val = false := by
      dsimp [bridgeFlip]; rw [if_pos hc2]
    unfold counterT at harc
    rw [hb] at harc
    dsimp at harc
    omega
  · omega

private lemma bulk_color_desc {n : ℕ} {c u w : Fin n}
    (hc4 : c.val < 4) (hwu : w.val < u.val)
    (hpair : (u.val = 1 ∧ w.val = 0) ∨ (u.val = 3 ∧ w.val = 2) ∨
      (u.val = n - 1 ∧ w.val = n - 2))
    (harc : counterT n c u w) :
    c.val = 0 ∨ c.val = 1 := by
  by_cases hc2 : c.val < 2
  · omega
  · have hb : bridgeFlip n c.val u.val w.val = true := by
      dsimp [bridgeFlip]
      rw [if_neg hc2, if_pos hc4]
      rcases hpair with ⟨h1, h0⟩ | ⟨h3, h2⟩ | ⟨hn1, hn2⟩
      · rw [h1, h0]; rfl
      · rw [h3, h2]; rfl
      · rw [hn1, hn2]; dsimp [uPair]; simp
    unfold counterT at harc
    rw [hb] at harc
    dsimp at harc
    omega

private lemma three_distinct_in_pair_false {n : ℕ} {c : Fin n → Fin n}
    (hc : Function.Injective c) {i₁ i₂ i₃ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a b : ℕ}
    (h1 : (c i₁).val = a ∨ (c i₁).val = b)
    (h2 : (c i₂).val = a ∨ (c i₂).val = b)
    (h3 : (c i₃).val = a ∨ (c i₃).val = b) : False := by
  have n12 : (c i₁).val ≠ (c i₂).val := fun e => h12 (hc (Fin.ext e))
  have n13 : (c i₁).val ≠ (c i₃).val := fun e => h13 (hc (Fin.ext e))
  have n23 : (c i₂).val ≠ (c i₃).val := fun e => h23 (hc (Fin.ext e))
  omega

private lemma counterT_no_RHC {n : ℕ} (hn : 7 ≤ n) :
    ¬ HasRainbowHamiltonCycle (counterT n) := by
  rintro ⟨_, v, c, hv, hc, hcyc⟩
  have hn0 : 0 < n := by omega
  let k : ℕ := n - 4
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  -- 1. For every cut s < k, there is a cycle edge exiting `layer ≤ s`.
  have hex_exit : ∀ s : Fin k, ∃ i : Fin n,
      layer n (v i).val = s.val ∧ layer n (v (cyclicNext i)).val = s.val + 1 := by
    intro s
    let P : Fin n → Bool := fun w => decide (layer n w.val ≤ s.val)
    have hx : P ⟨0, by omega⟩ = true := by
      dsimp [P, layer]; exact decide_eq_true (by omega)
    have hy : P ⟨n - 1, by omega⟩ = false := by
      dsimp [P, layer]
      have : ¬ (n - 1 ≤ 1) := by omega
      have : ¬ (n - 1 ≤ 3) := by omega
      have : ¬ (n - 1 ≤ n - 3) := by omega
      split_ifs <;> exact decide_eq_false (by dsimp [k] at *; omega)
    rcases exists_cut_exit hn0 hv P hx hy with ⟨i, hi_in, hi_out⟩
    have hle : layer n (v i).val ≤ s.val := of_decide_eq_true hi_in
    have hgt : ¬ (layer n (v (cyclicNext i)).val ≤ s.val) := of_decide_eq_false hi_out
    have hstep_le := counterT_layer_step hn (hcyc i)
    exact ⟨i, by omega, by omega⟩
  choose idx hidx_u hidx_w using hex_exit
  have hidx_inj : Function.Injective idx := by
    intro s₁ s₂ heq
    apply Fin.ext
    have h1 := hidx_u s₁
    have h2 := hidx_u s₂
    rw [heq] at h1
    omega
  have hc_ge4 : ∀ s : Fin k, 4 ≤ (c (idx s)).val := by
    intro s
    by_contra hlt4
    have hnoninc := counterT_bulk_noninc hn (by omega) (hcyc (idx s))
    have h1 := hidx_u s; have h2 := hidx_w s
    omega
  -- 2. Bijection onto bridge colors `{4, ..., n - 1}`:
  let bMap : Fin k → Fin k := fun s =>
    ⟨(c (idx s)).val - 4, by have := (c (idx s)).isLt; have := hc_ge4 s; dsimp [k]; omega⟩
  have hbMap_inj : Function.Injective bMap := by
    intro s₁ s₂ heq
    have hv_eq := congrArg Fin.val heq
    dsimp [bMap] at hv_eq
    have h1 := hc_ge4 s₁; have h2 := hc_ge4 s₂
    have hc_eq : c (idx s₁) = c (idx s₂) := Fin.ext (by omega)
    exact hidx_inj (hc.injective hc_eq)
  have hbMap_surj : Function.Surjective bMap :=
    fin_surjective_of_injective hbMap_inj
  have hc_ge4_imp_idx : ∀ i : Fin n, 4 ≤ (c i).val → ∃ s : Fin k, idx s = i := by
    intro i hi4
    rcases hbMap_surj ⟨(c i).val - 4, by have := (c i).isLt; dsimp [k]; omega⟩ with ⟨s, hs⟩
    have hval := congrArg Fin.val hs
    dsimp [bMap] at hval
    have hs4 := hc_ge4 s
    have hci : c (idx s) = c i := Fin.ext (by omega)
    exact ⟨s, hc.injective hci⟩
  -- Every non-increasing edge uses a bulk color `< 4`:
  have hbulk_of_le : ∀ i : Fin n,
      layer n (v (cyclicNext i)).val ≤ layer n (v i).val → (c i).val < 4 := by
    intro i hle
    by_contra hge4
    rcases hc_ge4_imp_idx i (by omega) with ⟨s, rfl⟩
    have h1 := hidx_u s; have h2 := hidx_w s
    omega
  -- `idx s` is the UNIQUE edge exiting `layer ≤ s.val`:
  have hunique_exit : ∀ (s : Fin k) (i : Fin n),
      layer n (v i).val ≤ s.val → i ≠ idx s → layer n (v (cyclicNext i)).val ≤ s.val := by
    intro s i hi_le hne
    by_contra hgt
    have hup : layer n (v i).val < layer n (v (cyclicNext i)).val := by omega
    have hi4 : 4 ≤ (c i).val := by
      by_contra hlt4
      have := counterT_bulk_noninc hn (by omega) (hcyc i)
      omega
    rcases hc_ge4_imp_idx i hi4 with ⟨t, rfl⟩
    have ht1 := hidx_u t; have ht2 := hidx_w t
    have hst : t = s := Fin.ext (by omega)
    exact hne (congrArg idx hst)
  -- 3. Analyze the two cycle matchings at `s = 0`:
  let s0 : Fin k := ⟨0, by omega⟩
  let s1 : Fin k := ⟨1, by omega⟩
  let slast : Fin k := ⟨n - 5, by dsimp [k]; omega⟩
  have h_at_0 := up_step_at_s hn (hcyc (idx s0)) s0.isLt (hidx_u s0) (hidx_w s0)
  dsimp [s0] at h_at_0
  rcases h_at_0 with ⟨hc0_4, hu0_1, hw0_2⟩ | ⟨hc0_5, hu0_0, hw0_3⟩
  · -- === MATCHING I: `c (idx 0) = 4` (`1 → 2`) ===
    -- Prove by downward induction `m = 0 .. n - 6` that `c (idx (n - 5 - m)) = (n - 5 - m) + 4`:
    have hmatch1 : ∀ m : ℕ, m ≤ n - 6 →
        (c (idx ⟨n - 5 - m, by dsimp [k]; omega⟩)).val = (n - 5 - m) + 4 := by
      intro m
      induction m with
      | zero =>
        intro _
        have h_last := up_step_at_s hn (hcyc (idx slast)) slast.isLt (hidx_u slast) (hidx_w slast)
        have hne0 : n - 5 ≠ 0 := by omega
        have hne1 : n - 5 ≠ 1 := by omega
        dsimp [slast] at h_last
        rw [if_neg hne0, if_neg hne1, if_pos rfl] at h_last
        rcases h_last with ⟨hcn1, _, _⟩ | ⟨_, hfalse⟩ | ⟨hc4', _, _⟩
        · change (c (idx slast)).val = (n - 5 - 0) + 4
          dsimp [slast]; omega
        · exact False.elim hfalse
        · exfalso
          have hceq : c (idx slast) = c (idx s0) := Fin.ext (by dsimp [slast, s0] at *; omega)
          have hs_eq := hidx_inj (hc.injective hceq)
          have hv_eq := congrArg Fin.val hs_eq
          dsimp [slast, s0] at hv_eq; omega
      | succ m ih =>
        intro hm_le
        have prev := ih (by omega)
        let cur : Fin k := ⟨n - 5 - (m + 1), by dsimp [k]; omega⟩
        let nxtS : Fin k := ⟨n - 5 - m, by dsimp [k]; omega⟩
        have hprev_nxt : (c (idx nxtS)).val = (n - 5 - m) + 4 := prev
        have h_cur := up_step_at_s hn (hcyc (idx cur)) cur.isLt (hidx_u cur) (hidx_w cur)
        have hcur_ne0 : cur.val ≠ 0 := by dsimp [cur]; omega
        have hcur_nelast : cur.val ≠ n - 5 := by dsimp [cur]; omega
        rw [if_neg hcur_ne0] at h_cur
        by_cases hcur1 : cur.val = 1
        · rw [if_pos hcur1] at h_cur
          rcases h_cur with ⟨hc5, _, _⟩ | ⟨hc6, _, _⟩
          · dsimp [cur] at hcur1 hc5 ⊢; omega
          · exfalso
            have hnxt2 : nxtS.val = 2 := by dsimp [nxtS, cur] at *; omega
            have hm_eq : n - 5 - m = 2 := hnxt2
            have hceq : c (idx cur) = c (idx nxtS) := Fin.ext (by omega)
            have hseq := congrArg Fin.val (hidx_inj (hc.injective hceq))
            dsimp [cur, nxtS] at hseq hcur1; omega
        · rw [if_neg hcur1, if_neg hcur_nelast] at h_cur
          rcases h_cur with ⟨hca, _, _⟩ | ⟨hcb, _, _⟩
          · dsimp [cur] at hca ⊢; omega
          · exfalso
            have hcv : cur.val = n - 5 - (m + 1) := rfl
            have hceq : c (idx cur) = c (idx nxtS) :=
              Fin.ext (by rw [hcb, hprev_nxt, hcv]; omega)
            have hseq := congrArg Fin.val (hidx_inj (hc.injective hceq))
            dsimp [cur, nxtS] at hseq; omega
    have hc1_5 : (c (idx s1)).val = 5 := by
      have h := hmatch1 (n - 6) (Nat.le_refl _)
      have heq : (⟨n - 5 - (n - 6), by dsimp [k]; omega⟩ : Fin k) = s1 := Fin.ext (by dsimp [s1]; omega)
      rw [heq] at h; omega
    have hclast : (c (idx slast)).val = n - 1 := by
      have h := hmatch1 0 (by omega)
      change (c (idx slast)).val = (n - 5 - 0) + 4 at h
      omega
    -- Deduce `idx s1` is `3 → 4` and `idx slast` is `(n - 3) → (n - 2)`:
    have h_s1_arc : (v (idx s1)).val = 3 ∧ (v (cyclicNext (idx s1))).val = 4 := by
      have h := up_step_at_s hn (hcyc (idx s1)) s1.isLt (hidx_u s1) (hidx_w s1)
      dsimp [s1] at h hc1_5
      rcases h with ⟨_, h1, h2⟩ | ⟨hc6, _, _⟩
      · exact ⟨h1, h2⟩
      · omega
    have h_slast_arc : (v (idx slast)).val = n - 3 ∧ (v (cyclicNext (idx slast))).val = n - 2 := by
      have h := up_step_at_s hn (hcyc (idx slast)) slast.isLt (hidx_u slast) (hidx_w slast)
      have hne0 : n - 5 ≠ 0 := by omega
      have hne1 : n - 5 ≠ 1 := by omega
      dsimp [slast] at h hclast
      rw [if_neg hne0, if_neg hne1, if_pos rfl] at h
      rcases h with ⟨_, h1, h2⟩ | ⟨_, hfalse⟩ | ⟨hc4', _, _⟩
      · exact ⟨h1, h2⟩
      · exact False.elim hfalse
      · omega
    -- Edge 1: `0 → 1` at `i_a` where `v i_a = 0`:
    rcases hv.surjective ⟨0, by omega⟩ with ⟨i_a, hi_a⟩
    have hi_a_val : (v i_a).val = 0 := congrArg Fin.val hi_a
    have hi_a_ne : i_a ≠ idx s0 := fun e => by rw [e] at hi_a_val; dsimp [s0] at hi_a_val; omega
    have hi_a_stay := hunique_exit s0 i_a
      (by dsimp [layer, s0]; rw [hi_a_val]; split_ifs <;> omega) hi_a_ne
    have h_irrefl_a : (v (cyclicNext i_a)).val ≠ 0 := by
      intro e
      have hv_eq : v (cyclicNext i_a) = v i_a := Fin.ext (by omega)
      have hself := hcyc i_a; rw [hv_eq] at hself
      exact (counterT_isTournament n (c i_a)).1 (v i_a) hself
    have hw_a_1 : (v (cyclicNext i_a)).val = 1 := by
      have := (v (cyclicNext i_a)).isLt
      dsimp [layer, s0] at hi_a_stay
      split_ifs at hi_a_stay <;> omega
    -- Edge 2: `2 → 3` at `i_b := cyclicNext (idx s0)` (`v i_b = 2`):
    let i_b : Fin n := cyclicNext (idx s0)
    have hi_b_val : (v i_b).val = 2 := hw0_2
    have hi_b_ne : i_b ≠ idx s1 := fun e => by rw [e] at hi_b_val; omega
    have hi_b_stay := hunique_exit s1 i_b
      (by dsimp [layer, s1]; rw [hi_b_val]; split_ifs <;> omega) hi_b_ne
    have hw_b_le3 : (v (cyclicNext i_b)).val ≤ 3 := by
      have := (v (cyclicNext i_b)).isLt
      dsimp [layer, s1] at hi_b_stay
      split_ifs at hi_b_stay <;> omega
    have hw_b_ne2 : (v (cyclicNext i_b)).val ≠ 2 := by
      intro e
      have hv_eq : v (cyclicNext i_b) = v i_b := Fin.ext (by omega)
      have hself := hcyc i_b; rw [hv_eq] at hself
      exact (counterT_isTournament n (c i_b)).1 (v i_b) hself
    have hw_b_ne1 : (v (cyclicNext i_b)).val ≠ 1 := by
      intro e
      have hv_eq : v (cyclicNext i_b) = v (cyclicNext i_a) := Fin.ext (by omega)
      have hib_ia : i_b = i_a := cyclicNext_inj hn0 (hv.injective hv_eq)
      rw [hib_ia] at hi_b_val; omega
    have hw_b_ne0 : (v (cyclicNext i_b)).val ≠ 0 := by
      intro e0
      let Q : Fin n → Bool := fun w => decide (w.val ≤ 2)
      rcases exists_cut_exit hn0 hv Q (x := ⟨0, by omega⟩) (y := ⟨3, by omega⟩)
        (by dsimp [Q]; exact decide_eq_true (by omega))
        (by dsimp [Q]; exact decide_eq_false (by omega)) with ⟨q, hq_in, hq_out⟩
      have hq_le2 : (v q).val ≤ 2 := of_decide_eq_true hq_in
      have hq_gt2 : ¬ ((v (cyclicNext q)).val ≤ 2) := of_decide_eq_false hq_out
      rcases (show (v q).val = 0 ∨ (v q).val = 1 ∨ (v q).val = 2 by omega) with q0 | q1 | q2
      · have hq_eq : q = i_a := hv.injective (Fin.ext (by omega))
        rw [hq_eq] at hq_gt2; omega
      · have hq_eq : q = idx s0 := hv.injective (Fin.ext (by dsimp [s0]; omega))
        rw [hq_eq] at hq_gt2; dsimp [s0] at hq_gt2; omega
      · have hq_eq : q = i_b := hv.injective (Fin.ext (by omega))
        rw [hq_eq] at hq_gt2; omega
    have hw_b_3 : (v (cyclicNext i_b)).val = 3 := by omega
    -- Edge 3: `(n - 2) → (n - 1)` at predecessor `i_c` of `n - 1`:
    rcases hv.surjective ⟨n - 1, by omega⟩ with ⟨pos_top, hpos_top⟩
    rcases cyclicNext_surj hn0 pos_top with ⟨i_c, hi_c_next⟩
    have hw_c_top : (v (cyclicNext i_c)).val = n - 1 := by
      rw [hi_c_next]; exact congrArg Fin.val hpos_top
    have hi_c_ne : i_c ≠ idx slast := fun e => by
      rw [e] at hw_c_top; omega
    have hi_c_not_low : ¬ (layer n (v i_c).val ≤ slast.val) := by
      intro hlow
      have hstay := hunique_exit slast i_c hlow hi_c_ne
      dsimp [layer, slast] at hstay
      rw [hw_c_top] at hstay
      split_ifs at hstay <;> omega
    have hi_c_val : (v i_c).val = n - 2 := by
      have hlt := (v i_c).isLt
      have hne_top : (v i_c).val ≠ n - 1 := by
        intro e
        have hv_eq : v (cyclicNext i_c) = v i_c := Fin.ext (by omega)
        have hself := hcyc i_c; rw [hv_eq] at hself
        exact (counterT_isTournament n (c i_c)).1 (v i_c) hself
      dsimp [layer, slast] at hi_c_not_low
      split_ifs at hi_c_not_low <;> omega
    -- All three edges `i_a, i_b, i_c` have color in `{2, 3}`:
    rcases layer_eval hn with ⟨hl0, hl1, _, hlt_top⟩
    have hca_23 : (c i_a).val = 2 ∨ (c i_a).val = 3 :=
      bulk_color_asc (u := v i_a) (w := v (cyclicNext i_a)) (hbulk_of_le i_a (by
        rw [hl0 (v (cyclicNext i_a)).val (by omega), hl0 (v i_a).val (by omega)]; omega))
        (by omega) (hcyc i_a)
    have hcb_23 : (c i_b).val = 2 ∨ (c i_b).val = 3 :=
      bulk_color_asc (u := v i_b) (w := v (cyclicNext i_b)) (hbulk_of_le i_b (by
        rw [hl1 (v (cyclicNext i_b)).val (by omega) (by omega),
          hl1 (v i_b).val (by omega) (by omega)]; omega))
        (by omega) (hcyc i_b)
    have hcc_23 : (c i_c).val = 2 ∨ (c i_c).val = 3 :=
      bulk_color_asc (u := v i_c) (w := v (cyclicNext i_c)) (hbulk_of_le i_c (by
        rw [hlt_top (v (cyclicNext i_c)).val (by omega), hlt_top (v i_c).val (by omega)]; omega))
        (by omega) (hcyc i_c)
    exact three_distinct_in_pair_false hc.injective
      (fun e => by have := congrArg (fun j => (v j).val) e; omega)
      (fun e => by have := congrArg (fun j => (v j).val) e; omega)
      (fun e => by have := congrArg (fun j => (v j).val) e; omega)
      hca_23 hcb_23 hcc_23
  · -- === MATCHING II: `c (idx 0) = 5` (`0 → 3`) ===
    have hmatch2 : ∀ (s : ℕ) (hs : s ≤ n - 6),
        (c (idx ⟨s, by dsimp [k]; omega⟩)).val = s + 5 := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa [s0] using hc0_5
      | succ s ih =>
        intro hs_le
        have prev := ih (by omega)
        let cur : Fin k := ⟨s + 1, by dsimp [k]; omega⟩
        let prv : Fin k := ⟨s, by dsimp [k]; omega⟩
        have h_cur := up_step_at_s hn (hcyc (idx cur)) cur.isLt (hidx_u cur) (hidx_w cur)
        have hcur_ne0 : cur.val ≠ 0 := by dsimp [cur]; omega
        have hcur_nelast : cur.val ≠ n - 5 := by dsimp [cur]; omega
        rw [if_neg hcur_ne0] at h_cur
        by_cases hcur1 : cur.val = 1
        · rw [if_pos hcur1] at h_cur
          rcases h_cur with ⟨hc5, _, _⟩ | ⟨hc6, _, _⟩
          · exfalso
            have hs_zero : s = 0 := by dsimp [cur] at hcur1; omega
            have hceq : c (idx cur) = c (idx prv) := Fin.ext (by dsimp [prv]; omega)
            have hseq := congrArg Fin.val (hidx_inj (hc.injective hceq))
            dsimp [cur, prv] at hseq; omega
          · dsimp [cur] at hcur1 hc6 ⊢; omega
        · rw [if_neg hcur1, if_neg hcur_nelast] at h_cur
          rcases h_cur with ⟨hca, _, _⟩ | ⟨hcb, _, _⟩
          · exfalso
            have hceq : c (idx cur) = c (idx prv) := Fin.ext (by dsimp [cur, prv] at *; omega)
            have hseq := congrArg Fin.val (hidx_inj (hc.injective hceq))
            dsimp [cur, prv] at hseq; omega
          · dsimp [cur] at hcb ⊢; omega
    have hc1_6 : (c (idx s1)).val = 6 := by
      have h := hmatch2 1 (by omega)
      simpa [s1] using h
    have hpenult : (c (idx ⟨n - 6, by dsimp [k]; omega⟩)).val = n - 1 := by
      have h := hmatch2 (n - 6) (Nat.le_refl _)
      omega
    have h_s1_arc : (v (idx s1)).val = 2 ∧ (v (cyclicNext (idx s1))).val = 4 := by
      have h := up_step_at_s hn (hcyc (idx s1)) s1.isLt (hidx_u s1) (hidx_w s1)
      dsimp [s1] at h hc1_6
      rcases h with ⟨hc5, _, _⟩ | ⟨_, h1, h2⟩
      · omega
      · exact ⟨h1, h2⟩
    have h_slast_arc : (v (idx slast)).val = n - 3 ∧ (v (cyclicNext (idx slast))).val = n - 1 := by
      have h := up_step_at_s hn (hcyc (idx slast)) slast.isLt (hidx_u slast) (hidx_w slast)
      have hne0 : n - 5 ≠ 0 := by omega
      have hne1 : n - 5 ≠ 1 := by omega
      dsimp [slast] at h
      rw [if_neg hne0, if_neg hne1, if_pos rfl] at h
      rcases h with ⟨hcn1, _, _⟩ | ⟨_, hfalse⟩ | ⟨_, h1, h2⟩
      · exfalso
        let pen : Fin k := ⟨n - 6, by dsimp [k]; omega⟩
        have hceq : c (idx slast) = c (idx pen) := Fin.ext (by dsimp [slast, pen] at *; omega)
        have hseq := congrArg Fin.val (hidx_inj (hc.injective hceq))
        dsimp [slast, pen] at hseq; omega
      · exact False.elim hfalse
      · exact ⟨h1, h2⟩
    -- Edge 1: `1 → 0` at `i_a` where `v i_a = 1`:
    rcases hv.surjective ⟨1, by omega⟩ with ⟨i_a, hi_a⟩
    have hi_a_val : (v i_a).val = 1 := congrArg Fin.val hi_a
    have hi_a_ne : i_a ≠ idx s0 := fun e => by rw [e] at hi_a_val; dsimp [s0] at hi_a_val; omega
    have hi_a_stay := hunique_exit s0 i_a
      (by dsimp [layer, s0]; rw [hi_a_val]; split_ifs <;> omega) hi_a_ne
    have h_irrefl_a : (v (cyclicNext i_a)).val ≠ 1 := by
      intro e
      have hv_eq : v (cyclicNext i_a) = v i_a := Fin.ext (by omega)
      have hself := hcyc i_a; rw [hv_eq] at hself
      exact (counterT_isTournament n (c i_a)).1 (v i_a) hself
    have hw_a_0 : (v (cyclicNext i_a)).val = 0 := by
      have := (v (cyclicNext i_a)).isLt
      dsimp [layer, s0] at hi_a_stay
      split_ifs at hi_a_stay <;> omega
    -- Edge 2: `3 → 2` at `i_b := cyclicNext (idx s0)` (`v i_b = 3`):
    let i_b : Fin n := cyclicNext (idx s0)
    have hi_b_val : (v i_b).val = 3 := hw0_3
    have hi_b_ne : i_b ≠ idx s1 := fun e => by rw [e] at hi_b_val; omega
    have hi_b_stay := hunique_exit s1 i_b
      (by dsimp [layer, s1]; rw [hi_b_val]; split_ifs <;> omega) hi_b_ne
    have hw_b_le3 : (v (cyclicNext i_b)).val ≤ 3 := by
      have := (v (cyclicNext i_b)).isLt
      dsimp [layer, s1] at hi_b_stay
      split_ifs at hi_b_stay <;> omega
    have hw_b_ne3 : (v (cyclicNext i_b)).val ≠ 3 := by
      intro e
      have hv_eq : v (cyclicNext i_b) = v i_b := Fin.ext (by omega)
      have hself := hcyc i_b; rw [hv_eq] at hself
      exact (counterT_isTournament n (c i_b)).1 (v i_b) hself
    have hw_b_ne0 : (v (cyclicNext i_b)).val ≠ 0 := by
      intro e
      have hv_eq : v (cyclicNext i_b) = v (cyclicNext i_a) := Fin.ext (by omega)
      have hib_ia : i_b = i_a := cyclicNext_inj hn0 (hv.injective hv_eq)
      rw [hib_ia] at hi_b_val; omega
    have hw_b_ne1 : (v (cyclicNext i_b)).val ≠ 1 := by
      intro e1
      let Q : Fin n → Bool := fun w => decide (w.val = 0 ∨ w.val = 1 ∨ w.val = 3)
      rcases exists_cut_exit hn0 hv Q (x := ⟨0, by omega⟩) (y := ⟨2, by omega⟩)
        (by dsimp [Q]; exact decide_eq_true (Or.inl rfl))
        (by dsimp [Q]; exact decide_eq_false (by omega)) with ⟨q, hq_in, hq_out⟩
      have hq_mem : (v q).val = 0 ∨ (v q).val = 1 ∨ (v q).val = 3 := of_decide_eq_true hq_in
      have hq_not : ¬ ((v (cyclicNext q)).val = 0 ∨ (v (cyclicNext q)).val = 1 ∨
        (v (cyclicNext q)).val = 3) := of_decide_eq_false hq_out
      rcases hq_mem with q0 | q1 | q3
      · have hq_eq : q = idx s0 := hv.injective (Fin.ext (by dsimp [s0]; omega))
        rw [hq_eq] at hq_not; dsimp [s0] at hq_not; omega
      · have hq_eq : q = i_a := hv.injective (Fin.ext (by omega))
        rw [hq_eq] at hq_not; omega
      · have hq_eq : q = i_b := hv.injective (Fin.ext (by omega))
        rw [hq_eq] at hq_not; omega
    have hw_b_2 : (v (cyclicNext i_b)).val = 2 := by omega
    -- Edge 3: `(n - 1) → (n - 2)` at predecessor `i_c` of `n - 2`:
    rcases hv.surjective ⟨n - 2, by omega⟩ with ⟨pos_n2, hpos_n2⟩
    rcases cyclicNext_surj hn0 pos_n2 with ⟨i_c, hi_c_next⟩
    have hw_c_n2 : (v (cyclicNext i_c)).val = n - 2 := by
      rw [hi_c_next]; exact congrArg Fin.val hpos_n2
    have hi_c_ne : i_c ≠ idx slast := fun e => by
      rw [e] at hw_c_n2; omega
    have hi_c_not_low : ¬ (layer n (v i_c).val ≤ slast.val) := by
      intro hlow
      have hstay := hunique_exit slast i_c hlow hi_c_ne
      dsimp [layer, slast] at hstay
      rw [hw_c_n2] at hstay
      split_ifs at hstay <;> omega
    have hi_c_val : (v i_c).val = n - 1 := by
      have hlt := (v i_c).isLt
      have hne_n2 : (v i_c).val ≠ n - 2 := by
        intro e
        have hv_eq : v (cyclicNext i_c) = v i_c := Fin.ext (by omega)
        have hself := hcyc i_c; rw [hv_eq] at hself
        exact (counterT_isTournament n (c i_c)).1 (v i_c) hself
      dsimp [layer, slast] at hi_c_not_low
      split_ifs at hi_c_not_low <;> omega
    -- All three edges `i_a, i_b, i_c` have color in `{0, 1}`:
    rcases layer_eval hn with ⟨hl0, hl1, _, hlt_top⟩
    have hca_01 : (c i_a).val = 0 ∨ (c i_a).val = 1 :=
      bulk_color_desc (u := v i_a) (w := v (cyclicNext i_a)) (hbulk_of_le i_a (by
        rw [hl0 (v (cyclicNext i_a)).val (by omega), hl0 (v i_a).val (by omega)]; omega))
        (by omega) (Or.inl ⟨hi_a_val, hw_a_0⟩) (hcyc i_a)
    have hcb_01 : (c i_b).val = 0 ∨ (c i_b).val = 1 :=
      bulk_color_desc (u := v i_b) (w := v (cyclicNext i_b)) (hbulk_of_le i_b (by
        rw [hl1 (v (cyclicNext i_b)).val (by omega) (by omega),
          hl1 (v i_b).val (by omega) (by omega)]; omega))
        (by omega) (Or.inr (Or.inl ⟨hi_b_val, hw_b_2⟩)) (hcyc i_b)
    have hcc_01 : (c i_c).val = 0 ∨ (c i_c).val = 1 :=
      bulk_color_desc (u := v i_c) (w := v (cyclicNext i_c)) (hbulk_of_le i_c (by
        rw [hlt_top (v (cyclicNext i_c)).val (by omega), hlt_top (v i_c).val (by omega)]; omega))
        (by omega) (Or.inr (Or.inr ⟨hi_c_val, hw_c_n2⟩)) (hcyc i_c)
    exact three_distinct_in_pair_false hc.injective
      (fun e => by have := congrArg (fun j => (v j).val) e; omega)
      (fun e => by have := congrArg (fun j => (v j).val) e; omega)
      (fun e => by have := congrArg (fun j => (v j).val) e; omega)
      hca_01 hcb_01 hcc_01

/-! ### 4. Settlement of `StronglyRainbowConnectedConjecture` (`answer = false`) -/

theorem lane2_not_stronglyRainbowConnectedConjecture :
    ¬ StronglyRainbowConnectedConjecture := by
  rintro ⟨N₀, _, hN₀⟩
  let n : ℕ := max N₀ 7
  have hn_ge_N₀ : N₀ ≤ n := Nat.le_max_left N₀ 7
  have hn_ge_7 : 7 ≤ n := Nat.le_max_right N₀ 7
  exact counterT_no_RHC hn_ge_7
    (hN₀ n hn_ge_N₀ (counterT n) (counterT_isTournament n) (counterT_isSRC hn_ge_7))

end ChakrabortiKimLeeSeo2307

end
