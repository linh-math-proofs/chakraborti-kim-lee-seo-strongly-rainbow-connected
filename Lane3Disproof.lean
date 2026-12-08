module

public import Defs

@[expose] public section

namespace ChakrabortiKimLeeSeo2307

/-! ### Explicit Counterexample Family `TRel n` for all `n ≥ 7` -/

/-- Upward (increasing-index) arcs in tournament `c` of the `n`-tournament family (`n ≥ 7`). -/
def isUp (n c u v : ℕ) : Prop :=
  if c = 0 ∨ c = 1 then False
  else if c = 2 ∨ c = 3 then (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = n - 2 ∧ v = n - 1)
  else if c = 4 then (u = 1 ∧ v = 2) ∨ (u = n - 3 ∧ v = n - 1)
  else if c = 5 then (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
  else if c = 6 then (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5)
  else (u = c - 3 ∧ v = c - 2) ∨ (u = c - 2 ∧ v = c - 1)

private lemma isUp_lt {n c u v : ℕ} (hn : 7 ≤ n) (h : isUp n c u v) : u < v := by
  unfold isUp at h
  split_ifs at h <;> omega

/-- The `n`-tournament collection `TRel n` on `Fin n` (`n ≥ 7`):
descending transitive order `v < u` flipped precisely on `isUp n c u v`. -/
def TRel (n : ℕ) (c u v : Fin n) : Prop :=
  isUp n c.val u.val v.val ∨ (v.val < u.val ∧ ¬ isUp n c.val v.val u.val)

private lemma trel_isTournament {n : ℕ} (hn : 7 ≤ n) (c : Fin n) :
    IsTournament (TRel n c) := by
  refine ⟨?_, ?_⟩
  · intro v h
    rcases h with hup | ⟨hlt, _⟩
    · have := isUp_lt hn hup
      omega
    · omega
  · intro u v huv
    have hne : u.val ≠ v.val := fun e => huv (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · constructor
      · intro h hvu
        rcases h with hup | ⟨hbad, _⟩
        · rcases hvu with hup' | ⟨_, hnot⟩
          · have := isUp_lt hn hup'
            omega
          · exact hnot hup
        · omega
      · intro hnot
        apply Or.inl
        by_contra hno
        apply hnot
        exact Or.inr ⟨hlt, hno⟩
    · constructor
      · intro h hvu
        rcases h with hup | ⟨_, hnot⟩
        · have := isUp_lt hn hup
          omega
        · rcases hvu with hup' | ⟨hbad, _⟩
          · exact hnot hup'
          · omega
      · intro hnot
        apply Or.inr
        refine ⟨hgt, ?_⟩
        intro hup
        exact hnot (Or.inl hup)

/-! ### Part 1: Strong Rainbow Connectivity of `TRel n` (`n ≥ 7`) -/

private lemma one_step_rainbow {n : ℕ} {T : Fin n → Fin n → Fin n → Prop}
    {x y c₀ : Fin n} (hxy : x ≠ y) (harc : T c₀ x y) : HasRainbowPath T x y := by
  refine ⟨1, fun j => if j.val = 0 then x else y, fun _ => c₀, ?_, ?_, rfl, rfl, ?_⟩
  · intro j₁ j₂ heq
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    dsimp at heq
    split_ifs at heq with h1 h2 h2
    · apply Fin.ext; omega
    · exact False.elim (hxy heq)
    · exact False.elim (hxy heq.symm)
    · apply Fin.ext; omega
  · intro j₁ j₂ _
    have := j₁.isLt; have := j₂.isLt
    apply Fin.ext; omega
  · intro j
    have hj : j.val = 0 := by have := j.isLt; omega
    simpa [hj] using harc

private lemma rainbow_subpath {n L : ℕ} {T : Fin n → Fin n → Fin n → Prop}
    (v : Fin (L + 1) → Fin n) (c : Fin L → Fin n)
    (hv : Function.Injective v) (hc : Function.Injective c)
    (hstep : ∀ j : Fin L,
      T (c j) (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
    (a b : Fin (L + 1)) (hab : a.val < b.val) :
    HasRainbowPath T (v a) (v b) := by
  have ha := a.isLt
  have hb := b.isLt
  let l := b.val - a.val
  refine ⟨l,
    fun j => v ⟨a.val + j.val, by have := j.isLt; omega⟩,
    fun j => c ⟨a.val + j.val, by have := j.isLt; omega⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ heq
    have hidx := hv heq
    have hval := congrArg Fin.val hidx
    dsimp at hval
    apply Fin.ext; omega
  · intro j₁ j₂ heq
    have hidx := hc heq
    have hval := congrArg Fin.val hidx
    dsimp at hval
    apply Fin.ext; omega
  · apply congrArg v
    apply Fin.ext; dsimp
  · apply congrArg v
    apply Fin.ext; dsimp [l]; omega
  · intro j
    have hj := j.isLt
    have h := hstep ⟨a.val + j.val, by omega⟩
    convert h using 2

private lemma isUp_bridge_lo {n c u v : ℕ} (hc7 : 7 ≤ c) (hu : u = c - 3) (hv : v = c - 2) :
    isUp n c u v := by
  unfold isUp
  split_ifs <;> omega

private lemma isUp_bridge_hi {n c u v : ℕ} (hc7 : 7 ≤ c) (hu : u = c - 2) (hv : v = c - 1) :
    isUp n c u v := by
  unfold isUp
  split_ifs <;> omega

private def c₁Nat (n j : ℕ) : ℕ :=
  if j = 0 then 4
  else if j = 1 then 2
  else if j = n - 3 then 3
  else j + 3

/-- Path `P₁` visiting `1, 2, ..., n - 1` in order with pairwise distinct colors. -/
private lemma path1_rainbow {n : ℕ} (hn : 7 ≤ n) {x y : Fin n}
    (hx : 1 ≤ x.val) (hxy : x.val < y.val) :
    HasRainbowPath (TRel n) x y := by
  let L := n - 2
  have hc₁_lt : ∀ j : ℕ, j < L → c₁Nat n j < n := by
    intro j hj; unfold c₁Nat; dsimp [L] at hj; split_ifs <;> omega
  let v₁ : Fin (L + 1) → Fin n := fun i => ⟨i.val + 1, by have := i.isLt; omega⟩
  let c₁ : Fin L → Fin n := fun j => ⟨c₁Nat n j.val, hc₁_lt j.val j.isLt⟩
  have hv₁ : Function.Injective v₁ := by
    intro i₁ i₂ heq
    have hval := congrArg Fin.val heq
    dsimp [v₁] at hval
    apply Fin.ext; omega
  have hc₁ : Function.Injective c₁ := by
    intro j₁ j₂ heq
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    have hval : c₁Nat n j₁.val = c₁Nat n j₂.val := congrArg Fin.val heq
    dsimp [L] at hj₁ hj₂
    unfold c₁Nat at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  have hstep₁ : ∀ j : Fin L,
      TRel n (c₁ j) (v₁ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (v₁ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    intro j
    have hj := j.isLt
    dsimp [L] at hj
    apply Or.inl
    change isUp n (c₁Nat n j.val) (j.val + 1) ((j.val + 1) + 1)
    by_cases hj0 : j.val = 0
    · rw [hj0]; change isUp n 4 1 2; unfold isUp; simp
    · by_cases hj1 : j.val = 1
      · rw [hj1]; change isUp n 2 2 3; unfold isUp; simp
      · by_cases hj2 : j.val = 2
        · have hc : c₁Nat n j.val = 5 := by unfold c₁Nat; split_ifs <;> omega
          rw [hc, hj2]; unfold isUp; simp
        · by_cases hj3 : j.val = 3
          · have hc : c₁Nat n j.val = 6 := by unfold c₁Nat; split_ifs <;> omega
            rw [hc, hj3]; unfold isUp; simp
          · by_cases hjn3 : j.val = n - 3
            · have hc : c₁Nat n j.val = 3 := by unfold c₁Nat; rw [hjn3]; split_ifs <;> omega
              have hu : j.val + 1 = n - 2 := by omega
              have hw : (j.val + 1) + 1 = n - 1 := by omega
              rw [hc, hw, hu]; unfold isUp; simp
            · have hc : c₁Nat n j.val = j.val + 3 := by unfold c₁Nat; simp [hj0, hj1, hjn3]
              rw [hc]
              exact isUp_bridge_hi (by omega) (by omega) (by omega)
  let a : Fin (L + 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
  let b : Fin (L + 1) := ⟨y.val - 1, by have := y.isLt; omega⟩
  have hxa : v₁ a = x := by apply Fin.ext; dsimp [v₁, a]; omega
  have hyb : v₁ b = y := by apply Fin.ext; dsimp [v₁, b]; omega
  rw [← hxa, ← hyb]
  exact rainbow_subpath v₁ c₁ hv₁ hc₁ hstep₁ a b (by dsimp [a, b]; omega)

private def v₂Nat (n i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 then 3
  else if i = 2 then 2
  else if i = n - 3 then n - 1
  else if i = n - 2 then n - 2
  else i + 1

private lemma v₂Nat_n3 {n : ℕ} (hn : 7 ≤ n) : v₂Nat n (n - 3) = n - 1 := by
  unfold v₂Nat; split_ifs <;> omega

private lemma v₂Nat_n2 {n : ℕ} (hn : 7 ≤ n) : v₂Nat n (n - 2) = n - 2 := by
  unfold v₂Nat; split_ifs <;> omega

private lemma v₂Nat_mid {n i : ℕ} (hn : 7 ≤ n) (h1 : 3 ≤ i) (h2 : i ≤ n - 4) :
    v₂Nat n i = i + 1 := by
  unfold v₂Nat; split_ifs <;> omega

private def c₂Nat (n j : ℕ) : ℕ :=
  if j = 0 then 5
  else if j = 1 then 0
  else if j = 2 then 6
  else if j = n - 4 then 4
  else if j = n - 3 then 1
  else j + 4

/-- Path `P₂` starting at `0` and visiting `0, 3, 2, 4, 5, ..., n - 3, n - 1, n - 2`. -/
private lemma path2_from_zero {n : ℕ} (hn : 7 ≤ n) {y : Fin n} (hy : 2 ≤ y.val) :
    HasRainbowPath (TRel n) ⟨0, by omega⟩ y := by
  let L := n - 2
  have hv₂_lt : ∀ i : ℕ, i < L + 1 → v₂Nat n i < n := by
    intro i hi; unfold v₂Nat; dsimp [L] at hi; split_ifs <;> omega
  have hc₂_lt : ∀ j : ℕ, j < L → c₂Nat n j < n := by
    intro j hj; unfold c₂Nat; dsimp [L] at hj; split_ifs <;> omega
  let v₂ : Fin (L + 1) → Fin n := fun i => ⟨v₂Nat n i.val, hv₂_lt i.val i.isLt⟩
  let c₂ : Fin L → Fin n := fun j => ⟨c₂Nat n j.val, hc₂_lt j.val j.isLt⟩
  have hv₂ : Function.Injective v₂ := by
    intro i₁ i₂ heq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    have hval : v₂Nat n i₁.val = v₂Nat n i₂.val := congrArg Fin.val heq
    dsimp [L] at hi₁ hi₂
    unfold v₂Nat at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  have hc₂ : Function.Injective c₂ := by
    intro j₁ j₂ heq
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    have hval : c₂Nat n j₁.val = c₂Nat n j₂.val := congrArg Fin.val heq
    dsimp [L] at hj₁ hj₂
    unfold c₂Nat at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  have hstep₂ : ∀ j : Fin L,
      TRel n (c₂ j) (v₂ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (v₂ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    intro j
    have hj := j.isLt
    dsimp [L] at hj
    change isUp n (c₂Nat n j.val) (v₂Nat n j.val) (v₂Nat n (j.val + 1)) ∨
      (v₂Nat n (j.val + 1) < v₂Nat n j.val ∧
        ¬ isUp n (c₂Nat n j.val) (v₂Nat n (j.val + 1)) (v₂Nat n j.val))
    by_cases hj0 : j.val = 0
    · left
      rw [hj0]; change isUp n 5 0 3; unfold isUp; simp
    · by_cases hj1 : j.val = 1
      · right
        rw [hj1]; change 2 < 3 ∧ ¬ isUp n 0 2 3; refine ⟨by omega, ?_⟩; unfold isUp; simp
      · by_cases hj2 : j.val = 2
        · left
          have hc : c₂Nat n j.val = 6 := by unfold c₂Nat; simp [hj2]
          have hw : v₂Nat n (j.val + 1) = 4 := by
            rw [hj2]; exact v₂Nat_mid hn (by omega) (by omega)
          have hu : v₂Nat n j.val = 2 := by rw [hj2]; rfl
          rw [hc, hu, hw]; unfold isUp; simp
        · by_cases hjn4 : j.val = n - 4
          · left
            have hc : c₂Nat n j.val = 4 := by unfold c₂Nat; rw [hjn4]; split_ifs <;> omega
            have hu : v₂Nat n j.val = n - 3 := by
              rw [hjn4]
              have hmid := v₂Nat_mid hn (i := n - 4) (by omega) (by omega)
              omega
            have hw : v₂Nat n (j.val + 1) = n - 1 := by
              rw [show j.val + 1 = n - 3 by omega]
              exact v₂Nat_n3 hn
            rw [hc, hu, hw]; unfold isUp; simp
          · by_cases hjn3 : j.val = n - 3
            · right
              have hc : c₂Nat n j.val = 1 := by unfold c₂Nat; rw [hjn3]; split_ifs <;> omega
              have hu : v₂Nat n j.val = n - 1 := by rw [hjn3]; exact v₂Nat_n3 hn
              have hw : v₂Nat n (j.val + 1) = n - 2 := by
                rw [show j.val + 1 = n - 2 by omega]
                exact v₂Nat_n2 hn
              rw [hc, hu, hw]; refine ⟨by omega, ?_⟩; unfold isUp; simp
            · left
              have hc : c₂Nat n j.val = j.val + 4 := by
                unfold c₂Nat; simp [hj0, hj1, hj2, hjn4, hjn3]
              have hu : v₂Nat n j.val = j.val + 1 := v₂Nat_mid hn (by omega) (by omega)
              have hw : v₂Nat n (j.val + 1) = j.val + 2 :=
                v₂Nat_mid hn (by omega) (by omega)
              rw [hc, hu, hw]
              exact isUp_bridge_lo (by omega) (by omega) (by omega)
  let a : Fin (L + 1) := ⟨0, by omega⟩
  have ha0 : v₂ a = ⟨0, by omega⟩ := by apply Fin.ext; change v₂Nat n 0 = 0; unfold v₂Nat; simp
  let bIdx : ℕ :=
    if y.val = 2 then 2
    else if y.val = 3 then 1
    else if y.val = n - 1 then n - 3
    else if y.val = n - 2 then n - 2
    else y.val - 1
  have hb_lt : bIdx < L + 1 := by
    have := y.isLt
    dsimp [bIdx, L]
    split_ifs <;> omega
  have hb_pos : 0 < bIdx := by
    have := y.isLt
    dsimp [bIdx]
    split_ifs <;> omega
  let b : Fin (L + 1) := ⟨bIdx, hb_lt⟩
  have hyb : v₂ b = y := by
    have hy_lt := y.isLt
    apply Fin.ext
    change v₂Nat n bIdx = y.val
    by_cases hy2 : y.val = 2
    · have hb_eq : bIdx = 2 := by dsimp [bIdx]; simp [hy2]
      rw [hb_eq, hy2]; rfl
    · by_cases hy3 : y.val = 3
      · have hb_eq : bIdx = 1 := by dsimp [bIdx]; simp [hy3]
        rw [hb_eq, hy3]; rfl
      · by_cases hyn1 : y.val = n - 1
        · have hb_eq : bIdx = n - 3 := by dsimp [bIdx]; rw [hyn1]; split_ifs <;> omega
          rw [hb_eq, hyn1]; exact v₂Nat_n3 hn
        · by_cases hyn2 : y.val = n - 2
          · have hb_eq : bIdx = n - 2 := by dsimp [bIdx]; rw [hyn2]; split_ifs <;> omega
            rw [hb_eq, hyn2]; exact v₂Nat_n2 hn
          · have hb_eq : bIdx = y.val - 1 := by dsimp [bIdx]; simp [hy2, hy3, hyn1, hyn2]
            rw [hb_eq]
            have hmid := v₂Nat_mid hn (i := y.val - 1) (by omega) (by omega)
            omega
  rw [← ha0, ← hyb]
  exact rainbow_subpath v₂ c₂ hv₂ hc₂ hstep₂ a b hb_pos

private lemma trel_src {n : ℕ} (hn : 7 ≤ n) : IsStronglyRainbowConnected (TRel n) := by
  intro x y hxy
  have hne : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hx0 : x.val = 0
    · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
      by_cases hy1 : y.val = 1
      · have hy_eq : y = ⟨1, by omega⟩ := Fin.ext hy1
        exact one_step_rainbow hxy (c₀ := ⟨2, by omega⟩) (by
          rw [hx_eq, hy_eq]
          apply Or.inl
          unfold isUp; simp)
      · rw [hx_eq]
        exact path2_from_zero hn (by omega)
    · exact path1_rainbow hn (by omega) hlt
  · exact one_step_rainbow hxy (c₀ := ⟨0, by omega⟩) (by
      apply Or.inr
      refine ⟨hgt, ?_⟩
      unfold isUp; simp)

/-! ### Part 2: Non-Existence of a Rainbow Hamilton Cycle in `TRel n` (`n ≥ 7`) -/

/-- Layer index `0, 1, ..., n - 4` on vertices `0, 1, ..., n - 1`. -/
private def layer (n u : ℕ) : ℕ :=
  if u ≤ 1 then 0
  else if u ≤ 3 then 1
  else if u ≤ n - 3 then u - 2
  else n - 4

private lemma layer_le {n : ℕ} (hn : 7 ≤ n) (u : Fin n) : layer n u.val ≤ n - 4 := by
  have := u.isLt
  unfold layer
  split_ifs <;> omega

private lemma layer_step {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n} (h : TRel n c u w) :
    layer n w.val ≤ layer n u.val + 1 := by
  have := u.isLt; have := w.isLt
  rcases h with hup | ⟨hdn, _⟩
  · unfold isUp at hup; unfold layer; split_ifs at hup ⊢ <;> omega
  · unfold layer; split_ifs <;> omega

private lemma layer_up_color {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (h : TRel n c u w) (hup : layer n u.val < layer n w.val) :
    let k := n - 4
    let r := layer n u.val
    r < k ∧ layer n w.val = r + 1 ∧ 4 ≤ c.val ∧
      (c.val - 4 = r ∨ c.val - 4 = (r + 1) % k) := by
  have := c.isLt; have := u.isLt; have := w.isLt
  dsimp only
  have hle := layer_step hn h
  have hr_lt : layer n u.val < n - 4 := by
    have hw := layer_le hn w
    omega
  have hw_eq : layer n w.val = layer n u.val + 1 := by omega
  have hlt_uw : u.val < w.val := by
    unfold layer at hup
    split_ifs at hup <;> omega
  rcases h with h_isup | ⟨hbad, _⟩
  · refine ⟨hr_lt, hw_eq, ?_, ?_⟩
    · unfold isUp at h_isup
      split_ifs at h_isup <;> (unfold layer at hup; split_ifs at hup <;> omega)
    · by_cases hlast : layer n u.val + 1 = n - 4
      · have hmod : (layer n u.val + 1) % (n - 4) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod]
        unfold isUp at h_isup
        unfold layer at hlast hup ⊢
        split_ifs at h_isup hlast hup ⊢ <;> omega
      · have hlt_mod : layer n u.val + 1 < n - 4 := by omega
        have hmod : (layer n u.val + 1) % (n - 4) = layer n u.val + 1 := Nat.mod_eq_of_lt hlt_mod
        rw [hmod]
        unfold isUp at h_isup
        unfold layer at hlt_mod hup ⊢
        split_ifs at h_isup hlt_mod hup ⊢ <;> omega
  · omega

private lemma step_c4_l0 {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hc : c.val = 4) (hu : layer n u.val = 0) (hw : layer n w.val = 1) :
    u.val = 1 ∧ w.val = 2 := by
  have := u.isLt; have := w.isLt
  unfold layer at hu hw
  have hlt : u.val < w.val := by split_ifs at hu hw <;> omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; rw [hc] at hup; split_ifs at hup hu hw <;> omega
  · omega

private lemma step_c5_l1 {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hc : c.val = 5) (hu : layer n u.val = 1) (hw : layer n w.val = 2) :
    u.val = 3 := by
  have := u.isLt; have := w.isLt
  unfold layer at hu hw
  have hlt : u.val < w.val := by split_ifs at hu hw <;> omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; rw [hc] at hup; split_ifs at hup hu hw <;> omega
  · omega

private lemma step_cn1_lk {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hc : c.val = n - 1)
    (hu : layer n u.val = n - 5) (hw : layer n w.val = n - 4) :
    w.val = n - 2 := by
  have := u.isLt; have := w.isLt
  unfold layer at hu hw
  have hlt : u.val < w.val := by split_ifs at hu hw <;> omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; rw [hc] at hup; split_ifs at hup hu hw <;> omega
  · omega

private lemma step_c5_l0 {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hc : c.val = 5) (hu : layer n u.val = 0) (hw : layer n w.val = 1) :
    u.val = 0 ∧ w.val = 3 := by
  have := u.isLt; have := w.isLt
  unfold layer at hu hw
  have hlt : u.val < w.val := by split_ifs at hu hw <;> omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; rw [hc] at hup; split_ifs at hup hu hw <;> omega
  · omega

private lemma step_c6_l1 {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hc : c.val = 6) (hu : layer n u.val = 1) (hw : layer n w.val = 2) :
    u.val = 2 := by
  have := u.isLt; have := w.isLt
  unfold layer at hu hw
  have hlt : u.val < w.val := by split_ifs at hu hw <;> omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; rw [hc] at hup; split_ifs at hup hu hw <;> omega
  · omega

private lemma step_c4_lk {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hc : c.val = 4)
    (hu : layer n u.val = n - 5) (hw : layer n w.val = n - 4) :
    w.val = n - 1 := by
  have := u.isLt; have := w.isLt
  unfold layer at hu hw
  have hlt : u.val < w.val := by split_ifs at hu hw <;> omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; rw [hc] at hup; split_ifs at hup hu hw <;> omega
  · omega

private lemma color_typeB {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hlt4 : c.val < 4)
    (hpair : (u.val = 0 ∧ w.val = 1) ∨ (u.val = 2 ∧ w.val = 3) ∨ (u.val = n - 2 ∧ w.val = n - 1)) :
    c.val = 2 ∨ c.val = 3 := by
  have hlt : u.val < w.val := by omega
  rcases htr with hup | ⟨hbad, _⟩
  · unfold isUp at hup; split_ifs at hup <;> omega
  · omega

private lemma color_typeA {n : ℕ} (hn : 7 ≤ n) {c u w : Fin n}
    (htr : TRel n c u w) (hlt4 : c.val < 4)
    (hpair : (u.val = 1 ∧ w.val = 0) ∨ (u.val = 3 ∧ w.val = 2) ∨ (u.val = n - 1 ∧ w.val = n - 2)) :
    c.val = 0 ∨ c.val = 1 := by
  rcases htr with hup | ⟨_, hnot⟩
  · have := isUp_lt hn hup; omega
  · unfold isUp at hnot; split_ifs at hnot <;> omega

private lemma layer_eq_zero_iff {n u : ℕ} (hn : 7 ≤ n) (_hu : u < n) :
    layer n u = 0 ↔ u ≤ 1 := by
  constructor
  · intro h; unfold layer at h; split_ifs at h <;> omega
  · intro h; unfold layer; simp [h]

private lemma layer_eq_one_iff {n u : ℕ} (hn : 7 ≤ n) (_hu : u < n) :
    layer n u = 1 ↔ (u = 2 ∨ u = 3) := by
  constructor
  · intro h
    unfold layer at h
    have h23 : 2 ≤ u ∧ u ≤ 3 := by split_ifs at h <;> omega
    by_cases h2 : u = 2
    · exact Or.inl h2
    · exact Or.inr (by omega)
  · intro h; unfold layer; rcases h with rfl | rfl <;> (split_ifs <;> omega)

private lemma layer_le_one_iff {n u : ℕ} (hn : 7 ≤ n) (_hu : u < n) :
    layer n u ≤ 1 ↔ u ≤ 3 := by
  constructor
  · intro h; unfold layer at h; split_ifs at h <;> omega
  · intro h; unfold layer; split_ifs <;> omega

private lemma layer_eq_top_iff {n u : ℕ} (hn : 7 ≤ n) (hu : u < n) :
    layer n u = n - 4 ↔ (u = n - 2 ∨ u = n - 1) := by
  constructor
  · intro h
    unfold layer at h
    have htop : n - 2 ≤ u := by split_ifs at h <;> omega
    by_cases hn2 : u = n - 2
    · exact Or.inl hn2
    · exact Or.inr (by omega)
  · intro h; unfold layer; rcases h with rfl | rfl <;> (split_ifs <;> omega)

private lemma cyclicNext_val {n : ℕ} (i : Fin n) :
    (cyclicNext i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold cyclicNext
  split_ifs <;> rfl

private noncomputable def iterNext {n : ℕ} : ℕ → Fin n → Fin n
  | 0, i => i
  | m + 1, i => cyclicNext (iterNext m i)

private lemma iterNext_val {n : ℕ} (a : Fin n) :
    ∀ m : ℕ, m < n →
      (iterNext m a).val = if a.val + m < n then a.val + m else a.val + m - n
  | 0, _ => by
    dsimp [iterNext]
    split_ifs with h
    · omega
    · exfalso; have := a.isLt; omega
  | m + 1, hm => by
    dsimp [iterNext]
    rw [cyclicNext_val, iterNext_val a m (by omega)]
    have := a.isLt
    split_ifs <;> omega

private lemma iterNext_reach {n : ℕ} (_hn : 1 ≤ n) (a b : Fin n) :
    ∃ d : ℕ, iterNext d a = b := by
  let d := if a.val ≤ b.val then b.val - a.val else b.val + n - a.val
  have hd_lt : d < n := by
    have := a.isLt; have := b.isLt
    dsimp [d]; split_ifs <;> omega
  refine ⟨d, Fin.ext ?_⟩
  rw [iterNext_val a d hd_lt]
  have := a.isLt; have := b.isLt
  dsimp [d]
  split_ifs <;> omega

private lemma exists_step_cross (P : ℕ → Prop) :
    ∀ d : ℕ, P 0 → ¬ P d → ∃ m : ℕ, P m ∧ ¬ P (m + 1)
  | 0, h0, hd => False.elim (hd h0)
  | d + 1, h0, hd1 => by
    by_cases hd : P d
    · exact ⟨d, hd, hd1⟩
    · exact exists_step_cross P d h0 hd

private def cyclicPrev {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma cyclicPrev_val {n : ℕ} (i : Fin n) :
    (cyclicPrev i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  unfold cyclicPrev
  split_ifs <;> rfl

private lemma cyclicNext_prev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cyclicNext (cyclicPrev i) = i := by
  have := i.isLt
  apply Fin.ext
  rw [cyclicNext_val, cyclicPrev_val]
  split_ifs <;> omega

private lemma no_self_next {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicNext i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  have h1 := cyclicNext_val i
  have := i.isLt
  rw [h1] at hval
  split_ifs at hval <;> omega

private lemma no_two_cycle_next {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicNext (cyclicNext i) ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  have h1 := cyclicNext_val i
  have h2 := cyclicNext_val (cyclicNext i)
  have := i.isLt
  rw [h2, h1] at hval
  split_ifs at hval <;> omega

private lemma no_three_cycle_next {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    cyclicNext (cyclicNext (cyclicNext i)) ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  have h1 := cyclicNext_val i
  have h2 := cyclicNext_val (cyclicNext i)
  have h3 := cyclicNext_val (cyclicNext (cyclicNext i))
  have := i.isLt
  rw [h3, h2, h1] at hval
  split_ifs at hval <;> omega

private lemma cycle_perm_dichotomy {k : ℕ} (hk : 2 ≤ k) (f : Fin k → Fin k)
    (hinj : Function.Injective f) (hstep : ∀ r : Fin k, f r = r ∨ f r = cyclicNext r) :
    (∀ r : Fin k, f r = r) ∨ (∀ r : Fin k, f r = cyclicNext r) := by
  by_cases hex : ∃ r₀ : Fin k, f r₀ = cyclicNext r₀
  · right
    rcases hex with ⟨r₀, hr₀⟩
    have hiter : ∀ m : ℕ, f (iterNext m r₀) = cyclicNext (iterNext m r₀) := by
      intro m
      induction m with
      | zero => exact hr₀
      | succ m ih =>
        let cur := iterNext m r₀
        let nxt := cyclicNext cur
        change f nxt = cyclicNext nxt
        rcases hstep nxt with hfix | hshf
        · exfalso
          have heq : f nxt = f cur := by rw [hfix, ih]
          exact no_self_next hk cur (hinj heq)
        · exact hshf
    intro r
    rcases iterNext_reach (by omega) r₀ r with ⟨d, rfl⟩
    exact hiter d
  · left
    intro r
    rcases hstep r with hfix | hshf
    · exact hfix
    · exact False.elim (hex ⟨r, hshf⟩)

private lemma no_rhc_match1 {n : ℕ} (hn : 7 ≤ n) (v c : Fin n → Fin n)
    (hv : Function.Bijective v) (hc : Function.Bijective c)
    (hcyc : ∀ i : Fin n, TRel n (c i) (v i) (v (cyclicNext i)))
    (idx : Fin (n - 4) → Fin n)
    (hidx_spec : ∀ r : Fin (n - 4),
      layer n (v (idx r)).val = r.val ∧ layer n (v (cyclicNext (idx r))).val = r.val + 1)
    (hunique_up : ∀ (i : Fin n) (r : Fin (n - 4)),
      layer n (v i).val = r.val → layer n (v (cyclicNext i)).val > r.val → i = idx r)
    (hsame_layer_color : ∀ i : Fin n,
      layer n (v i).val = layer n (v (cyclicNext i)).val → (c i).val < 4)
    (hc0 : (c (idx ⟨0, by omega⟩)).val = 4)
    (hc1 : (c (idx ⟨1, by omega⟩)).val = 5)
    (hck : (c (idx ⟨n - 5, by omega⟩)).val = n - 1) : False := by
  let r0 : Fin (n - 4) := ⟨0, by omega⟩
  let r1 : Fin (n - 4) := ⟨1, by omega⟩
  let rk : Fin (n - 4) := ⟨n - 5, by omega⟩
  have he0 : (v (idx r0)).val = 1 ∧ (v (cyclicNext (idx r0))).val = 2 :=
    step_c4_l0 hn (hcyc (idx r0)) hc0 (hidx_spec r0).1 (hidx_spec r0).2
  have he1 : (v (idx r1)).val = 3 :=
    step_c5_l1 hn (hcyc (idx r1)) hc1 (hidx_spec r1).1 (hidx_spec r1).2
  have hek : (v (cyclicNext (idx rk))).val = n - 2 :=
    step_cn1_lk hn (hcyc (idx rk)) hck (hidx_spec rk).1 (by
      have hrk : rk.val = n - 5 := rfl
      have h := (hidx_spec rk).2; rw [hrk] at h; omega)
  rcases hv.surjective ⟨0, by omega⟩ with ⟨p₀, hp₀⟩
  rcases hv.surjective ⟨n - 1, by omega⟩ with ⟨i_top, hi_top⟩
  have hvp₀ : (v p₀).val = 0 := congrArg Fin.val hp₀
  have hlp₀ : layer n (v p₀).val = 0 := (layer_eq_zero_iff hn (v p₀).isLt).mpr (by omega)
  have hvp₀_next : (v (cyclicNext p₀)).val = 1 := by
    have hnot_up : ¬ layer n (v (cyclicNext p₀)).val > 0 := by
      intro hgt
      have heq := hunique_up p₀ r0 hlp₀ hgt
      rw [heq] at hvp₀; omega
    have hle1 : (v (cyclicNext p₀)).val ≤ 1 :=
      (layer_eq_zero_iff hn (v (cyclicNext p₀)).isLt).mp (by omega)
    have hne0 : (v (cyclicNext p₀)).val ≠ 0 := by
      intro heq0
      have : v (cyclicNext p₀) = v p₀ := Fin.ext (by omega)
      exact no_self_next (by omega) p₀ (hv.injective this)
    omega
  have hp₀_next_eq : cyclicNext p₀ = idx r0 := hv.injective (Fin.ext (by omega))
  let p₁ := cyclicNext (idx r0)
  have hvp₁ : (v p₁).val = 2 := he0.2
  have hlp₁ : layer n (v p₁).val = 1 := (layer_eq_one_iff hn (v p₁).isLt).mpr (Or.inl hvp₁)
  have hvp₁_next : (v (cyclicNext p₁)).val = 3 := by
    have hnot_up : ¬ layer n (v (cyclicNext p₁)).val > 1 := by
      intro hgt
      have heq := hunique_up p₁ r1 hlp₁ hgt
      rw [heq] at hvp₁; omega
    have hle3 : (v (cyclicNext p₁)).val ≤ 3 :=
      (layer_le_one_iff hn (v (cyclicNext p₁)).isLt).mp (by omega)
    have hne0 : (v (cyclicNext p₁)).val ≠ 0 := by
      intro heq0
      have : v (cyclicNext p₁) = v p₀ := Fin.ext (by omega)
      have hcyc3 : cyclicNext (cyclicNext (cyclicNext p₀)) = p₀ := by
        dsimp [p₁] at this
        rw [← hp₀_next_eq] at this
        exact hv.injective this
      exact no_three_cycle_next (by omega) p₀ hcyc3
    have hne1 : (v (cyclicNext p₁)).val ≠ 1 := by
      intro heq1
      have : v (cyclicNext p₁) = v (idx r0) := Fin.ext (by omega)
      exact no_two_cycle_next (by omega) (idx r0) (hv.injective this)
    have hne2 : (v (cyclicNext p₁)).val ≠ 2 := by
      intro heq2
      have : v (cyclicNext p₁) = v p₁ := Fin.ext (by omega)
      exact no_self_next (by omega) p₁ (hv.injective this)
    omega
  let p₂ := cyclicPrev i_top
  have hp₂_next : cyclicNext p₂ = i_top := cyclicNext_prev (by omega) i_top
  have hvp₂_next : (v (cyclicNext p₂)).val = n - 1 := by
    rw [hp₂_next]; exact congrArg Fin.val hi_top
  have hlp₂_next : layer n (v (cyclicNext p₂)).val = n - 4 :=
    (layer_eq_top_iff hn (v (cyclicNext p₂)).isLt).mpr (Or.inr hvp₂_next)
  have hvp₂ : (v p₂).val = n - 2 := by
    have hstep_p2 := layer_step hn (hcyc p₂)
    have hle_p2 := layer_le hn (v p₂)
    have hnot_k1 : layer n (v p₂).val ≠ n - 5 := by
      intro heqk1
      have heq := hunique_up p₂ rk heqk1 (by dsimp [rk]; omega)
      rw [heq] at hvp₂_next; omega
    have htop := (layer_eq_top_iff hn (v p₂).isLt).mp (by omega)
    have hne_top : (v p₂).val ≠ n - 1 := by
      intro heqn1
      have : v p₂ = v (cyclicNext p₂) := Fin.ext (by omega)
      exact no_self_next (by omega) p₂ (hv.injective this).symm
    omega
  have hcp₀ : (c p₀).val = 2 ∨ (c p₀).val = 3 := by
    have hlp₀' : layer n (v (cyclicNext p₀)).val = 0 :=
      (layer_eq_zero_iff hn (v (cyclicNext p₀)).isLt).mpr (by omega)
    exact color_typeB hn (hcyc p₀) (hsame_layer_color p₀ (by omega)) (Or.inl ⟨hvp₀, hvp₀_next⟩)
  have hcp₁ : (c p₁).val = 2 ∨ (c p₁).val = 3 := by
    have hlp₁' : layer n (v (cyclicNext p₁)).val = 1 :=
      (layer_eq_one_iff hn (v (cyclicNext p₁)).isLt).mpr (Or.inr hvp₁_next)
    exact color_typeB hn (hcyc p₁) (hsame_layer_color p₁ (by omega))
      (Or.inr (Or.inl ⟨hvp₁, hvp₁_next⟩))
  have hcp₂ : (c p₂).val = 2 ∨ (c p₂).val = 3 := by
    have hlp₂ : layer n (v p₂).val = n - 4 :=
      (layer_eq_top_iff hn (v p₂).isLt).mpr (Or.inl hvp₂)
    exact color_typeB hn (hcyc p₂) (hsame_layer_color p₂ (by omega))
      (Or.inr (Or.inr ⟨hvp₂, hvp₂_next⟩))
  have hne01 : (c p₀).val ≠ (c p₁).val := fun e => by
    have hp := hc.injective (Fin.ext e); rw [hp] at hvp₀; omega
  have hne02 : (c p₀).val ≠ (c p₂).val := fun e => by
    have hp := hc.injective (Fin.ext e); rw [hp] at hvp₀; omega
  have hne12 : (c p₁).val ≠ (c p₂).val := fun e => by
    have hp := hc.injective (Fin.ext e); rw [hp] at hvp₁; omega
  omega

private lemma no_rhc_match2 {n : ℕ} (hn : 7 ≤ n) (v c : Fin n → Fin n)
    (hv : Function.Bijective v) (hc : Function.Bijective c)
    (hcyc : ∀ i : Fin n, TRel n (c i) (v i) (v (cyclicNext i)))
    (idx : Fin (n - 4) → Fin n)
    (hidx_spec : ∀ r : Fin (n - 4),
      layer n (v (idx r)).val = r.val ∧ layer n (v (cyclicNext (idx r))).val = r.val + 1)
    (hunique_up : ∀ (i : Fin n) (r : Fin (n - 4)),
      layer n (v i).val = r.val → layer n (v (cyclicNext i)).val > r.val → i = idx r)
    (hsame_layer_color : ∀ i : Fin n,
      layer n (v i).val = layer n (v (cyclicNext i)).val → (c i).val < 4)
    (hc0 : (c (idx ⟨0, by omega⟩)).val = 5)
    (hc1 : (c (idx ⟨1, by omega⟩)).val = 6)
    (hck : (c (idx ⟨n - 5, by omega⟩)).val = 4) : False := by
  let r0 : Fin (n - 4) := ⟨0, by omega⟩
  let r1 : Fin (n - 4) := ⟨1, by omega⟩
  let rk : Fin (n - 4) := ⟨n - 5, by omega⟩
  have he0 : (v (idx r0)).val = 0 ∧ (v (cyclicNext (idx r0))).val = 3 :=
    step_c5_l0 hn (hcyc (idx r0)) hc0 (hidx_spec r0).1 (hidx_spec r0).2
  have he1 : (v (idx r1)).val = 2 :=
    step_c6_l1 hn (hcyc (idx r1)) hc1 (hidx_spec r1).1 (hidx_spec r1).2
  have hek : (v (cyclicNext (idx rk))).val = n - 1 :=
    step_c4_lk hn (hcyc (idx rk)) hck (hidx_spec rk).1 (by
      have hrk : rk.val = n - 5 := rfl
      have h := (hidx_spec rk).2; rw [hrk] at h; omega)
  rcases hv.surjective ⟨1, by omega⟩ with ⟨q₀, hq₀⟩
  rcases hv.surjective ⟨n - 2, by omega⟩ with ⟨i_n2, hi_n2⟩
  have hvq₀ : (v q₀).val = 1 := congrArg Fin.val hq₀
  have hlq₀ : layer n (v q₀).val = 0 := (layer_eq_zero_iff hn (v q₀).isLt).mpr (by omega)
  have hvq₀_next : (v (cyclicNext q₀)).val = 0 := by
    have hnot_up : ¬ layer n (v (cyclicNext q₀)).val > 0 := by
      intro hgt
      have heq := hunique_up q₀ r0 hlq₀ hgt
      rw [heq] at hvq₀; omega
    have hle1 : (v (cyclicNext q₀)).val ≤ 1 :=
      (layer_eq_zero_iff hn (v (cyclicNext q₀)).isLt).mp (by omega)
    have hne1 : (v (cyclicNext q₀)).val ≠ 1 := by
      intro heq1
      have : v (cyclicNext q₀) = v q₀ := Fin.ext (by omega)
      exact no_self_next (by omega) q₀ (hv.injective this)
    omega
  have hq₀_next_eq : cyclicNext q₀ = idx r0 := hv.injective (Fin.ext (by omega))
  let q₁ := cyclicNext (idx r0)
  have hvq₁ : (v q₁).val = 3 := he0.2
  have hlq₁ : layer n (v q₁).val = 1 := (layer_eq_one_iff hn (v q₁).isLt).mpr (Or.inr hvq₁)
  have hvq₁_next : (v (cyclicNext q₁)).val = 2 := by
    have hnot_up : ¬ layer n (v (cyclicNext q₁)).val > 1 := by
      intro hgt
      have heq := hunique_up q₁ r1 hlq₁ hgt
      rw [heq] at hvq₁; omega
    have hle3 : (v (cyclicNext q₁)).val ≤ 3 :=
      (layer_le_one_iff hn (v (cyclicNext q₁)).isLt).mp (by omega)
    have hne1 : (v (cyclicNext q₁)).val ≠ 1 := by
      intro heq1
      have : v (cyclicNext q₁) = v q₀ := Fin.ext (by omega)
      have hcyc3 : cyclicNext (cyclicNext (cyclicNext q₀)) = q₀ := by
        dsimp [q₁] at this
        rw [← hq₀_next_eq] at this
        exact hv.injective this
      exact no_three_cycle_next (by omega) q₀ hcyc3
    have hne0 : (v (cyclicNext q₁)).val ≠ 0 := by
      intro heq0
      have : v (cyclicNext q₁) = v (idx r0) := Fin.ext (by omega)
      exact no_two_cycle_next (by omega) (idx r0) (hv.injective this)
    have hne3 : (v (cyclicNext q₁)).val ≠ 3 := by
      intro heq3
      have : v (cyclicNext q₁) = v q₁ := Fin.ext (by omega)
      exact no_self_next (by omega) q₁ (hv.injective this)
    omega
  let q₂ := cyclicPrev i_n2
  have hq₂_next : cyclicNext q₂ = i_n2 := cyclicNext_prev (by omega) i_n2
  have hvq₂_next : (v (cyclicNext q₂)).val = n - 2 := by
    rw [hq₂_next]; exact congrArg Fin.val hi_n2
  have hlq₂_next : layer n (v (cyclicNext q₂)).val = n - 4 :=
    (layer_eq_top_iff hn (v (cyclicNext q₂)).isLt).mpr (Or.inl hvq₂_next)
  have hvq₂ : (v q₂).val = n - 1 := by
    have hstep_q2 := layer_step hn (hcyc q₂)
    have hle_q2 := layer_le hn (v q₂)
    have hnot_k1 : layer n (v q₂).val ≠ n - 5 := by
      intro heqk1
      have heq := hunique_up q₂ rk heqk1 (by dsimp [rk]; omega)
      rw [heq] at hvq₂_next; omega
    have htop := (layer_eq_top_iff hn (v q₂).isLt).mp (by omega)
    have hne_n2 : (v q₂).val ≠ n - 2 := by
      intro heqn2
      have : v q₂ = v (cyclicNext q₂) := Fin.ext (by omega)
      exact no_self_next (by omega) q₂ (hv.injective this).symm
    omega
  have hcq₀ : (c q₀).val = 0 ∨ (c q₀).val = 1 := by
    have hlq₀' : layer n (v (cyclicNext q₀)).val = 0 :=
      (layer_eq_zero_iff hn (v (cyclicNext q₀)).isLt).mpr (by omega)
    exact color_typeA hn (hcyc q₀) (hsame_layer_color q₀ (by omega)) (Or.inl ⟨hvq₀, hvq₀_next⟩)
  have hcq₁ : (c q₁).val = 0 ∨ (c q₁).val = 1 := by
    have hlq₁' : layer n (v (cyclicNext q₁)).val = 1 :=
      (layer_eq_one_iff hn (v (cyclicNext q₁)).isLt).mpr (Or.inl hvq₁_next)
    exact color_typeA hn (hcyc q₁) (hsame_layer_color q₁ (by omega))
      (Or.inr (Or.inl ⟨hvq₁, hvq₁_next⟩))
  have hcq₂ : (c q₂).val = 0 ∨ (c q₂).val = 1 := by
    have hlq₂ : layer n (v q₂).val = n - 4 :=
      (layer_eq_top_iff hn (v q₂).isLt).mpr (Or.inr hvq₂)
    exact color_typeA hn (hcyc q₂) (hsame_layer_color q₂ (by omega))
      (Or.inr (Or.inr ⟨hvq₂, hvq₂_next⟩))
  have hne01 : (c q₀).val ≠ (c q₁).val := fun e => by
    have hp := hc.injective (Fin.ext e); rw [hp] at hvq₀; omega
  have hne02 : (c q₀).val ≠ (c q₂).val := fun e => by
    have hp := hc.injective (Fin.ext e); rw [hp] at hvq₀; omega
  have hne12 : (c q₁).val ≠ (c q₂).val := fun e => by
    have hp := hc.injective (Fin.ext e); rw [hp] at hvq₁; omega
  omega

private lemma trel_no_rhc {n : ℕ} (hn : 7 ≤ n) : ¬ HasRainbowHamiltonCycle (TRel n) := by
  rintro ⟨_, v, c, hv, hc, hcyc⟩
  rcases hv.surjective ⟨0, by omega⟩ with ⟨i_zero, hi_zero⟩
  rcases hv.surjective ⟨n - 1, by omega⟩ with ⟨i_top, hi_top⟩
  have hex_cross : ∀ r : Fin (n - 4),
      ∃ i : Fin n, layer n (v i).val = r.val ∧ layer n (v (cyclicNext i)).val = r.val + 1 := by
    intro r
    rcases iterNext_reach (by omega) i_zero i_top with ⟨d, hd⟩
    let P : ℕ → Prop := fun m => layer n (v (iterNext m i_zero)).val ≤ r.val
    have hP0 : P 0 := by
      dsimp [P, iterNext]; rw [hi_zero]
      have := (layer_eq_zero_iff hn (by omega : 0 < n)).mpr (by omega)
      dsimp at *; omega
    have hPd : ¬ P d := by
      dsimp [P]; rw [hd, hi_top]
      have hr := r.isLt
      have htop := (layer_eq_top_iff hn (by omega : n - 1 < n)).mpr (Or.inr rfl)
      dsimp at *; omega
    rcases exists_step_cross P d hP0 hPd with ⟨m, hm, hm1⟩
    let i := iterNext m i_zero
    have hle : layer n (v i).val ≤ r.val := hm
    have hgt : ¬ layer n (v (cyclicNext i)).val ≤ r.val := hm1
    have hstep_le := layer_step hn (hcyc i)
    exact ⟨i, by omega, by omega⟩
  have ⟨idx, hidx_spec⟩ : ∃ idx : Fin (n - 4) → Fin n, ∀ r : Fin (n - 4),
      layer n (v (idx r)).val = r.val ∧ layer n (v (cyclicNext (idx r))).val = r.val + 1 :=
    ⟨fun r => Classical.choose (hex_cross r), fun r => Classical.choose_spec (hex_cross r)⟩
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ heq
    apply Fin.ext
    have h1 := (hidx_spec r₁).1; have h2 := (hidx_spec r₂).1
    rw [heq] at h1; omega
  have hc_ge4 : ∀ r : Fin (n - 4), 4 ≤ (c (idx r)).val := by
    intro r
    have hup : layer n (v (idx r)).val < layer n (v (cyclicNext (idx r))).val := by
      have := (hidx_spec r).1; have := (hidx_spec r).2; omega
    exact (layer_up_color hn (hcyc (idx r)) hup).2.2.1
  let f : Fin (n - 4) → Fin (n - 4) := fun r =>
    ⟨(c (idx r)).val - 4, by have := (c (idx r)).isLt; have := hc_ge4 r; omega⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have hval := congrArg Fin.val heq
    dsimp [f] at hval
    have g1 := hc_ge4 r₁; have g2 := hc_ge4 r₂
    have hceq : c (idx r₁) = c (idx r₂) := Fin.ext (by omega)
    exact hidx_inj (hc.injective hceq)
  have hf_step : ∀ r : Fin (n - 4), f r = r ∨ f r = cyclicNext r := by
    intro r
    have hr := r.isLt
    have h1 := (hidx_spec r).1; have h2 := (hidx_spec r).2
    have hup : layer n (v (idx r)).val < layer n (v (cyclicNext (idx r))).val := by omega
    have hcol := (layer_up_color hn (hcyc (idx r)) hup).2.2.2
    rw [h1] at hcol
    rcases hcol with hfix | hshf
    · left; apply Fin.ext; dsimp [f]; exact hfix
    · right
      apply Fin.ext
      rw [cyclicNext_val]
      dsimp [f]
      split_ifs with hlt
      · have hmod : (r.val + 1) % (n - 4) = r.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hmod] at hshf; exact hshf
      · have heqk : r.val + 1 = n - 4 := by omega
        rw [heqk, Nat.mod_self] at hshf; exact hshf
  have hdich := cycle_perm_dichotomy (by omega) f hf_inj hf_step
  have hf_surj : Function.Surjective f := by
    intro s
    rcases hdich with hmatch1 | hmatch2
    · exact ⟨s, hmatch1 s⟩
    · exact ⟨cyclicPrev s, (hmatch2 (cyclicPrev s)).trans (cyclicNext_prev (by omega) s)⟩
  have hcolor_ge4_eq_idx : ∀ i : Fin n, 4 ≤ (c i).val → ∃ r : Fin (n - 4), i = idx r := by
    intro i hge4
    let s : Fin (n - 4) := ⟨(c i).val - 4, by have := (c i).isLt; omega⟩
    rcases hf_surj s with ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    dsimp [f, s] at hval
    have g := hc_ge4 r
    have hceq : c i = c (idx r) := Fin.ext (by omega)
    exact ⟨r, hc.injective hceq⟩
  have hunique_up : ∀ (i : Fin n) (r : Fin (n - 4)),
      layer n (v i).val = r.val → layer n (v (cyclicNext i)).val > r.val → i = idx r := by
    intro i r hlr hgt
    have hup : layer n (v i).val < layer n (v (cyclicNext i)).val := by omega
    have hge4 := (layer_up_color hn (hcyc i) hup).2.2.1
    rcases hcolor_ge4_eq_idx i hge4 with ⟨r', rfl⟩
    have hr' := (hidx_spec r').1
    have : r' = r := Fin.ext (by omega)
    rw [this]
  have hsame_layer_color : ∀ i : Fin n,
      layer n (v i).val = layer n (v (cyclicNext i)).val → (c i).val < 4 := by
    intro i hsame
    by_contra hge
    rcases hcolor_ge4_eq_idx i (by omega) with ⟨r, rfl⟩
    have h1 := (hidx_spec r).1; have h2 := (hidx_spec r).2
    omega
  rcases hdich with hmatch1 | hmatch2
  · let r0 : Fin (n - 4) := ⟨0, by omega⟩
    let r1 : Fin (n - 4) := ⟨1, by omega⟩
    let rk : Fin (n - 4) := ⟨n - 5, by omega⟩
    have hr0_val : r0.val = 0 := rfl
    have hr1_val : r1.val = 1 := rfl
    have hrk_val : rk.val = n - 5 := rfl
    have hc0 : (c (idx r0)).val = 4 := by
      have h := congrArg Fin.val (hmatch1 r0); dsimp [f] at h; have := hc_ge4 r0; omega
    have hc1 : (c (idx r1)).val = 5 := by
      have h := congrArg Fin.val (hmatch1 r1); dsimp [f] at h; have := hc_ge4 r1; omega
    have hck : (c (idx rk)).val = n - 1 := by
      have h := congrArg Fin.val (hmatch1 rk); dsimp [f] at h; have := hc_ge4 rk; omega
    exact no_rhc_match1 hn v c hv hc hcyc idx hidx_spec hunique_up hsame_layer_color hc0 hc1 hck
  · let r0 : Fin (n - 4) := ⟨0, by omega⟩
    let r1 : Fin (n - 4) := ⟨1, by omega⟩
    let rk : Fin (n - 4) := ⟨n - 5, by omega⟩
    have hr0_val : r0.val = 0 := rfl
    have hr1_val : r1.val = 1 := rfl
    have hrk_val : rk.val = n - 5 := rfl
    have hc0 : (c (idx r0)).val = 5 := by
      have h := congrArg Fin.val (hmatch2 r0)
      rw [cyclicNext_val] at h; dsimp [f] at h; rw [hr0_val] at h
      have := hc_ge4 r0; split_ifs at h <;> omega
    have hc1 : (c (idx r1)).val = 6 := by
      have h := congrArg Fin.val (hmatch2 r1)
      rw [cyclicNext_val] at h; dsimp [f] at h; rw [hr1_val] at h
      have := hc_ge4 r1; split_ifs at h <;> omega
    have hck : (c (idx rk)).val = 4 := by
      have h := congrArg Fin.val (hmatch2 rk)
      rw [cyclicNext_val] at h; dsimp [f] at h; rw [hrk_val] at h
      have := hc_ge4 rk; split_ifs at h <;> omega
    exact no_rhc_match2 hn v c hv hc hcyc idx hidx_spec hunique_up hsame_layer_color hc0 hc1 hck

theorem not_stronglyRainbowConnectedConjecture : ¬ StronglyRainbowConnectedConjecture := by
  rintro ⟨N₀, _, hN₀⟩
  let n := max N₀ 7
  have hn7 : 7 ≤ n := Nat.le_max_right N₀ 7
  have hN₀_le : N₀ ≤ n := Nat.le_max_left N₀ 7
  have hrhc := hN₀ n hN₀_le (TRel n) (trel_isTournament hn7) (trel_src hn7)
  exact trel_no_rhc hn7 hrhc

end ChakrabortiKimLeeSeo2307

end
