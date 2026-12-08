module

public import Defs
import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ChakrabortiKimLeeSeo2307

/-! ### Self-Contained Height-Potential Disproof for All `n ≥ 7` (`Lane 1`) -/

private def symPairL1 (a b x y : ℕ) : Bool :=
  (x == a && y == b) || (x == b && y == a)

private lemma symPairL1_comm (a b x y : ℕ) : symPairL1 a b x y = symPairL1 a b y x := by
  dsimp [symPairL1]
  cases (x == a) <;> cases (y == b) <;> cases (x == b) <;> cases (y == a) <;> rfl

private lemma symPairL1_eq_true_iff (a b x y : ℕ) :
    symPairL1 a b x y = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp [symPairL1, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private def flipPredL1 (n c u v : ℕ) : Bool :=
  if c < 2 then false
  else if c < 4 then
    symPairL1 0 1 u v || symPairL1 2 3 u v || symPairL1 (n - 2) (n - 1) u v
  else if c = 4 then
    symPairL1 1 2 u v || symPairL1 (n - 3) (n - 1) u v
  else if c = 5 then
    symPairL1 0 3 u v || symPairL1 3 4 u v
  else if c = 6 then
    symPairL1 2 4 u v || symPairL1 4 5 u v
  else
    symPairL1 (c - 3) (c - 2) u v || symPairL1 (c - 2) (c - 1) u v

private lemma flipPredL1_comm (n c u v : ℕ) : flipPredL1 n c u v = flipPredL1 n c v u := by
  dsimp [flipPredL1]
  split_ifs
  · rfl
  · rw [symPairL1_comm 0 1 u v, symPairL1_comm 2 3 u v, symPairL1_comm (n - 2) (n - 1) u v]
  · rw [symPairL1_comm 1 2 u v, symPairL1_comm (n - 3) (n - 1) u v]
  · rw [symPairL1_comm 0 3 u v, symPairL1_comm 3 4 u v]
  · rw [symPairL1_comm 2 4 u v, symPairL1_comm 4 5 u v]
  · rw [symPairL1_comm (c - 3) (c - 2) u v, symPairL1_comm (c - 2) (c - 1) u v]

private def counterTL1 {n : ℕ} (c u v : Fin n) : Prop :=
  if flipPredL1 n c.val u.val v.val then u.val < v.val else v.val < u.val

private lemma counterTL1_isTournament {n : ℕ} (c : Fin n) :
    IsTournament (counterTL1 (n := n) c) := by
  refine ⟨fun v => by dsimp [counterTL1]; split_ifs <;> omega, ?_⟩
  intro u v huv
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  dsimp [counterTL1]
  rw [flipPredL1_comm n c.val v.val u.val]
  cases flipPredL1 n c.val u.val v.val <;> dsimp <;> omega

/-! ### Part 1: Strong Rainbow-Connectivity (`IsStronglyRainbowConnected`) via 4 Closed Formulas -/

private lemma arc_desc_c0 {n : ℕ} (hn : 7 ≤ n) {u v : Fin n} (h : v.val < u.val) :
    counterTL1 (n := n) ⟨0, by omega⟩ u v := by
  dsimp [counterTL1, flipPredL1]
  exact h

private lemma arc_step_0_1 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  dsimp [counterTL1, flipPredL1, symPairL1]
  omega

private lemma arc_step_1_2 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨4, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  dsimp [counterTL1, flipPredL1, symPairL1]
  omega

private lemma arc_step_2_3 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  dsimp [counterTL1, flipPredL1, symPairL1]
  omega

private lemma arc_step_nm2_nm1 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨2, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hcond : symPairL1 (n - 2) (n - 1) (n - 2) (n - 1) = true := by
    rw [symPairL1_eq_true_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have hflip : flipPredL1 n 2 (n - 2) (n - 1) = true := by
    dsimp [flipPredL1]
    rw [hcond, Bool.or_true]
  dsimp [counterTL1]
  rw [hflip]
  dsimp
  omega

private lemma arc_step_mid {n : ℕ} (hn : 7 ≤ n) (u : ℕ) (hu3 : 3 ≤ u) (hu_top : u ≤ n - 3) :
    counterTL1 (n := n) ⟨u + 2, by omega⟩ ⟨u, by omega⟩ ⟨u + 1, by omega⟩ := by
  rcases (show u = 3 ∨ u = 4 ∨ 5 ≤ u by omega) with rfl | rfl | hu5
  · dsimp [counterTL1, flipPredL1, symPairL1]; omega
  · dsimp [counterTL1, flipPredL1, symPairL1]; omega
  · have hpair : symPairL1 (u + 2 - 2) (u + 1) u (u + 1) = true := by
      rw [symPairL1_eq_true_iff]
      exact Or.inl ⟨by omega, rfl⟩
    have hflip : flipPredL1 n (u + 2) u (u + 1) = true := by
      dsimp [flipPredL1]
      split_ifs
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [hpair, Bool.or_true]
    dsimp [counterTL1]
    rw [hflip]
    dsimp
    omega

private lemma arc_0_3 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨5, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ := by
  dsimp [counterTL1, flipPredL1, symPairL1]; omega

private lemma arc_3_2 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ := by
  dsimp [counterTL1, flipPredL1]; omega

private lemma arc_2_4 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ := by
  dsimp [counterTL1, flipPredL1, symPairL1]; omega

private lemma arc_nm3_nm1 {n : ℕ} (hn : 7 ≤ n) :
    counterTL1 (n := n) ⟨4, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hpair : symPairL1 (n - 3) (n - 1) (n - 3) (n - 1) = true := by
    rw [symPairL1_eq_true_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have hflip : flipPredL1 n 4 (n - 3) (n - 1) = true := by
    dsimp [flipPredL1]
    rw [hpair, Bool.or_true]
  dsimp [counterTL1]
  rw [hflip]
  dsimp
  omega

private lemma arc_alt_mid {n : ℕ} (hn : 7 ≤ n) (j : ℕ) (hj3 : 3 ≤ j) (hj_top : j ≤ n - 5) :
    counterTL1 (n := n) ⟨j + 4, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩ := by
  have hpair : symPairL1 ((j + 4) - 3) ((j + 4) - 2) (j + 1) (j + 2) = true := by
    rw [symPairL1_eq_true_iff]
    exact Or.inl ⟨by omega, by omega⟩
  have hflip : flipPredL1 n (j + 4) (j + 1) (j + 2) = true := by
    dsimp [flipPredL1]
    split_ifs
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hpair, Bool.true_or]
  dsimp [counterTL1]
  rw [hflip]
  dsimp
  omega

private def c2ANat : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 3
  | m + 3 => m + 5

private lemma c2ANat_injective {u₁ u₂ : ℕ} (h : c2ANat u₁ = c2ANat u₂) : u₁ = u₂ := by
  rcases u₁ with _ | _ | _ | m₁ <;> rcases u₂ with _ | _ | _ | m₂ <;> dsimp [c2ANat] at h <;> omega

private def c2BNat (n u : ℕ) : ℕ :=
  if u = 1 then 4 else if u = 2 then 3 else if u = n - 2 then 2 else u + 2

private lemma c2BNat_1 (n : ℕ) : c2BNat n 1 = 4 := rfl
private lemma c2BNat_2 (n : ℕ) : c2BNat n 2 = 3 := rfl

private lemma c2BNat_nm2 {n : ℕ} (hn : 7 ≤ n) : c2BNat n (n - 2) = 2 := by
  unfold c2BNat
  split_ifs
  · omega
  · omega
  · rfl
  · omega

private lemma c2BNat_mid {n u : ℕ} (hu3 : 3 ≤ u) (hu_le : u ≤ n - 3) :
    c2BNat n u = u + 2 := by
  unfold c2BNat
  split_ifs
  · omega
  · omega
  · omega
  · rfl

private def v2CNat (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k = 1 then 3
  else if k = 2 then 2
  else if k ≤ n - 4 then k + 1
  else n - 1

private lemma v2CNat_0 (n : ℕ) : v2CNat n 0 = 0 := rfl
private lemma v2CNat_1 (n : ℕ) : v2CNat n 1 = 3 := rfl
private lemma v2CNat_2 (n : ℕ) : v2CNat n 2 = 2 := rfl

private lemma v2CNat_mid {n k : ℕ} (hk3 : 3 ≤ k) (hk_le : k ≤ n - 4) :
    v2CNat n k = k + 1 := by
  unfold v2CNat
  split_ifs
  · omega
  · omega
  · omega
  · rfl

private lemma v2CNat_top {n : ℕ} (hn : 7 ≤ n) : v2CNat n (n - 3) = n - 1 := by
  unfold v2CNat
  split_ifs
  · omega
  · omega
  · omega
  · omega
  · rfl

private def c2CNat (n j : ℕ) : ℕ :=
  if j = 0 then 5
  else if j = 1 then 0
  else if j = 2 then 6
  else if j = n - 4 then 4
  else j + 4

private lemma c2CNat_0 (n : ℕ) : c2CNat n 0 = 5 := rfl
private lemma c2CNat_1 (n : ℕ) : c2CNat n 1 = 0 := rfl
private lemma c2CNat_2 (n : ℕ) : c2CNat n 2 = 6 := rfl

private lemma c2CNat_top {n : ℕ} (hn : 7 ≤ n) : c2CNat n (n - 4) = 4 := by
  unfold c2CNat
  split_ifs
  · omega
  · omega
  · omega
  · rfl
  · omega

private lemma c2CNat_mid {n j : ℕ} (hj3 : 3 ≤ j) (hj_le : j ≤ n - 5) :
    c2CNat n j = j + 4 := by
  unfold c2CNat
  split_ifs
  · omega
  · omega
  · omega
  · omega
  · rfl

private lemma counterTL1_src {n : ℕ} (hn : 7 ≤ n) :
    IsStronglyRainbowConnected (counterTL1 (n := n)) := by
  intro x y hxy
  have hne_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx_lt : x.val < n := x.isLt
  have hy_lt : y.val < n := y.isLt
  rcases Nat.lt_or_gt_of_ne hne_val with hxy_lt | hyx_lt
  · -- Case `x.val < y.val`: split into `y.val ≤ n - 2`, `(1 ≤ x.val ∧ y.val = n - 1)`, `(0, n - 1)`
    by_cases hy_le : y.val ≤ n - 2
    · -- Subcase 2A: `0 ≤ x.val < y.val ≤ n - 2`
      let l : ℕ := y.val - x.val
      let v : Fin (l + 1) → Fin n := fun k => ⟨x.val + k.val, by have := k.isLt; dsimp [l] at *; omega⟩
      have hcNat_lt : ∀ j : ℕ, j < l → c2ANat (x.val + j) < n := by
        intro j hj
        dsimp [l] at hj
        rcases h : x.val + j with _ | _ | _ | m <;> dsimp [c2ANat] <;> omega
      let c : Fin l → Fin n := fun j => ⟨c2ANat (x.val + j.val), hcNat_lt j.val j.isLt⟩
      refine ⟨l, v, c, ?_, ?_, ?_, ?_, ?_⟩
      · intro k₁ k₂ heq
        have hval := congrArg Fin.val heq
        dsimp [v] at hval
        exact Fin.ext (by omega)
      · intro j₁ j₂ heq
        have hval : c2ANat (x.val + j₁.val) = c2ANat (x.val + j₂.val) := congrArg Fin.val heq
        have hu := c2ANat_injective hval
        exact Fin.ext (by omega)
      · apply Fin.ext; dsimp [v]
      · apply Fin.ext; dsimp [v, l]; omega
      · intro j
        have hj := j.isLt
        dsimp [l] at hj
        rcases h : x.val + j.val with _ | _ | _ | m
        · have hc_eq : c j = ⟨2, by omega⟩ := Fin.ext (by dsimp [c]; rw [h]; rfl)
          have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          rw [hc_eq, hv1, hv2]; exact arc_step_0_1 hn
        · have hc_eq : c j = ⟨4, by omega⟩ := Fin.ext (by dsimp [c]; rw [h]; rfl)
          have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨2, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          rw [hc_eq, hv1, hv2]; exact arc_step_1_2 hn
        · have hc_eq : c j = ⟨3, by omega⟩ := Fin.ext (by dsimp [c]; rw [h]; rfl)
          have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨2, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨3, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          rw [hc_eq, hv1, hv2]; exact arc_step_2_3 hn
        · have hc_eq : c j = ⟨(m + 3) + 2, by omega⟩ := Fin.ext (by dsimp [c]; rw [h]; rfl)
          have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨m + 3, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨(m + 3) + 1, by omega⟩ :=
            Fin.ext (by dsimp [v]; omega)
          rw [hc_eq, hv1, hv2]
          exact arc_step_mid hn (m + 3) (by omega) (by omega)
    · have hy_eq : y.val = n - 1 := by omega
      by_cases hx_pos : 1 ≤ x.val
      · -- Subcase 2B: `1 ≤ x.val < y.val = n - 1`
        let l : ℕ := (n - 1) - x.val
        let v : Fin (l + 1) → Fin n := fun k => ⟨x.val + k.val, by have := k.isLt; dsimp [l] at *; omega⟩
        have hcNat_lt : ∀ j : ℕ, j < l → c2BNat n (x.val + j) < n := by
          intro j hj; dsimp [c2BNat, l] at *; split_ifs <;> omega
        let c : Fin l → Fin n := fun j => ⟨c2BNat n (x.val + j.val), hcNat_lt j.val j.isLt⟩
        refine ⟨l, v, c, ?_, ?_, ?_, ?_, ?_⟩
        · intro k₁ k₂ heq
          have hval := congrArg Fin.val heq
          dsimp [v] at hval
          exact Fin.ext (by omega)
        · intro j₁ j₂ heq
          have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
          have hval : c2BNat n (x.val + j₁.val) = c2BNat n (x.val + j₂.val) := congrArg Fin.val heq
          dsimp [c2BNat, l] at hj₁ hj₂ hval
          split_ifs at hval <;> exact Fin.ext (by omega)
        · apply Fin.ext; dsimp [v]
        · apply Fin.ext; dsimp [v, l]; omega
        · intro j
          have hj := j.isLt
          rcases (show x.val + j.val = 1 ∨ x.val + j.val = 2 ∨ x.val + j.val = n - 2 ∨
              (3 ≤ x.val + j.val ∧ x.val + j.val ≤ n - 3) by dsimp [l] at hj; omega) with
            h1 | h2 | hnm2 | ⟨h3, hle_nm3⟩
          · have hc_eq : c j = ⟨4, by omega⟩ := Fin.ext (by dsimp [c]; rw [h1]; exact c2BNat_1 n)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨2, by omega⟩ :=
              Fin.ext (by dsimp [v]; omega)
            rw [hc_eq, hv1, hv2]; exact arc_step_1_2 hn
          · have hc_eq : c j = ⟨3, by omega⟩ := Fin.ext (by dsimp [c]; rw [h2]; exact c2BNat_2 n)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨2, by omega⟩ := Fin.ext (by dsimp [v]; omega)
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨3, by omega⟩ :=
              Fin.ext (by dsimp [v]; omega)
            rw [hc_eq, hv1, hv2]; exact arc_step_2_3 hn
          · have hc_eq : c j = ⟨2, by omega⟩ := Fin.ext (by dsimp [c]; rw [hnm2]; exact c2BNat_nm2 hn)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨n - 2, by omega⟩ :=
              Fin.ext (by dsimp [v]; omega)
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp [v]; omega)
            rw [hc_eq, hv1, hv2]; exact arc_step_nm2_nm1 hn
          · have hc_eq : c j = ⟨(x.val + j.val) + 2, by omega⟩ :=
              Fin.ext (by dsimp [c]; exact c2BNat_mid h3 hle_nm3)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨x.val + j.val, by omega⟩ := rfl
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨(x.val + j.val) + 1, by omega⟩ :=
              Fin.ext (by dsimp [v]; omega)
            rw [hc_eq, hv1, hv2]
            exact arc_step_mid hn (x.val + j.val) h3 hle_nm3
      · -- Subcase 2C: `x.val = 0` and `y.val = n - 1`
        have hx_eq : x.val = 0 := by omega
        let l : ℕ := n - 3
        have hvNat_lt : ∀ k : ℕ, k < l + 1 → v2CNat n k < n := by
          intro k hk; dsimp [v2CNat, l] at *; split_ifs <;> omega
        let v : Fin (l + 1) → Fin n := fun k => ⟨v2CNat n k.val, hvNat_lt k.val k.isLt⟩
        have hcNat_lt : ∀ j : ℕ, j < l → c2CNat n j < n := by
          intro j hj; dsimp [c2CNat, l] at *; split_ifs <;> omega
        let c : Fin l → Fin n := fun j => ⟨c2CNat n j.val, hcNat_lt j.val j.isLt⟩
        refine ⟨l, v, c, ?_, ?_, ?_, ?_, ?_⟩
        · intro k₁ k₂ heq
          have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
          have hval : v2CNat n k₁.val = v2CNat n k₂.val := congrArg Fin.val heq
          dsimp [v2CNat, l] at hk₁ hk₂ hval
          split_ifs at hval <;> exact Fin.ext (by omega)
        · intro j₁ j₂ heq
          have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
          have hval : c2CNat n j₁.val = c2CNat n j₂.val := congrArg Fin.val heq
          dsimp [c2CNat, l] at hj₁ hj₂ hval
          split_ifs at hval <;> exact Fin.ext (by omega)
        · apply Fin.ext; dsimp [v, v2CNat]; omega
        · apply Fin.ext; dsimp [v, l]; rw [v2CNat_top hn, hy_eq]
        · intro j
          have hj := j.isLt
          rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = n - 4 ∨
              (3 ≤ j.val ∧ j.val ≤ n - 5) by dsimp [l] at hj; omega) with
            hj0 | hj1 | hj2 | hjtop | ⟨hj3, hj_le⟩
          · have hc_eq : c j = ⟨5, by omega⟩ := Fin.ext (by dsimp [c]; rw [hj0]; exact c2CNat_0 n)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp [v]; rw [hj0]; exact v2CNat_0 n)
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨3, by omega⟩ :=
              Fin.ext (by dsimp [v]; rw [hj0]; exact v2CNat_1 n)
            rw [hc_eq, hv1, hv2]; exact arc_0_3 hn
          · have hc_eq : c j = ⟨0, by omega⟩ := Fin.ext (by dsimp [c]; rw [hj1]; exact c2CNat_1 n)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨3, by omega⟩ :=
              Fin.ext (by dsimp [v]; rw [hj1]; exact v2CNat_1 n)
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨2, by omega⟩ :=
              Fin.ext (by dsimp [v]; rw [hj1]; exact v2CNat_2 n)
            rw [hc_eq, hv1, hv2]; exact arc_3_2 hn
          · have hc_eq : c j = ⟨6, by omega⟩ := Fin.ext (by dsimp [c]; rw [hj2]; exact c2CNat_2 n)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨2, by omega⟩ :=
              Fin.ext (by dsimp [v]; rw [hj2]; exact v2CNat_2 n)
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨4, by omega⟩ :=
              Fin.ext (by dsimp [v]; rw [hj2]; exact v2CNat_mid (by omega) (by omega))
            rw [hc_eq, hv1, hv2]; exact arc_2_4 hn
          · have hc_eq : c j = ⟨4, by omega⟩ := Fin.ext (by dsimp [c]; rw [hjtop]; exact c2CNat_top hn)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨n - 3, by omega⟩ := by
              apply Fin.ext; dsimp [v]; rw [hjtop, v2CNat_mid (by omega) (by omega)]; omega
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨n - 1, by omega⟩ := by
              have hstep : j.val + 1 = n - 3 := by omega
              apply Fin.ext; dsimp [v]; rw [hstep]; exact v2CNat_top hn
            rw [hc_eq, hv1, hv2]; exact arc_nm3_nm1 hn
          · have hc_eq : c j = ⟨j.val + 4, by omega⟩ :=
              Fin.ext (by dsimp [c]; exact c2CNat_mid hj3 hj_le)
            have hv1 : v ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨j.val + 1, by omega⟩ :=
              Fin.ext (by dsimp [v]; exact v2CNat_mid hj3 (by omega))
            have hv2 : v ⟨j.val + 1, Nat.succ_lt_succ hj⟩ = ⟨j.val + 2, by omega⟩ :=
              Fin.ext (by dsimp [v]; exact v2CNat_mid (by omega) (by omega))
            rw [hc_eq, hv1, hv2]; exact arc_alt_mid hn j.val hj3 hj_le
  · -- Case `y.val < x.val`: 1-step path via color `0`
    refine ⟨1, fun k => if k.val = 0 then x else y, fun _ => ⟨0, by omega⟩, ?_, ?_, rfl, rfl, ?_⟩
    · intro k₁ k₂ heq
      have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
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
      have hv0 : (if j.val = 0 then x else y) = x := by rw [hj]; rfl
      dsimp
      rw [hv0]
      exact arc_desc_c0 hn hyx_lt

/-! ### Part 2: Height-Potential Impossibility of Rainbow Hamilton Cycles (`¬ HasRainbowHamiltonCycle`) -/

private def heightL1 (n x : ℕ) : ℕ :=
  if x ≤ 1 then 0
  else if x ≤ 3 then 1
  else if x ≤ n - 3 then x - 2
  else n - 4

private lemma heightL1_mono {n u v : ℕ} (hn : 7 ≤ n) (huv : u ≤ v) :
    heightL1 n u ≤ heightL1 n v := by
  dsimp [heightL1]; split_ifs <;> omega

private lemma heightL1_down {n : ℕ} (hn : 7 ≤ n) {c u v : Fin n}
    (hc : c.val < 4) (harc : counterTL1 c u v) :
    heightL1 n v.val ≤ heightL1 n u.val := by
  have hu := u.isLt; have hv := v.isLt
  unfold counterTL1 flipPredL1 at harc
  rcases (show c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 by omega) with hc0 | hc1 | hc2 | hc3
  · rw [hc0] at harc; dsimp at harc
    exact heightL1_mono hn (Nat.le_of_lt harc)
  · rw [hc1] at harc; dsimp at harc
    exact heightL1_mono hn (Nat.le_of_lt harc)
  · rw [hc2] at harc; dsimp at harc
    by_cases hf : (symPairL1 0 1 u.val v.val || symPairL1 2 3 u.val v.val ||
        symPairL1 (n - 2) (n - 1) u.val v.val) = true
    · simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
      dsimp [heightL1]
      rcases hf with (h01 | h23) | htop <;> split_ifs <;> omega
    · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
      exact heightL1_mono hn (Nat.le_of_lt harc)
  · rw [hc3] at harc; dsimp at harc
    by_cases hf : (symPairL1 0 1 u.val v.val || symPairL1 2 3 u.val v.val ||
        symPairL1 (n - 2) (n - 1) u.val v.val) = true
    · simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
      dsimp [heightL1]
      rcases hf with (h01 | h23) | htop <;> split_ifs <;> omega
    · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
      exact heightL1_mono hn (Nat.le_of_lt harc)

private lemma heightL1_step_le {n : ℕ} (hn : 7 ≤ n) {c u v : Fin n}
    (harc : counterTL1 c u v) :
    heightL1 n v.val ≤ heightL1 n u.val + 1 := by
  by_cases hc4 : c.val < 4
  · have := heightL1_down hn hc4 harc; omega
  · have hc_lt := c.isLt; have hu := u.isLt; have hv := v.isLt
    have hc2 : ¬ c.val < 2 := by omega
    unfold counterTL1 flipPredL1 at harc
    rcases (show c.val = 4 ∨ c.val = 5 ∨ c.val = 6 ∨ (c.val ≠ 4 ∧ c.val ≠ 5 ∧ c.val ≠ 6) by omega)
      with h4 | h5 | h6 | ⟨hn4, hn5, hn6⟩
    · rw [h4] at harc; dsimp at harc
      by_cases hf : (symPairL1 1 2 u.val v.val || symPairL1 (n - 3) (n - 1) u.val v.val) = true
      · simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
        dsimp [heightL1]; rcases hf with h1 | h2 <;> split_ifs <;> omega
      · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
        have := heightL1_mono hn (Nat.le_of_lt harc); omega
    · rw [h5] at harc; dsimp at harc
      by_cases hf : (symPairL1 0 3 u.val v.val || symPairL1 3 4 u.val v.val) = true
      · simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
        dsimp [heightL1]; rcases hf with h1 | h2 <;> split_ifs <;> omega
      · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
        have := heightL1_mono hn (Nat.le_of_lt harc); omega
    · rw [h6] at harc; dsimp at harc
      by_cases hf : (symPairL1 2 4 u.val v.val || symPairL1 4 5 u.val v.val) = true
      · simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
        dsimp [heightL1]; rcases hf with h1 | h2 <;> split_ifs <;> omega
      · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
        have := heightL1_mono hn (Nat.le_of_lt harc); omega
    · simp only [hc2, hc4, hn4, hn5, hn6, ite_false] at harc
      by_cases hf : (symPairL1 (c.val - 3) (c.val - 2) u.val v.val ||
          symPairL1 (c.val - 2) (c.val - 1) u.val v.val) = true
      · simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
        dsimp [heightL1]; rcases hf with h1 | h2 <;> split_ifs <;> omega
      · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
        have := heightL1_mono hn (Nat.le_of_lt harc); omega

private lemma up_arc_classify {n : ℕ} (hn : 7 ≤ n) {c u v : Fin n} {r : ℕ}
    (hr : r < n - 4) (harc : counterTL1 c u v)
    (hu_h : heightL1 n u.val = r) (hv_h : heightL1 n v.val = r + 1) :
    4 ≤ c.val ∧
    ((r + 1 < n - 4 → (c.val - 4 = r ∨ c.val - 4 = r + 1)) ∧
     (r = n - 5 → (c.val - 4 = n - 5 ∨ c.val - 4 = 0)) ∧
     (r = 0 → ((c.val - 4 = 0 ∧ u.val = 1 ∧ v.val = 2) ∨
               (c.val - 4 = 1 ∧ u.val = 0 ∧ v.val = 3))) ∧
     (r = 1 → ((c.val - 4 = 1 ∧ u.val = 3) ∨ (c.val - 4 = 2 ∧ u.val = 2))) ∧
     (r = n - 5 → ((c.val - 4 = n - 5 ∧ v.val = n - 2) ∨
                   (c.val - 4 = 0 ∧ v.val = n - 1)))) := by
  have hc4 : 4 ≤ c.val := by
    by_contra hlt
    have := heightL1_down hn (by omega) harc
    omega
  refine ⟨hc4, ?_⟩
  have hc_lt := c.isLt; have hu := u.isLt; have hv := v.isLt
  have hc2 : ¬ c.val < 2 := by omega
  have hc4' : ¬ c.val < 4 := by omega
  unfold counterTL1 flipPredL1 at harc
  rcases (show c.val = 4 ∨ c.val = 5 ∨ c.val = 6 ∨ (c.val ≠ 4 ∧ c.val ≠ 5 ∧ c.val ≠ 6) by omega)
    with h4 | h5 | h6 | ⟨hn4, hn5, hn6⟩
  · rw [h4] at harc; dsimp at harc
    by_cases hf : (symPairL1 1 2 u.val v.val || symPairL1 (n - 3) (n - 1) u.val v.val) = true
    · rw [hf] at harc; dsimp at harc
      simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
      dsimp [heightL1] at hu_h hv_h
      rcases hf with (⟨hu', hv'⟩ | ⟨hu', hv'⟩) | (⟨hu', hv'⟩ | ⟨hu', hv'⟩) <;>
        split_ifs at hu_h hv_h <;> omega
    · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
      have := heightL1_mono hn (Nat.le_of_lt harc); omega
  · rw [h5] at harc; dsimp at harc
    by_cases hf : (symPairL1 0 3 u.val v.val || symPairL1 3 4 u.val v.val) = true
    · rw [hf] at harc; dsimp at harc
      simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
      dsimp [heightL1] at hu_h hv_h
      rcases hf with (⟨hu', hv'⟩ | ⟨hu', hv'⟩) | (⟨hu', hv'⟩ | ⟨hu', hv'⟩) <;>
        split_ifs at hu_h hv_h <;> omega
    · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
      have := heightL1_mono hn (Nat.le_of_lt harc); omega
  · rw [h6] at harc; dsimp at harc
    by_cases hf : (symPairL1 2 4 u.val v.val || symPairL1 4 5 u.val v.val) = true
    · rw [hf] at harc; dsimp at harc
      simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
      dsimp [heightL1] at hu_h hv_h
      rcases hf with (⟨hu', hv'⟩ | ⟨hu', hv'⟩) | (⟨hu', hv'⟩ | ⟨hu', hv'⟩) <;>
        split_ifs at hu_h hv_h <;> omega
    · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
      have := heightL1_mono hn (Nat.le_of_lt harc); omega
  · simp only [hc2, hc4', hn4, hn5, hn6, ite_false] at harc
    by_cases hf : (symPairL1 (c.val - 3) (c.val - 2) u.val v.val ||
        symPairL1 (c.val - 2) (c.val - 1) u.val v.val) = true
    · rw [hf] at harc; dsimp at harc
      simp only [Bool.or_eq_true, symPairL1_eq_true_iff] at hf
      dsimp [heightL1] at hu_h hv_h
      rcases hf with (⟨hu', hv'⟩ | ⟨hu', hv'⟩) | (⟨hu', hv'⟩ | ⟨hu', hv'⟩) <;>
        split_ifs at hu_h hv_h <;> omega
    · rw [Bool.eq_false_iff.mpr hf] at harc; dsimp at harc
      have := heightL1_mono hn (Nat.le_of_lt harc); omega

private def cycShiftL1 {n : ℕ} (hn : 0 < n) (a : Fin n) (t : ℕ) : Fin n :=
  ⟨(a.val + t) % n, Nat.mod_lt _ hn⟩

private lemma cyclicNext_cycShiftL1 {n : ℕ} (hn : 0 < n) (a : Fin n) (t : ℕ) :
    cyclicNext (cycShiftL1 hn a t) = cycShiftL1 hn a (t + 1) := by
  let m : Fin n := cycShiftL1 hn a t
  have hm : m.val = (a.val + t) % n := rfl
  have hmod : m.val < n := m.isLt
  change cyclicNext m = cycShiftL1 hn a (t + 1)
  apply Fin.ext
  dsimp [cyclicNext]
  have hstep_mod : (a.val + (t + 1)) % n = ((a.val + t) % n + 1) % n := by
    have heq : a.val + (t + 1) = (a.val + t) + 1 := by omega
    rw [heq, ← Nat.mod_add_mod (a.val + t) n 1]
  split_ifs with hlt
  · dsimp [cycShiftL1]
    rw [hm] at hlt ⊢
    rw [hstep_mod, Nat.mod_eq_of_lt hlt]
  · dsimp [cycShiftL1]
    rw [hm] at hlt
    have h_eq_n : (a.val + t) % n + 1 = n := by omega
    rw [hstep_mod, h_eq_n, Nat.mod_self]

private lemma cycShiftL1_surj {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    ∃ t : ℕ, cycShiftL1 hn a t = b := by
  let t : ℕ := if a.val ≤ b.val then b.val - a.val else b.val + n - a.val
  refine ⟨t, ?_⟩
  apply Fin.ext
  dsimp [cycShiftL1, t]
  split_ifs with hle
  · have hs : a.val + (b.val - a.val) = b.val := by omega
    rw [hs, Nat.mod_eq_of_lt b.isLt]
  · have hs : a.val + (b.val + n - a.val) = b.val + 1 * n := by omega
    rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

private lemma cut_exit_existsL1 {n : ℕ} (hn : 0 < n) {v : Fin n → Fin n}
    (hv : Function.Bijective v) (r : ℕ)
    {x y : Fin n} (hx : heightL1 n x.val ≤ r) (hy : r < heightL1 n y.val) :
    ∃ i : Fin n, heightL1 n (v i).val ≤ r ∧ r < heightL1 n (v (cyclicNext i)).val := by
  rcases hv.surjective x with ⟨a, rfl⟩
  rcases hv.surjective y with ⟨b, rfl⟩
  by_contra hno
  push Not at hno
  have hall : ∀ t : ℕ, heightL1 n (v (cycShiftL1 hn a t)).val ≤ r := by
    intro t
    induction t with
    | zero =>
      have hz : cycShiftL1 hn a 0 = a := by
        apply Fin.ext; dsimp [cycShiftL1]; exact Nat.mod_eq_of_lt a.isLt
      rw [hz]; exact hx
    | succ t ih =>
      rw [← cyclicNext_cycShiftL1 hn a t]
      have := hno (cycShiftL1 hn a t) ih
      omega
  rcases cycShiftL1_surj hn a b with ⟨t, ht⟩
  have hb := hall t
  rw [ht] at hb
  omega

private def cyclicPrevL1 {n : ℕ} (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨n - 1, by have := i.isLt; omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma cyclicNext_prevL1 {n : ℕ} (i : Fin n) : cyclicNext (cyclicPrevL1 i) = i := by
  have hi := i.isLt
  let p : Fin n := cyclicPrevL1 i
  have hp : p.val = if i.val = 0 then n - 1 else i.val - 1 := by
    dsimp [p, cyclicPrevL1]; split_ifs <;> rfl
  change cyclicNext p = i
  apply Fin.ext
  dsimp [cyclicNext]
  split_ifs with hlt <;> dsimp at * <;> split_ifs at hp <;> omega

private lemma cyclicPrev_nextL1 {n : ℕ} (i : Fin n) : cyclicPrevL1 (cyclicNext i) = i := by
  have hi := i.isLt
  let q : Fin n := cyclicNext i
  have hq : q.val = if i.val + 1 < n then i.val + 1 else 0 := by
    dsimp [q, cyclicNext]; split_ifs <;> rfl
  change cyclicPrevL1 q = i
  apply Fin.ext
  dsimp [cyclicPrevL1]
  split_ifs with h0 <;> dsimp at * <;> split_ifs at hq <;> omega

private lemma cyclicNext_bijectiveL1 {n : ℕ} : Function.Bijective (cyclicNext (n := n)) :=
  ⟨Function.LeftInverse.injective cyclicPrev_nextL1,
   Function.RightInverse.surjective cyclicNext_prevL1⟩

private lemma cyclicNext_no_3cycleL1 {n : ℕ} (hn : 7 ≤ n) (j : Fin n) :
    cyclicNext (cyclicNext (cyclicNext j)) ≠ j := by
  have hn_pos : 0 < n := by omega
  have hj0 : cycShiftL1 hn_pos j 0 = j := by
    apply Fin.ext; dsimp [cycShiftL1]; exact Nat.mod_eq_of_lt j.isLt
  have h3 : cyclicNext (cyclicNext (cyclicNext j)) = cycShiftL1 hn_pos j 3 := by
    calc cyclicNext (cyclicNext (cyclicNext j))
      _ = cyclicNext (cyclicNext (cyclicNext (cycShiftL1 hn_pos j 0))) := by rw [hj0]
      _ = cyclicNext (cyclicNext (cycShiftL1 hn_pos j 1)) := by rw [cyclicNext_cycShiftL1]
      _ = cyclicNext (cycShiftL1 hn_pos j 2) := by rw [cyclicNext_cycShiftL1]
      _ = cycShiftL1 hn_pos j 3 := by rw [cyclicNext_cycShiftL1]
  intro heq
  rw [h3] at heq
  have hval := congrArg Fin.val heq
  dsimp [cycShiftL1] at hval
  have hj_lt := j.isLt
  by_cases hlt : j.val + 3 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hge : n ≤ j.val + 3 := by omega
    have hlt2 : j.val + 3 - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hval
    omega

private lemma fin_surjective_of_injectiveL1 :
    ∀ (k : ℕ) (f : Fin k → Fin k), Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | k + 1, f, hf => by
    let top : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let a : Fin (k + 1) := f top
    let swapTop : Fin (k + 1) → Fin (k + 1) := fun z =>
      if z = a then top else if z = top then a else z
    have hswap_inv : ∀ z : Fin (k + 1), swapTop (swapTop z) = z := by
      intro z
      dsimp [swapTop]
      split_ifs <;> simp_all
    have hswap_inj : Function.Injective swapTop :=
      Function.LeftInverse.injective hswap_inv
    let g : Fin (k + 1) → Fin (k + 1) := fun x => swapTop (f x)
    have hg_inj : Function.Injective g := hswap_inj.comp hf
    have hg_top : g top = top := by dsimp [g, swapTop, a]; split_ifs <;> simp_all
    have hg_lt : ∀ i : Fin k, (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < k := by
      intro i
      have hne_in : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ top := by
        intro h; have := congrArg Fin.val h; dsimp [top] at this; have := i.isLt; omega
      have hne_out : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ top :=
        fun h => hne_in (hg_inj (h.trans hg_top.symm))
      have hne_val : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ k :=
        fun h => hne_out (Fin.ext h)
      have hlt_succ := (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      omega
    let g' : Fin k → Fin k := fun i => ⟨(g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hg_lt i⟩
    have hg'_inj : Function.Injective g' := by
      intro i₁ i₂ heq
      have hval := congrArg Fin.val heq
      dsimp [g'] at hval
      have hg_eq : g ⟨i₁.val, Nat.lt_succ_of_lt i₁.isLt⟩ =
          g ⟨i₂.val, Nat.lt_succ_of_lt i₂.isLt⟩ := Fin.ext hval
      have hin := hg_inj hg_eq
      have hin_val : i₁.val = i₂.val := congrArg (Fin.val (n := k + 1)) hin
      exact Fin.ext hin_val
    have hg'_surj := fin_surjective_of_injectiveL1 k g' hg'_inj
    intro y
    let z : Fin (k + 1) := swapTop y
    by_cases hzt : z = top
    · refine ⟨top, ?_⟩
      have h1 : swapTop (f top) = z := hg_top.trans hzt.symm
      have h2 := congrArg swapTop h1
      rw [hswap_inv, hswap_inv] at h2
      exact h2
    · have hz_lt : z.val < k := by
        have hne : z.val ≠ k := fun h => hzt (Fin.ext h)
        have := z.isLt; omega
      rcases hg'_surj ⟨z.val, hz_lt⟩ with ⟨i, hi⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
      have hval := congrArg Fin.val hi
      dsimp [g'] at hval
      have hg_eq : swapTop (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = z := Fin.ext hval
      have h2 := congrArg swapTop hg_eq
      rw [hswap_inv, hswap_inv] at h2
      exact h2

private lemma counterTL1_not_rhc {n : ℕ} (hn : 7 ≤ n) :
    ¬ HasRainbowHamiltonCycle (counterTL1 (n := n)) := by
  rintro ⟨_, v, c, hv, hc, hcyc⟩
  have hn_pos : 0 < n := by omega
  let k : ℕ := n - 4
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  -- Every height cut `r : Fin k` has an upward step `idx r`
  have hex_cut : ∀ r : Fin k,
      ∃ i : Fin n, heightL1 n (v i).val = r.val ∧ heightL1 n (v (cyclicNext i)).val = r.val + 1 := by
    intro r
    have h0 : heightL1 n (⟨0, hn_pos⟩ : Fin n).val ≤ r.val := by dsimp [heightL1]; omega
    have htop : r.val < heightL1 n (⟨n - 1, by omega⟩ : Fin n).val := by
      have := r.isLt; dsimp [heightL1, k] at *; split_ifs <;> omega
    rcases cut_exit_existsL1 hn_pos hv r.val h0 htop with ⟨i, hi_le, hi_gt⟩
    have hstep := heightL1_step_le hn (hcyc i)
    exact ⟨i, by omega, by omega⟩
  let idx : Fin k → Fin n := fun r => Classical.choose (hex_cut r)
  have hidx_u : ∀ r : Fin k, heightL1 n (v (idx r)).val = r.val :=
    fun r => (Classical.choose_spec (hex_cut r)).1
  have hidx_v : ∀ r : Fin k, heightL1 n (v (cyclicNext (idx r))).val = r.val + 1 :=
    fun r => (Classical.choose_spec (hex_cut r)).2
  have hidx_c4 : ∀ r : Fin k, 4 ≤ (c (idx r)).val := by
    intro r
    exact (up_arc_classify hn r.isLt (hcyc (idx r)) (hidx_u r) (hidx_v r)).1
  let b : Fin k → Fin k := fun r =>
    ⟨(c (idx r)).val - 4, by have := (c (idx r)).isLt; have := hidx_c4 r; dsimp [k]; omega⟩
  have hb_inj : Function.Injective b := by
    intro r₁ r₂ hbeq
    have hval := congrArg Fin.val hbeq
    dsimp [b] at hval
    have hc1 := hidx_c4 r₁; have hc2 := hidx_c4 r₂
    have hceq : c (idx r₁) = c (idx r₂) := Fin.ext (by omega)
    have hi_eq : idx r₁ = idx r₂ := hc.injective hceq
    have hr_eq : r₁.val = r₂.val := by rw [← hidx_u r₁, hi_eq, hidx_u r₂]
    exact Fin.ext hr_eq
  have hb_surj : Function.Surjective b := fin_surjective_of_injectiveL1 k b hb_inj
  -- Any cycle index `j` outside `{idx r}` must use a downward color `(c j).val < 4`
  have hnon_idx_lt4 : ∀ j : Fin n, (∀ r : Fin k, j ≠ idx r) → (c j).val < 4 := by
    intro j hj_ne
    by_contra hc_ge4
    have hlt_k : (c j).val - 4 < k := by have := (c j).isLt; dsimp [k]; omega
    rcases hb_surj ⟨(c j).val - 4, hlt_k⟩ with ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    dsimp [b] at hval
    have hc_idx := hidx_c4 r
    have hceq : c (idx r) = c j := Fin.ext (by omega)
    exact hj_ne r (hc.injective hceq).symm
  -- Classify `b ⟨0, _⟩` (`= 0` or `= 1`)
  have hr0_lt : 0 < k := by omega
  have hr1_lt : 1 < k := by omega
  have hrtop_lt : n - 5 < k := by dsimp [k]; omega
  have hclass0 := (up_arc_classify hn hr0_lt (hcyc (idx ⟨0, hr0_lt⟩))
    (hidx_u ⟨0, hr0_lt⟩) (hidx_v ⟨0, hr0_lt⟩)).2
  rcases hclass0.2.2.1 rfl with ⟨hb0_0, hv0_u, hv0_v⟩ | ⟨hb0_1, hv0_u, hv0_v⟩
  · -- Matching I (`b 0 = 0`): forces `b (n - 5) = n - 5` and `b 1 = 1`
    have hb_top : (b ⟨n - 5, hrtop_lt⟩).val = n - 5 := by
      have hctop := (up_arc_classify hn hrtop_lt (hcyc (idx ⟨n - 5, hrtop_lt⟩))
        (hidx_u ⟨n - 5, hrtop_lt⟩) (hidx_v ⟨n - 5, hrtop_lt⟩)).2
      rcases hctop.2.1 rfl with h1 | h0
      · exact h1
      · exfalso
        have hbeq : b ⟨n - 5, hrtop_lt⟩ = b ⟨0, hr0_lt⟩ := Fin.ext (by dsimp [b]; omega)
        have := congrArg Fin.val (hb_inj hbeq)
        dsimp at this; omega
    have hb_back : ∀ m : ℕ, (hm : m < k) →
        (b ⟨k - 1 - m, by omega⟩).val = k - 1 - m := by
      intro m
      induction m with
      | zero =>
        intro _
        have heq : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨n - 5, hrtop_lt⟩ :=
          Fin.ext (by dsimp [k]; omega)
        rw [heq]; dsimp [k]; omega
      | succ m ih =>
        intro hm
        let r_m : ℕ := k - 1 - (m + 1)
        have hrm_lt : r_m < k := by dsimp [r_m]; omega
        have hrm1 : r_m + 1 < n - 4 := by dsimp [r_m, k] at *; omega
        have hcm := (up_arc_classify hn hrm_lt (hcyc (idx ⟨r_m, hrm_lt⟩))
          (hidx_u ⟨r_m, hrm_lt⟩) (hidx_v ⟨r_m, hrm_lt⟩)).2
        rcases hcm.1 hrm1 with h_same | h_next
        · exact h_same
        · exfalso
          have hprev := ih (by omega)
          have hbeq : b ⟨r_m, hrm_lt⟩ = ⟨k - 1 - m, by omega⟩ := by
            apply Fin.ext; dsimp [b]; omega
          have hbeq2 : b ⟨k - 1 - m, by omega⟩ = ⟨k - 1 - m, by omega⟩ := Fin.ext hprev
          have := congrArg Fin.val (hb_inj (hbeq.trans hbeq2.symm))
          dsimp [r_m] at this; omega
    have hb1_1 : (c (idx ⟨1, hr1_lt⟩)).val - 4 = 1 := by
      have h := hb_back (k - 2) (by omega)
      have hfin : (⟨k - 1 - (k - 2), by omega⟩ : Fin k) = ⟨1, hr1_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at h
      dsimp [b] at h; omega
    have hv1_u : (v (idx ⟨1, hr1_lt⟩)).val = 3 := by
      have hc1 := (up_arc_classify hn hr1_lt (hcyc (idx ⟨1, hr1_lt⟩))
        (hidx_u ⟨1, hr1_lt⟩) (hidx_v ⟨1, hr1_lt⟩)).2
      rcases hc1.2.2.2.1 rfl with ⟨_, hu3⟩ | ⟨hb2, _⟩
      · exact hu3
      · omega
    have hvtop_v : (v (cyclicNext (idx ⟨n - 5, hrtop_lt⟩))).val = n - 2 := by
      have hctop := (up_arc_classify hn hrtop_lt (hcyc (idx ⟨n - 5, hrtop_lt⟩))
        (hidx_u ⟨n - 5, hrtop_lt⟩) (hidx_v ⟨n - 5, hrtop_lt⟩)).2
      rcases hctop.2.2.2.2 rfl with ⟨_, hv_nm2⟩ | ⟨hbz, _⟩
      · exact hv_nm2
      · dsimp [b] at hb_top; omega
    -- Extract the 3 Type-B edges (`0 -> 1`, `2 -> 3`, `(n-2) -> (n-1)`)
    rcases hv.surjective ⟨0, hn_pos⟩ with ⟨j₀, hj₀⟩
    have hj₀_non : ∀ r : Fin k, j₀ ≠ idx r := by
      intro r heq
      have hh : heightL1 n (v j₀).val = 0 := by rw [hj₀]; dsimp [heightL1]
      have hr0 : r.val = 0 := by rw [← hidx_u r, ← heq, hh]
      have hr_fin : r = ⟨0, hr0_lt⟩ := Fin.ext hr0
      rw [hr_fin] at heq
      have : (v j₀).val = 1 := by rw [heq, hv0_u]
      rw [hj₀] at this; dsimp at this; omega
    have hcj₀_lt4 : (c j₀).val < 4 := hnon_idx_lt4 j₀ hj₀_non
    have hj₀_next_h : heightL1 n (v (cyclicNext j₀)).val ≤ 0 := by
      have := heightL1_down hn hcj₀_lt4 (hcyc j₀)
      rw [hj₀] at this; dsimp [heightL1] at this; exact this
    have hvj₀_next : (v (cyclicNext j₀)).val = 1 := by
      have hne : v (cyclicNext j₀) ≠ v j₀ :=
        fun h => (counterTL1_isTournament (c j₀)).1 (v j₀) (by simpa [h] using hcyc j₀)
      have hne_val : (v (cyclicNext j₀)).val ≠ 0 := by
        intro h; apply hne; rw [hj₀]; exact Fin.ext h
      have hlt := (v (cyclicNext j₀)).isLt
      dsimp [heightL1] at hj₀_next_h; split_ifs at hj₀_next_h <;> omega
    have hcj₀_next_eq : cyclicNext j₀ = idx ⟨0, hr0_lt⟩ :=
      hv.injective (Fin.ext (by rw [hvj₀_next, hv0_u]))
    have hcj₀_23 : 2 ≤ (c j₀).val ∧ (c j₀).val ≤ 3 := by
      refine ⟨?_, by omega⟩
      by_contra hlt2
      have hlt2' : (c j₀).val < 2 := by omega
      have harc := hcyc j₀
      have hj₀_val : (v j₀).val = 0 := by rw [hj₀]
      unfold counterTL1 flipPredL1 at harc
      rw [hj₀_val, hvj₀_next] at harc
      simp only [hlt2', ite_true, Bool.false_eq_true, ite_false] at harc
      omega
    -- Second Type-B edge at `j₁ := cyclicNext (idx 0)` (`v j₁ = 2`)
    let j₁ : Fin n := cyclicNext (idx ⟨0, hr0_lt⟩)
    have hvj₁ : (v j₁).val = 2 := hv0_v
    have hj₁_non : ∀ r : Fin k, j₁ ≠ idx r := by
      intro r heq
      have hh : heightL1 n (v j₁).val = 1 := by rw [hvj₁]; dsimp [heightL1]
      have hr1 : r.val = 1 := by rw [← hidx_u r, ← heq, hh]
      have hr_fin : r = ⟨1, hr1_lt⟩ := Fin.ext hr1
      rw [hr_fin] at heq
      have : (v j₁).val = 3 := by rw [heq, hv1_u]
      omega
    have hcj₁_lt4 : (c j₁).val < 4 := hnon_idx_lt4 j₁ hj₁_non
    have hj₁_next_h : heightL1 n (v (cyclicNext j₁)).val ≤ 1 := by
      have := heightL1_down hn hcj₁_lt4 (hcyc j₁)
      rw [hvj₁] at this; dsimp [heightL1] at this; exact this
    have hvj₁_next : (v (cyclicNext j₁)).val = 3 := by
      have hlt := (v (cyclicNext j₁)).isLt
      have hle3 : (v (cyclicNext j₁)).val ≤ 3 := by
        dsimp [heightL1] at hj₁_next_h; split_ifs at hj₁_next_h <;> omega
      have hne2 : (v (cyclicNext j₁)).val ≠ 2 := by
        intro h2
        have heq : v (cyclicNext j₁) = v j₁ := Fin.ext (by rw [h2, hvj₁])
        exact (counterTL1_isTournament (c j₁)).1 (v j₁) (by simpa [heq] using hcyc j₁)
      have hne1 : (v (cyclicNext j₁)).val ≠ 1 := by
        intro h1
        have heq_v : v (cyclicNext j₁) = v (cyclicNext j₀) := Fin.ext (by rw [h1, hvj₀_next])
        have heq_j : j₁ = j₀ := cyclicNext_bijectiveL1.injective (hv.injective heq_v)
        have : (v j₁).val = (v j₀).val := congrArg Fin.val (congrArg v heq_j)
        rw [hvj₁, hj₀] at this; dsimp at this; omega
      have hne0 : (v (cyclicNext j₁)).val ≠ 0 := by
        intro h0
        have heq_v : v (cyclicNext j₁) = v j₀ := by rw [hj₀]; exact Fin.ext h0
        have heq_3 : cyclicNext (cyclicNext (cyclicNext j₀)) = j₀ := by
          have : cyclicNext j₁ = j₀ := hv.injective heq_v
          dsimp [j₁] at this
          rw [← hcj₀_next_eq] at this
          exact this
        exact cyclicNext_no_3cycleL1 hn j₀ heq_3
      omega
    have hcj₁_23 : 2 ≤ (c j₁).val ∧ (c j₁).val ≤ 3 := by
      refine ⟨?_, by omega⟩
      by_contra hlt2
      have hlt2' : (c j₁).val < 2 := by omega
      have harc := hcyc j₁
      unfold counterTL1 flipPredL1 at harc
      rw [hvj₁, hvj₁_next] at harc
      simp only [hlt2', ite_true, Bool.false_eq_true, ite_false] at harc
      omega
    -- Third Type-B edge entering `n - 1`
    rcases (hv.comp cyclicNext_bijectiveL1).surjective ⟨n - 1, by omega⟩ with ⟨p_k, hp_k⟩
    dsimp [Function.comp] at hp_k
    have hp_k_val : (v (cyclicNext p_k)).val = n - 1 := by rw [hp_k]
    have h_nm1 : heightL1 n (n - 1) = n - 4 := by dsimp [heightL1]; split_ifs <;> omega
    have hpk_non : ∀ r : Fin k, p_k ≠ idx r := by
      intro r heq
      have hh : heightL1 n (v (cyclicNext p_k)).val = n - 4 := by rw [hp_k_val, h_nm1]
      have hr_top : r.val + 1 = n - 4 := by rw [← hidx_v r, ← heq, hh]
      have hr_fin : r = ⟨n - 5, hrtop_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hr_fin] at heq
      have : (v (cyclicNext p_k)).val = n - 2 := by rw [heq, hvtop_v]
      omega
    have hcpk_lt4 : (c p_k).val < 4 := hnon_idx_lt4 p_k hpk_non
    have hpk_u_h : n - 4 ≤ heightL1 n (v p_k).val := by
      have := heightL1_down hn hcpk_lt4 (hcyc p_k)
      rw [hp_k_val, h_nm1] at this
      exact this
    have hvpk : (v p_k).val = n - 2 := by
      have hlt := (v p_k).isLt
      have hge : n - 2 ≤ (v p_k).val := by
        dsimp [heightL1] at hpk_u_h; split_ifs at hpk_u_h <;> omega
      have hne_nm1 : (v p_k).val ≠ n - 1 := by
        intro hnm1
        have heq : v (cyclicNext p_k) = v p_k := by rw [hp_k]; exact Fin.ext hnm1.symm
        exact (counterTL1_isTournament (c p_k)).1 (v p_k) (by simpa [heq] using hcyc p_k)
      omega
    have hcpk_23 : 2 ≤ (c p_k).val ∧ (c p_k).val ≤ 3 := by
      refine ⟨?_, by omega⟩
      by_contra hlt2
      have hlt2' : (c p_k).val < 2 := by omega
      have harc := hcyc p_k
      unfold counterTL1 flipPredL1 at harc
      rw [hvpk, hp_k_val] at harc
      simp only [hlt2', ite_true, Bool.false_eq_true, ite_false] at harc
      omega
    -- Pigeonhole contradiction on `c j₀, c j₁, c p_k ∈ {2, 3}`
    have hne_01 : (c j₀).val ≠ (c j₁).val := by
      intro h
      have hj_eq : j₀ = j₁ := hc.injective (Fin.ext h)
      have : (v j₀).val = (v j₁).val := congrArg Fin.val (congrArg v hj_eq)
      rw [hj₀, hvj₁] at this; dsimp at this; omega
    have hne_0k : (c j₀).val ≠ (c p_k).val := by
      intro h
      have hj_eq : j₀ = p_k := hc.injective (Fin.ext h)
      have : (v j₀).val = (v p_k).val := congrArg Fin.val (congrArg v hj_eq)
      rw [hj₀, hvpk] at this; dsimp at this; omega
    have hne_1k : (c j₁).val ≠ (c p_k).val := by
      intro h
      have hj_eq : j₁ = p_k := hc.injective (Fin.ext h)
      have : (v j₁).val = (v p_k).val := congrArg Fin.val (congrArg v hj_eq)
      rw [hvj₁, hvpk] at this; omega
    omega
  · -- Matching II (`b 0 = 1`): forward induction forces `b 1 = 2` and `b (n - 5) = 0`
    have hb_fwd : ∀ r : ℕ, (hr : r < k) → (b ⟨r, hr⟩).val = (r + 1) % k := by
      intro r
      induction r with
      | zero =>
        intro _
        have hmod : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp [b]; rw [hmod]; exact hb0_1
      | succ r ih =>
        intro hr
        have hprev : (b ⟨r, by omega⟩).val = r + 1 := by
          rw [ih (by omega)]; exact Nat.mod_eq_of_lt hr
        have hcr := (up_arc_classify hn hr (hcyc (idx ⟨r + 1, hr⟩))
          (hidx_u ⟨r + 1, hr⟩) (hidx_v ⟨r + 1, hr⟩)).2
        by_cases htop_case : r + 1 = n - 5
        · rcases hcr.2.1 htop_case with hsame | hzero
          · exfalso
            have hbeq : b ⟨r + 1, hr⟩ = b ⟨r, by omega⟩ :=
              Fin.ext (by rw [hprev]; dsimp [b]; omega)
            have := congrArg Fin.val (hb_inj hbeq)
            dsimp at this; omega
          · have hk_eq : r + 1 + 1 = k := by dsimp [k]; omega
            rw [hk_eq, Nat.mod_self]
            exact hzero
        · have hlt_top : (r + 1) + 1 < n - 4 := by dsimp [k] at hr; omega
          rcases hcr.1 hlt_top with hsame | hnext
          · exfalso
            have hbeq : b ⟨r + 1, hr⟩ = b ⟨r, by omega⟩ :=
              Fin.ext (by rw [hprev]; dsimp [b]; omega)
            have := congrArg Fin.val (hb_inj hbeq)
            dsimp at this; omega
          · have hmod : (r + 1 + 1) % k = r + 2 := Nat.mod_eq_of_lt (by dsimp [k] at *; omega)
            rw [hmod]
            exact hnext
    have hb1_2 : (c (idx ⟨1, hr1_lt⟩)).val - 4 = 2 := by
      have h := hb_fwd 1 hr1_lt
      have hmod : (1 + 1) % k = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at h; exact h
    have hbtop_0 : (c (idx ⟨n - 5, hrtop_lt⟩)).val - 4 = 0 := by
      have h := hb_fwd (n - 5) hrtop_lt
      have hk_eq : (n - 5 + 1) = k := by dsimp [k]; omega
      rw [hk_eq, Nat.mod_self] at h; exact h
    have hv1_u : (v (idx ⟨1, hr1_lt⟩)).val = 2 := by
      have hc1 := (up_arc_classify hn hr1_lt (hcyc (idx ⟨1, hr1_lt⟩))
        (hidx_u ⟨1, hr1_lt⟩) (hidx_v ⟨1, hr1_lt⟩)).2
      rcases hc1.2.2.2.1 rfl with ⟨hb1, _⟩ | ⟨_, hu2⟩
      · omega
      · exact hu2
    have hvtop_v : (v (cyclicNext (idx ⟨n - 5, hrtop_lt⟩))).val = n - 1 := by
      have hctop := (up_arc_classify hn hrtop_lt (hcyc (idx ⟨n - 5, hrtop_lt⟩))
        (hidx_u ⟨n - 5, hrtop_lt⟩) (hidx_v ⟨n - 5, hrtop_lt⟩)).2
      rcases hctop.2.2.2.2 rfl with ⟨hb_nm5, _⟩ | ⟨_, hv_nm1⟩
      · omega
      · exact hv_nm1
    -- Extract the 3 Type-A edges (`1 -> 0`, `3 -> 2`, `(n-1) -> (n-2)`)
    rcases hv.surjective ⟨1, by omega⟩ with ⟨j₀, hj₀⟩
    have hj₀_non : ∀ r : Fin k, j₀ ≠ idx r := by
      intro r heq
      have hh : heightL1 n (v j₀).val = 0 := by rw [hj₀]; dsimp [heightL1]
      have hr0 : r.val = 0 := by rw [← hidx_u r, ← heq, hh]
      have hr_fin : r = ⟨0, hr0_lt⟩ := Fin.ext hr0
      rw [hr_fin] at heq
      have : (v j₀).val = 0 := by rw [heq, hv0_u]
      rw [hj₀] at this; dsimp at this; omega
    have hcj₀_lt4 : (c j₀).val < 4 := hnon_idx_lt4 j₀ hj₀_non
    have hj₀_next_h : heightL1 n (v (cyclicNext j₀)).val ≤ 0 := by
      have := heightL1_down hn hcj₀_lt4 (hcyc j₀)
      rw [hj₀] at this; dsimp [heightL1] at this; exact this
    have hvj₀_next : (v (cyclicNext j₀)).val = 0 := by
      have hlt := (v (cyclicNext j₀)).isLt
      have hne : v (cyclicNext j₀) ≠ v j₀ :=
        fun h => (counterTL1_isTournament (c j₀)).1 (v j₀) (by simpa [h] using hcyc j₀)
      have hne_val : (v (cyclicNext j₀)).val ≠ 1 := by
        intro h; apply hne; rw [hj₀]; exact Fin.ext h
      dsimp [heightL1] at hj₀_next_h; split_ifs at hj₀_next_h <;> omega
    have hcj₀_next_eq : cyclicNext j₀ = idx ⟨0, hr0_lt⟩ :=
      hv.injective (Fin.ext (by rw [hvj₀_next, hv0_u]))
    have hcj₀_01 : (c j₀).val < 2 := by
      by_contra hge2
      have harc := hcyc j₀
      have hsym01 : symPairL1 0 1 1 0 = true := by
        rw [symPairL1_eq_true_iff]; exact Or.inr ⟨rfl, rfl⟩
      have hj₀_val : (v j₀).val = 1 := congrArg Fin.val hj₀
      unfold counterTL1 flipPredL1 at harc
      rw [hj₀_val, hvj₀_next] at harc
      simp only [hge2, hcj₀_lt4, ite_false, ite_true, hsym01, Bool.true_or] at harc
      omega
    -- Second Type-A edge at `j₁ := cyclicNext (idx 0)` (`v j₁ = 3`)
    let j₁ : Fin n := cyclicNext (idx ⟨0, hr0_lt⟩)
    have hvj₁ : (v j₁).val = 3 := hv0_v
    have hj₁_non : ∀ r : Fin k, j₁ ≠ idx r := by
      intro r heq
      have hh : heightL1 n (v j₁).val = 1 := by rw [hvj₁]; dsimp [heightL1]
      have hr1 : r.val = 1 := by rw [← hidx_u r, ← heq, hh]
      have hr_fin : r = ⟨1, hr1_lt⟩ := Fin.ext hr1
      rw [hr_fin] at heq
      have : (v j₁).val = 2 := by rw [heq, hv1_u]
      omega
    have hcj₁_lt4 : (c j₁).val < 4 := hnon_idx_lt4 j₁ hj₁_non
    have hj₁_next_h : heightL1 n (v (cyclicNext j₁)).val ≤ 1 := by
      have := heightL1_down hn hcj₁_lt4 (hcyc j₁)
      rw [hvj₁] at this; dsimp [heightL1] at this; exact this
    have hvj₁_next : (v (cyclicNext j₁)).val = 2 := by
      have hlt := (v (cyclicNext j₁)).isLt
      have hle3 : (v (cyclicNext j₁)).val ≤ 3 := by
        dsimp [heightL1] at hj₁_next_h; split_ifs at hj₁_next_h <;> omega
      have hne3 : (v (cyclicNext j₁)).val ≠ 3 := by
        intro h3
        have heq : v (cyclicNext j₁) = v j₁ := Fin.ext (by rw [h3, hvj₁])
        exact (counterTL1_isTournament (c j₁)).1 (v j₁) (by simpa [heq] using hcyc j₁)
      have hne0 : (v (cyclicNext j₁)).val ≠ 0 := by
        intro h0
        have heq_v : v (cyclicNext j₁) = v (cyclicNext j₀) := Fin.ext (by rw [h0, hvj₀_next])
        have heq_j : j₁ = j₀ := cyclicNext_bijectiveL1.injective (hv.injective heq_v)
        have : (v j₁).val = (v j₀).val := congrArg Fin.val (congrArg v heq_j)
        rw [hvj₁, hj₀] at this; dsimp at this; omega
      have hne1 : (v (cyclicNext j₁)).val ≠ 1 := by
        intro h1
        have heq_v : v (cyclicNext j₁) = v j₀ := by rw [hj₀]; exact Fin.ext h1
        have heq_3 : cyclicNext (cyclicNext (cyclicNext j₀)) = j₀ := by
          have : cyclicNext j₁ = j₀ := hv.injective heq_v
          dsimp [j₁] at this
          rw [← hcj₀_next_eq] at this
          exact this
        exact cyclicNext_no_3cycleL1 hn j₀ heq_3
      omega
    have hcj₁_01 : (c j₁).val < 2 := by
      by_contra hge2
      have harc := hcyc j₁
      have hsym23 : symPairL1 2 3 3 2 = true := by
        rw [symPairL1_eq_true_iff]; exact Or.inr ⟨rfl, rfl⟩
      unfold counterTL1 flipPredL1 at harc
      rw [hvj₁, hvj₁_next] at harc
      simp only [hge2, hcj₁_lt4, ite_false, ite_true, hsym23, Bool.or_true, Bool.true_or] at harc
      omega
    -- Third Type-A edge entering `n - 2`
    rcases (hv.comp cyclicNext_bijectiveL1).surjective ⟨n - 2, by omega⟩ with ⟨p_k, hp_k⟩
    dsimp [Function.comp] at hp_k
    have hp_k_val : (v (cyclicNext p_k)).val = n - 2 := by rw [hp_k]
    have h_nm2 : heightL1 n (n - 2) = n - 4 := by dsimp [heightL1]; split_ifs <;> omega
    have hpk_non : ∀ r : Fin k, p_k ≠ idx r := by
      intro r heq
      have hh : heightL1 n (v (cyclicNext p_k)).val = n - 4 := by rw [hp_k_val, h_nm2]
      have hr_top : r.val + 1 = n - 4 := by rw [← hidx_v r, ← heq, hh]
      have hr_fin : r = ⟨n - 5, hrtop_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hr_fin] at heq
      have : (v (cyclicNext p_k)).val = n - 1 := by rw [heq, hvtop_v]
      omega
    have hcpk_lt4 : (c p_k).val < 4 := hnon_idx_lt4 p_k hpk_non
    have hpk_u_h : n - 4 ≤ heightL1 n (v p_k).val := by
      have := heightL1_down hn hcpk_lt4 (hcyc p_k)
      rw [hp_k_val, h_nm2] at this
      exact this
    have hvpk : (v p_k).val = n - 1 := by
      have hlt := (v p_k).isLt
      have hge : n - 2 ≤ (v p_k).val := by
        dsimp [heightL1] at hpk_u_h; split_ifs at hpk_u_h <;> omega
      have hne_nm2 : (v p_k).val ≠ n - 2 := by
        intro hnm2
        have heq : v (cyclicNext p_k) = v p_k := by rw [hp_k]; exact Fin.ext hnm2.symm
        exact (counterTL1_isTournament (c p_k)).1 (v p_k) (by simpa [heq] using hcyc p_k)
      omega
    have hcpk_01 : (c p_k).val < 2 := by
      by_contra hge2
      have harc := hcyc p_k
      have hsym_true : symPairL1 (n - 2) (n - 1) (n - 1) (n - 2) = true := by
        rw [symPairL1_eq_true_iff]
        exact Or.inr ⟨rfl, rfl⟩
      unfold counterTL1 flipPredL1 at harc
      rw [hvpk, hp_k_val] at harc
      simp only [hge2, hcpk_lt4, ite_false, ite_true, hsym_true, Bool.or_true] at harc
      omega
    -- Pigeonhole contradiction on `c j₀, c j₁, c p_k ∈ {0, 1}`
    have hne_01 : (c j₀).val ≠ (c j₁).val := by
      intro h
      have hj_eq : j₀ = j₁ := hc.injective (Fin.ext h)
      have : (v j₀).val = (v j₁).val := congrArg Fin.val (congrArg v hj_eq)
      rw [hj₀, hvj₁] at this; dsimp at this; omega
    have hne_0k : (c j₀).val ≠ (c p_k).val := by
      intro h
      have hj_eq : j₀ = p_k := hc.injective (Fin.ext h)
      have : (v j₀).val = (v p_k).val := congrArg Fin.val (congrArg v hj_eq)
      rw [hj₀, hvpk] at this; dsimp at this; omega
    have hne_1k : (c j₁).val ≠ (c p_k).val := by
      intro h
      have hj_eq : j₁ = p_k := hc.injective (Fin.ext h)
      have : (v j₁).val = (v p_k).val := congrArg Fin.val (congrArg v hj_eq)
      rw [hvj₁, hvpk] at this; omega
    omega

theorem lane1_not_stronglyRainbowConnectedConjecture : ¬ StronglyRainbowConnectedConjecture := by
  rintro ⟨N₀, _, hN₀⟩
  let n : ℕ := max N₀ 7
  have hn_ge_N₀ : N₀ ≤ n := Nat.le_max_left N₀ 7
  have hn_ge_7 : 7 ≤ n := Nat.le_max_right N₀ 7
  exact counterTL1_not_rhc hn_ge_7
    (hN₀ n hn_ge_N₀ (counterTL1 (n := n)) counterTL1_isTournament (counterTL1_src hn_ge_7))

end ChakrabortiKimLeeSeo2307

end
