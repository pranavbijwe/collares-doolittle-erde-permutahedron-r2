set_option autoImplicit false

namespace CollaresPermutahedronR2

def pProfile : Nat -> Nat
  | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 8 | 4 => 8 | 5 => 10 | 6 => 10
  | 7 => 12 | 8 => 12 | 9 => 12 | 10 => 14 | 11 => 14 | 12 => 12
  | 13 => 14 | 14 => 14 | 15 => 14 | 16 => 14 | 17 => 14 | 18 => 12
  | 19 => 14 | 20 => 14 | 21 => 14 | 22 => 14 | 23 => 14 | 24 => 12
  | 25 => 14 | 26 => 14 | 27 => 12 | 28 => 12 | 29 => 12 | 30 => 10
  | 31 => 10 | 32 => 8 | 33 => 8 | 34 => 6 | 35 => 4 | 36 => 0
  | _ => 0

theorem pProfile_zero : pProfile 0 = 0 := rfl
theorem pProfile_36 : pProfile 36 = 0 := rfl

theorem pProfile_gt (a : Nat) (h : 36 < a) : pProfile a = 0 := by
  unfold pProfile
  split <;> omega

theorem pProfile_complement (a : Nat) (h : a ≤ 36) : pProfile a = pProfile (36 - a) := by
  have h' : ∀ a < 37, pProfile a = pProfile (36 - a) := by decide
  exact h' a (by omega)

theorem pProfile_ge_four (a : Nat) (h1 : 1 ≤ a) (h2 : a ≤ 35) : 4 ≤ pProfile a := by
  have h' : ∀ a < 36, 1 ≤ a → 4 ≤ pProfile a := by decide
  exact h' a (by omega) h1

def sFn (a : Nat) : Nat := Nat.min 4 a
def mFn (a : Nat) : Nat := Nat.min a (36 - a)
def aff (c d : Int) (a : Nat) : Int := c * (sFn a : Int) + d * (a : Int)

theorem sFn_le_self (a : Nat) : sFn a ≤ a := Nat.min_le_right 4 a

def gFn (S a : Nat) : Int := (pProfile a : Int) - (Nat.min (mFn a) (S - sFn a) : Int)

theorem dFn_ge (a : Nat) (h1 : 1 ≤ a) (h2 : a ≤ 35) :
    (2 : Int) * (sFn a : Int) - (a : Int) ≤ (pProfile a : Int) - (mFn a : Int) := by
  have h' : ∀ a < 36, 1 ≤ a → (2 : Int) * (sFn a : Int) - (a : Int) ≤ (pProfile a : Int) - (mFn a : Int) := by decide
  exact h' a (by omega) h1

theorem gFn_ge_d (S a : Nat) :
    (pProfile a : Int) - (mFn a : Int) ≤ gFn S a := by
  unfold gFn
  have h : (Nat.min (mFn a) (S - sFn a) : Int) ≤ (mFn a : Int) :=
    Int.ofNat_le.mpr (Nat.min_le_left (mFn a) (S - sFn a))
  omega

theorem aff_2_neg1_eq (a : Nat) : aff 2 (-1) a = (2 : Int) * (sFn a : Int) - (a : Int) := by
  unfold aff
  omega

theorem dFn_ge_aff (a : Nat) (h1 : 1 ≤ a) (h2 : a ≤ 35) :
    aff 2 (-1) a ≤ (pProfile a : Int) - (mFn a : Int) := by
  rw [aff_2_neg1_eq]
  exact dFn_ge a h1 h2

theorem gFn_ge_linear_aff (S a : Nat) (h1 : 1 ≤ a) (h2 : a ≤ 35) :
    aff 2 (-1) a ≤ gFn S a := by
  have hd := dFn_ge_aff a h1 h2
  have hg := gFn_ge_d S a
  omega

theorem gFn_finite_le13 : ∀ S < 14, ∀ a < 36, 1 ≤ a → (3 : Int) ≤ gFn S a := by decide
theorem gFn_finite_14 : ∀ a < 36, 1 ≤ a → aff 1 0 a ≤ 2 * gFn 14 a := by decide
theorem gFn_finite_15 : ∀ a < 36, 1 ≤ a → aff 4 (-1) a ≤ 4 * gFn 15 a := by decide
theorem gFn_finite_16_19 : ∀ S < 20, 16 ≤ S → ∀ a < 36, 1 ≤ a → aff 3 (-1) a ≤ 2 * gFn S a := by decide
theorem gFn_finite_20 : ∀ a < 36, 1 ≤ a → aff 5 (-2) a ≤ 3 * gFn 20 a := by decide

def sumL : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumL xs

theorem sumL_append : ∀ (l1 l2 : List Nat), sumL (l1 ++ l2) = sumL l1 + sumL l2 := by
  intro l1 l2
  induction l1 with
  | nil => simp [sumL]
  | cons x xs ih => simp [sumL, ih]; omega

theorem sumL_map_le (f g : Nat -> Nat) (l : List Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumL (l.map f) ≤ sumL (l.map g) := by
  induction l with
  | nil => simp [sumL]
  | cons x xs ih =>
      have hx : f x ≤ g x := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
      have := ih hxs
      simp [sumL]
      omega

theorem sumL_pos (l : List Nat) (hne : l ≠ []) (hpos : ∀ y ∈ l, 1 ≤ y) : 1 ≤ sumL l := by
  cases l with
  | nil => contradiction
  | cons y ys =>
      have hy : 1 ≤ y := hpos y (by simp)
      simp [sumL]
      omega

def isum : List Int -> Int
  | [] => 0
  | x :: xs => x + isum xs

theorem isum_map_le (f g : Nat -> Int) (l : List Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    isum (l.map f) ≤ isum (l.map g) := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
      have hx : f x ≤ g x := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
      have := ih hxs
      simp [isum]
      omega

theorem isum_map_sub (f g : Nat -> Int) : ∀ l : List Nat,
    isum (l.map (fun x => f x - g x)) = isum (l.map f) - isum (l.map g) := by
  intro l
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum, ih]; omega

theorem isum_map_add (f g : Nat -> Int) : ∀ l : List Nat,
    isum (l.map (fun x => f x + g x)) = isum (l.map f) + isum (l.map g) := by
  intro l
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum, ih]; omega

theorem isum_map_mul (c : Int) (f : Nat -> Int) : ∀ l : List Nat,
    isum (l.map (fun x => c * f x)) = c * isum (l.map f) := by
  intro l
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum, ih, Int.mul_add]

theorem isum_map_const (c : Int) : ∀ l : List Nat,
    isum (l.map (fun _ => c)) = c * (l.length : Int) := by
  intro l
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
      have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by
        rw [Int.natCast_add]
        simp
      simp only [List.map_cons, isum, ih, List.length_cons]
      rw [hlen, Int.mul_add, Int.mul_one]
      omega

theorem isum_map_natCast (f : Nat -> Nat) : ∀ l : List Nat,
    isum (l.map (fun x => (f x : Int))) = (sumL (l.map f) : Int) := by
  intro l
  induction l with
  | nil => simp [isum, sumL]
  | cons x xs ih =>
      show (f x : Int) + isum (xs.map (fun x => (f x : Int))) = (f x + sumL (xs.map f) : Int)
      rw [ih]

def pL (lam : List Nat) : Nat := sumL (lam.map pProfile)
def SOf (lam : List Nat) : Nat := sumL (lam.map sFn)
def b3L (lam : List Nat) : Nat :=
  sumL (lam.map (fun a => Nat.min (mFn a) (SOf lam - sFn a)))

theorem isum_gFn (lam : List Nat) :
    isum (lam.map (gFn (SOf lam))) = (pL lam : Int) - (b3L lam : Int) := by
  unfold gFn pL b3L
  have h := isum_map_sub (fun x => (pProfile x : Int))
      (fun x => (Nat.min (mFn x) (SOf lam - sFn x) : Int)) lam
  exact h.trans (by rw [isum_map_natCast, isum_map_natCast])

theorem isum_aff (c d : Int) (lam : List Nat) :
    isum (lam.map (aff c d)) = c * (SOf lam : Int) + d * (sumL lam : Int) := by
  unfold aff SOf
  rw [isum_map_add, isum_map_mul, isum_map_mul, isum_map_natCast, isum_map_natCast]
  simp

theorem mem_le_35 (lam : List Nat) (hpos : ∀ x ∈ lam, 1 ≤ x) (hlen2 : 2 ≤ lam.length)
    (hsum : sumL lam = 36) : ∀ x ∈ lam, x ≤ 35 := by
  intro x hx
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp hx
  have hlen_rest : 1 ≤ l1.length + l2.length := by
    have h := hlen2
    simp [List.length_append] at h
    omega
  have hne : l1 ++ l2 ≠ [] := by
    intro h
    have h0 : (l1 ++ l2).length = 0 := by simp [h]
    rw [List.length_append] at h0
    omega
  have hpos_rest : ∀ y ∈ l1 ++ l2, 1 ≤ y := by
    intro y hy
    apply hpos y
    cases List.mem_append.mp hy with
    | inl h1 => exact List.mem_append.mpr (Or.inl h1)
    | inr h2 => exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr h2)))
  have hpos_sum : 1 ≤ sumL (l1 ++ l2) := sumL_pos (l1 ++ l2) hne hpos_rest
  rw [sumL_append] at hpos_sum
  have hs := hsum
  rw [sumL_append] at hs
  simp [sumL] at hs
  omega

theorem partition_inequality (lam : List Nat)
    (hpos : ∀ x ∈ lam, 1 ≤ x)
    (hlen2 : 2 ≤ lam.length)
    (hsum : sumL lam = 36) :
    b3L lam + 6 ≤ pL lam := by
  have hle35 : ∀ x ∈ lam, x ≤ 35 := mem_le_35 lam hpos hlen2 hsum
  have hSle : SOf lam ≤ 36 := by
    have h1 := sumL_map_le sFn (fun x => x) lam (fun x _ => sFn_le_self x)
    simpa [SOf, hsum] using h1
  have hg : isum (lam.map (gFn (SOf lam))) = (pL lam : Int) - (b3L lam : Int) := isum_gFn lam
  have hlin : ∀ (c d e : Int), (∀ a ∈ lam, aff c d a ≤ e * gFn (SOf lam) a) →
      c * (SOf lam : Int) + d * 36 ≤ e * isum (lam.map (gFn (SOf lam))) := by
    intro c d e h
    have h1 := isum_map_le (aff c d) (fun a => e * gFn (SOf lam) a) lam h
    rw [isum_aff c d lam, isum_map_mul] at h1
    simpa [hsum] using h1
  have h6 : (6 : Int) ≤ isum (lam.map (gFn (SOf lam))) := by
    by_cases hS13 : SOf lam ≤ 13
    · have hpw : ∀ a ∈ lam, (fun _ : Nat => (3 : Int)) a ≤ gFn (SOf lam) a := by
        intro a ha
        have ha35 := hle35 a ha
        have ha1 := hpos a ha
        exact gFn_finite_le13 (SOf lam) (by omega) a (by omega) ha1
      have h1 := isum_map_le (fun _ : Nat => (3 : Int)) (gFn (SOf lam)) lam hpw
      rw [isum_map_const] at h1
      have hlen : (2 : Int) ≤ (lam.length : Int) := Int.ofNat_le.mpr hlen2
      omega
    · by_cases hS14 : SOf lam = 14
      · rw [hS14]
        have hpw : ∀ a ∈ lam, aff 1 0 a ≤ 2 * gFn (SOf lam) a := by
          intro a ha
          have h := gFn_finite_14 a (by have := hle35 a ha; omega) (hpos a ha)
          rwa [← hS14] at h
        have h1 := hlin 1 0 2 hpw
        rw [hS14] at h1
        simp at h1
        omega
      · by_cases hS15 : SOf lam = 15
        · rw [hS15]
          have hpw : ∀ a ∈ lam, aff 4 (-1) a ≤ 4 * gFn (SOf lam) a := by
            intro a ha
            have h := gFn_finite_15 a (by have := hle35 a ha; omega) (hpos a ha)
            rwa [← hS15] at h
          have h1 := hlin 4 (-1) 4 hpw
          rw [hS15] at h1
          simp at h1
          omega
        · by_cases hS19 : SOf lam ≤ 19
          · have hS16 : 16 ≤ SOf lam := by omega
            have hS16I : (16 : Int) ≤ (SOf lam : Int) := Int.ofNat_le.mpr hS16
            have hpw : ∀ a ∈ lam, aff 3 (-1) a ≤ 2 * gFn (SOf lam) a := by
              intro a ha
              exact gFn_finite_16_19 (SOf lam) (by omega) hS16 a (by have := hle35 a ha; omega) (hpos a ha)
            have h1 := hlin 3 (-1) 2 hpw
            simp at h1
            omega
          · by_cases hS20 : SOf lam = 20
            · rw [hS20]
              have hpw : ∀ a ∈ lam, aff 5 (-2) a ≤ 3 * gFn (SOf lam) a := by
                intro a ha
                have h := gFn_finite_20 a (by have := hle35 a ha; omega) (hpos a ha)
                rwa [← hS20] at h
              have h1 := hlin 5 (-2) 3 hpw
              rw [hS20] at h1
              simp at h1
              omega
            · have hS21 : 21 ≤ SOf lam := by omega
              have hS21I : (21 : Int) ≤ (SOf lam : Int) := Int.ofNat_le.mpr hS21
              have hpw : ∀ a ∈ lam, aff 2 (-1) a ≤ 1 * gFn (SOf lam) a := by
                intro a ha
                simpa using gFn_ge_linear_aff (SOf lam) a (hpos a ha) (hle35 a ha)
              have h1 := hlin 2 (-1) 1 hpw
              simp at h1
              omega
  rw [hg] at h6
  omega

/-! ### 4. Exact per-pair bridge cap and the elementary b3 bound -/

def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

theorem perm5_edge_accounting :
    2 * 2 = 4 ∧
    choose3 6 = 20 ∧
    20 * 36 = 720 ∧
    90 * 4 = 360 ∧
    20 * 72 + 360 = 1800 ∧
    5 * 720 = 2 * 1800 := by decide

def sum20 (f : Nat -> Nat) : Nat := sumL ((List.range 20).map f)
def qRow (e : Nat -> Nat -> Nat) (i : Nat) : Nat := sum20 (fun j => e i j)
def b3Of (a : Nat -> Nat) : Nat :=
  sum20 (fun i => Nat.min (a i) (Nat.min (36 - a i)
    (sum20 (fun j => if j = i then 0 else Nat.min 4 (a j)))))

theorem le_sumL_map_of_mem (f : Nat -> Nat) {l : List Nat} {x : Nat} (hx : x ∈ l) :
    f x ≤ sumL (l.map f) := by
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp hx
  rw [List.map_append, sumL_append]
  simp [sumL]
  omega

theorem b3_bound (a : Nat -> Nat) (e : Nat -> Nat -> Nat)
    (hsym : ∀ i j, e i j = e j i)
    (hdiag : ∀ i, e i i = 0)
    (hcap : ∀ i j, i ≠ j → e i j ≤ 4)
    (hrowa : ∀ i, qRow e i ≤ a i)
    (hrow36 : ∀ i, qRow e i ≤ 36 - a i) :
    sum20 (qRow e) ≤ b3Of a := by
  unfold b3Of sum20
  apply sumL_map_le
  intro i hi
  have hi20 : i < 20 := List.mem_range.mp hi
  apply Nat.le_min.mpr
  refine ⟨hrowa i, Nat.le_min.mpr ⟨hrow36 i, ?_⟩⟩
  unfold qRow sum20
  apply sumL_map_le
  intro j hj
  have hj20 : j < 20 := List.mem_range.mp hj
  by_cases hji : j = i
  · subst hji
    simp [hdiag]
  · have hne : i ≠ j := fun h => hji h.symm
    simp [hji]
    apply Nat.le_min.mpr
    refine ⟨hcap i j hne, ?_⟩
    calc e i j = e j i := hsym i j
      _ ≤ qRow e j := le_sumL_map_of_mem (fun k => e j k) hi
      _ ≤ a j := hrowa j

/-! ### 5. Exact reduction algebra (Nat and Int forms) -/

theorem intra_degree_identity (eIntra bdIntra : Nat) (h : 2 * eIntra + bdIntra = 4 * 36) :
    2 * eIntra + bdIntra = 144 := by omega

theorem total_boundary_identity (eIntra eBridge bdTotal : Nat)
    (h : 2 * (eIntra + eBridge) + bdTotal = 5 * 36) :
    2 * (eIntra + eBridge) + bdTotal = 180 := by omega

theorem main_inequality_implication (eIntra eBridge bdIntra bdTotal : Nat)
    (hid1 : 2 * eIntra + bdIntra = 4 * 36)
    (hid2 : 2 * (eIntra + eBridge) + bdTotal = 5 * 36)
    (h : 2 * eBridge ≤ bdIntra) :
    eIntra + eBridge ≤ 72 ∧ 36 ≤ bdTotal := by omega

theorem sharp_stability_implication (eIntra eBridge bdIntra bdTotal : Nat)
    (hid1 : 2 * eIntra + bdIntra = 4 * 36)
    (hid2 : 2 * (eIntra + eBridge) + bdTotal = 5 * 36)
    (h : 2 * eBridge + 6 ≤ bdIntra) :
    eIntra + eBridge ≤ 69 ∧ 42 ≤ bdTotal := by omega

theorem main_inequality_implication_int (eIntra eBridge bdIntra bdTotal : Int)
    (hid1 : 2 * eIntra + bdIntra = 4 * 36)
    (hid2 : 2 * (eIntra + eBridge) + bdTotal = 5 * 36)
    (h : 2 * eBridge ≤ bdIntra) :
    eIntra + eBridge ≤ 72 ∧ 36 ≤ bdTotal := by omega

theorem sharp_stability_implication_int (eIntra eBridge bdIntra bdTotal : Int)
    (hid1 : 2 * eIntra + bdIntra = 4 * 36)
    (hid2 : 2 * (eIntra + eBridge) + bdTotal = 5 * 36)
    (h : 2 * eBridge + 6 ≤ bdIntra) :
    eIntra + eBridge ≤ 69 ∧ 42 ≤ bdTotal := by omega

end CollaresPermutahedronR2
