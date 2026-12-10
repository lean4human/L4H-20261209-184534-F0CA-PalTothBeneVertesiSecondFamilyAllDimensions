import Target

/-!
Explicit data for every `d ≥ 2`.

Index everything by `Fin d` with addition modulo `d`. Take the labels
`μ i j = i + j`, all coefficients `a i j = 1`, the vectors `q̄ m = e m` of the
standard basis, and `Q^k` the permutation matrix with entry `1` exactly when
`i + j = k`. Each label is carried by `d` pairs, so the square law reads `1 = d / d`.
The vector `t m` is `1 / √d` on the pairs with `i + j = m`. For the shield take
`s m` equal to `1 / √d` on the pairs with `i - j = m`. Both sides of the shield
identity have entry `1 / d` at `(p, q)` exactly when `p.1 + p.2 = q.1 + q.2`,
since `p.1 - q.2 = q.1 - p.2` is the same condition, and `0` elsewhere.
-/

/-- `Q^k` has entry `1` exactly when `i + j = k`. -/
noncomputable def pt_q (d : ℕ) (k : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i + j = k then 1 else 0

/-- `q̄ m` is the `m`-th standard basis vector. -/
noncomputable def pt_qbar (d : ℕ) : Fin d → Fin d → ℝ := fun m k => if m = k then 1 else 0

/-- The label of `(i, j)` is `i + j`. -/
def pt_mu (d : ℕ) : Fin d → Fin d → Fin d := fun i j => i + j

/-- Every coefficient is `1`. -/
noncomputable def pt_a (d : ℕ) : Fin d → Fin d → ℝ := fun _ _ => 1

/-- The amplitude `1 / √d`. -/
noncomputable def pt_c (d : ℕ) : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹

/-- `s m` is `1 / √d` on the pairs with `i - j = m`. -/
noncomputable def pt_s (d : ℕ) : Fin d → Fin d × Fin d → ℂ := fun m x =>
  if x.1 - x.2 = m then pt_c d else 0

theorem pt_cc (d : ℕ) : star (pt_c d) * pt_c d = ((d : ℂ))⁻¹ := by
  have h1 : star (pt_c d) = pt_c d := by
    rw [pt_c, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h2 : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    exact Complex.ofReal_natCast d
  rw [h1, pt_c, ← mul_inv, h2]

theorem pt_sum_ind {d : ℕ} [NeZero d] (j j' k : Fin d) :
    (∑ i : Fin d, (if i + j = k then (1 : ℝ) else 0) * (if i + j' = k then 1 else 0)) =
      if j = j' then 1 else 0 := by
  rw [Finset.sum_eq_single (k - j)]
  · have h1 : k - j + j = k := sub_add_cancel k j
    by_cases h : j = j'
    · subst h
      rw [if_pos h1, if_pos rfl, mul_one]
    · have h2 : ¬ (k - j + j' = k) := by
        intro h3
        apply h
        have h4 : j' = k - (k - j) := eq_sub_of_add_eq' h3
        rw [h4, sub_sub_cancel]
      rw [if_pos h1, if_neg h2, if_neg h, mul_zero]
  · intro i _ hi
    have h5 : ¬ (i + j = k) := fun h' => hi (eq_sub_of_add_eq h')
    rw [if_neg h5, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Each label is carried by exactly `d` pairs. -/
def pt_equiv (d : ℕ) [NeZero d] (m : Fin d) :
    {p : Fin d × Fin d // pt_a d p.1 p.2 ≠ 0 ∧ pt_mu d p.1 p.2 = m} ≃ Fin d where
  toFun p := p.1.1
  invFun i := ⟨(i, m - i), by simp [pt_a, pt_mu]⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, _, h2⟩
    apply Subtype.ext
    have h3 : i + j = m := h2
    exact Prod.ext rfl (eq_sub_of_add_eq' h3).symm
  right_inv _ := rfl

theorem pt_mult (d : ℕ) [NeZero d] (m : Fin d) :
    PalTothSecondFamily.multiplicity (pt_a d) (pt_mu d) m = d := by
  unfold PalTothSecondFamily.multiplicity
  exact (Fintype.card_congr (pt_equiv d m)).trans (Fintype.card_fin d)

theorem pt_count_sub {d : ℕ} [NeZero d] (m : Fin d) (C : ℂ) :
    (∑ x : Fin d × Fin d, if x.1 - x.2 = m then C else 0) = (d : ℂ) * C := by
  have h : ∀ a : Fin d, (∑ b : Fin d, if a - b = m then C else 0) = C := by
    intro a
    rw [Finset.sum_eq_single (a - m)]
    · rw [if_pos (sub_sub_cancel a m)]
    · intro b _ hb
      have hab : ¬ (a - b = m) := fun hab => hb (by rw [← hab, sub_sub_cancel])
      rw [if_neg hab]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Fintype.sum_prod_type]
  calc (∑ a : Fin d, ∑ b : Fin d, if (a, b).1 - (a, b).2 = m then C else 0)
      = ∑ _a : Fin d, C := Finset.sum_congr rfl (fun a _ => h a)
    _ = (d : ℂ) * C := by simp

theorem pt_sum_pair {d : ℕ} (α β : Fin d) (c1 c2 : ℂ) :
    (∑ m : Fin d, (if α = m then c1 else 0) * star (if β = m then c2 else 0)) =
      if α = β then c1 * star c2 else 0 := by
  rw [Finset.sum_eq_single α]
  · by_cases h : α = β
    · rw [if_pos (rfl : α = α), if_pos h.symm, if_pos h]
    · rw [if_pos (rfl : α = α), if_neg (Ne.symm h), if_neg h, star_zero, mul_zero]
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pt_tvec (d : ℕ) (m : Fin d) (x : Fin d × Fin d) :
    PalTothSecondFamily.tVec (pt_a d) (pt_mu d) m x = if x.1 + x.2 = m then pt_c d else 0 := by
  simp only [PalTothSecondFamily.tVec]
  by_cases h : x.1 + x.2 = m
  · rw [if_pos (show pt_a d x.1 x.2 ≠ 0 ∧ pt_mu d x.1 x.2 = m from ⟨one_ne_zero, h⟩),
      if_pos h]
    simp only [pt_a, pt_c, Complex.ofReal_one, one_div]
  · rw [if_neg (show ¬ (pt_a d x.1 x.2 ≠ 0 ∧ pt_mu d x.1 x.2 = m) from fun h' => h h'.2),
      if_neg h]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  haveI : NeZero d := ⟨by omega⟩
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨pt_q d, pt_qbar d, pt_mu d, pt_a d, pt_s d, ?_⟩
  unfold PalTothSecondFamily.IsSecondFamilyData
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- each `Q^k` is orthogonal
    intro k
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, pt_q, Matrix.of_apply]
    exact pt_sum_ind j j' k
  · -- the vectors `q̄ m` are orthonormal
    intro m n
    simp only [pt_qbar]
    rw [Finset.sum_eq_single m]
    · by_cases h : m = n
      · rw [if_pos rfl, if_pos h.symm, if_pos h, mul_one]
      · rw [if_pos rfl, if_neg (Ne.symm h), if_neg h, mul_zero]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · -- labelled factorization
    intro i j k
    show (if i + j = k then (1 : ℝ) else 0) = 1 * (if i + j = k then (1 : ℝ) else 0)
    rw [one_mul]
  · -- the square law
    intro i j _
    rw [pt_mult, div_self (Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)]
    simp [pt_a]
  · -- the shield vectors are orthonormal
    intro m n
    have hterm : ∀ x : Fin d × Fin d, star (pt_s d m x) * pt_s d n x =
        if x.1 - x.2 = m then (if m = n then ((d : ℂ))⁻¹ else 0) else 0 := by
      intro x
      by_cases h1 : x.1 - x.2 = m
      · by_cases h2 : x.1 - x.2 = n
        · have hmn : m = n := h1.symm.trans h2
          simp only [pt_s, if_pos h1, if_pos h2, if_pos hmn]
          exact pt_cc d
        · have hmn : ¬ m = n := fun e => h2 (h1.trans e)
          simp only [pt_s, if_pos h1, if_neg h2, if_neg hmn, mul_zero]
      · simp only [pt_s, if_neg h1, star_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), pt_count_sub]
    by_cases hmn : m = n
    · rw [if_pos hmn, if_pos hmn, mul_inv_cancel₀ hd0]
    · rw [if_neg hmn, if_neg hmn, mul_zero]
  · -- the shield identity
    ext p q
    simp only [PalTothSecondFamily.partialTranspose, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, pt_tvec, pt_s]
    rw [pt_sum_pair, pt_sum_pair]
    by_cases h : p.1 + p.2 = q.1 + q.2
    · rw [if_pos (sub_eq_sub_iff_add_eq_add.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (sub_eq_sub_iff_add_eq_add.mp h')), if_neg h]
