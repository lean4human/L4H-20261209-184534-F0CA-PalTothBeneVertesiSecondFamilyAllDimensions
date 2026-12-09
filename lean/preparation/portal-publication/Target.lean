import Mathlib

open scoped BigOperators
open Matrix

/-- The number of nonzero coefficients carrying label m. -/
noncomputable def PalTothSecondFamily.multiplicity {d : ℕ} (a : Fin d → Fin d → ℝ)
    (μ : Fin d → Fin d → Fin d) (m : Fin d) : ℕ :=
  Fintype.card {p : Fin d × Fin d // a p.1 p.2 ≠ 0 ∧ μ p.1 p.2 = m}

/-- The shield coordinates of the paper's vector t_m. -/
noncomputable def PalTothSecondFamily.tVec {d : ℕ} (a : Fin d → Fin d → ℝ)
    (μ : Fin d → Fin d → Fin d) (m : Fin d) : Fin d × Fin d → ℂ := fun p =>
  if a p.1 p.2 ≠ 0 ∧ μ p.1 p.2 = m then
    (a p.1 p.2 : ℂ) / Real.sqrt d
  else 0

/-- Partial transpose on the second factor of a product basis. -/
abbrev PalTothSecondFamily.partialTranspose {A B : Type*}
    (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun p q => M (p.1, q.2) (q.1, p.2)

/-- The real matrix and complex shield conditions of Definition 2. -/
def PalTothSecondFamily.IsSecondFamilyData (d : ℕ)
    (q : Fin d → Matrix (Fin d) (Fin d) ℝ) (qbar : Fin d → Fin d → ℝ)
    (μ : Fin d → Fin d → Fin d) (a : Fin d → Fin d → ℝ)
    (s : Fin d → Fin d × Fin d → ℂ) : Prop :=
  (∀ k, (q k)ᵀ * q k = 1) ∧
  (∀ m n, ∑ k, qbar m k * qbar n k = if m = n then 1 else 0) ∧
  (∀ i j k, q k i j = a i j * qbar (μ i j) k) ∧
  (∀ i j, a i j ≠ 0 →
    a i j ^ 2 = (d : ℝ) / PalTothSecondFamily.multiplicity a μ (μ i j)) ∧
  (∀ m n, ∑ x, star (s m x) * s n x = if m = n then 1 else 0) ∧
  PalTothSecondFamily.partialTranspose (∑ m, Matrix.vecMulVec (s m) (star (s m))) =
    ∑ m, Matrix.vecMulVec (PalTothSecondFamily.tVec a μ m)
      (star (PalTothSecondFamily.tVec a μ m))

/-- Existence of the second-family construction data in every shield dimension d ≥ 2. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ q qbar μ a s, PalTothSecondFamily.IsSecondFamilyData d q qbar μ a s
