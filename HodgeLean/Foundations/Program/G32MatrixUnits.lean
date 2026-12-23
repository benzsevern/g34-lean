module

public import HodgeLean.Papers.G32MatrixGroupDefs
public import HodgeLean.Papers.G32GeneratorUnitarity

@[expose] public section

/-! # Invertibility in the printed G32 matrix monoid

Generator unitarity extends to their monoid, independently of its cardinality.
-/

noncomputable section

namespace HodgeLean.Foundations.Program

open HodgeLean.Papers

theorem HurwitzPrymRex_g32_isUnit : ∀ X ∈ g32h_G, IsUnit X := by
  have h : g32h_G ≤ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply Submonoid.closure_le.mpr
    intro X hX
    rcases hX with hX | hX | hX | hX
    · subst X
      exact papers_g32_r1_unitary_aux _ g32h_omega_sq_add
    · subst X
      exact papers_g32_r2_unitary_aux _ g32h_omega_sq_add
    · subst X
      exact papers_g32_x_unitary_aux _ g32h_omega_sq_add
    · subst X
      exact papers_g32_y_unitary_aux _ g32h_omega_sq_add
  intro X hX
  exact Unitary.isUnit_coe (U := ⟨X, h hX⟩)

/-- `g32h_G` is left cancellative: its elements are invertible matrices. -/
instance HurwitzPrymRex_g32_leftCancel : LeftCancelMonoid g32h_G :=
  { (inferInstance : Monoid g32h_G) with
    mul_left_cancel := fun a b c h ↦
      Subtype.ext ((HurwitzPrymRex_g32_isUnit a.1 a.2).mul_left_cancel (congrArg Subtype.val h)) }


end HodgeLean.Foundations.Program
