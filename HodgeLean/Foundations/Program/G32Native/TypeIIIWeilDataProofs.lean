module

public import HodgeLean.Foundations.Program.G32Native.TypeIIIRealization
public import HodgeLean.Foundations.Program.G32Native.TypeIIISixfold
public import HodgeLean.Foundations.Program.G32Native.TypeIIIActualRosati
public import HodgeLean.Foundations.Program.G32Native.GeneralTypeIIIDefs
public import HodgeLean.Foundations.PositivePolarization

public section

/-! # Body for the Weil data of a polarized type III sixfold -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native

namespace HodgeLean.Foundations.Program.GeneralTypeIII

variable {A : Over (Spec ↧ℂ)} [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] {pol : HQ A 2}

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

/-- The retained pullback agrees with the rational endomorphism action, since both
are rational algebra maps with the same values on integral endomorphisms. -/
private theorem pullback_eq_abelianEnd0Action (Q : TypeIIISixfoldData A pol)
    (d : AbelianEnd0 A) : Q.pullback d = abelianEnd0Action A d := by
  induction d using TensorProduct.inductionOn with
  | tmul q f =>
    have hq : q ⊗ₜ[ℤ] f = q • ((1 : ℚ) ⊗ₜ[ℤ] f) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, Q.pullback_integral, spec_g4_abelianEnd0Action_tmul, one_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem typeIII_weil_data_aux (G : TypeIIIPolarizedSixfold A pol) :
    ∃ Q : TypeIIISixfoldData A pol,
      Q.b = G.b ∧
      (typeIIIWeilAction Q).J =
        (abelianEnd0Action A (G.endomorphisms ⟨0, 1, 0, 0⟩)).unop ∧
      ∃ h : SixfoldData A (typeIIIWeilAction Q) pol, ∀ d x y,
        polarizationForm (torusCohomology_cupProductOf A) h.nondegenerate
          ((abelianEnd0Action A (G.endomorphisms d)).unop x) y =
        polarizationForm (torusCohomology_cupProductOf A) h.nondegenerate x
          ((abelianEnd0Action A (G.endomorphisms (star d))).unop y) := by
  obtain ⟨b, hb, θ, hdim, hη, hpos⟩ := G
  obtain ⟨Q, hQb, hQθ⟩ := typeIII_homology_realization_aux
    (⟨b, hb, θ, hdim, hη, hpos⟩ : TypeIIIPolarizedSixfold A pol)
  dsimp only at hQb hQθ ⊢
  subst hQb
  have hθ : Q.endomorphisms = θ := eq_of_heq hQθ
  subst hθ
  obtain ⟨hJ, hdim6, hW, hR, -⟩ := typeIII_lemma81 Q
  refine ⟨Q, rfl, ?_, ⟨hdim6, hW, Q.nondegenerate, hR⟩, fun d x y => ?_⟩
  · rw [hJ, pullback_eq_abelianEnd0Action]
  · have hP : p1_IsPolarization A pol := (p1_isPolarization_iff A pol).2 ⟨hη, hpos⟩
    have hstar := typeIII_actual_rosati Q.b hb Q.endomorphisms hP d
    have hadj := p1_abelianEnd0Action_rosati A hP (Q.endomorphisms d)
    rw [← hstar]
    refine (p1_dualForm_adjoint _ _ x y).trans ?_
    exact congrArg (fun T : Module.End ℚ (HQ A 1) =>
      polarizationForm (torusCohomology_cupProductOf A) Q.nondegenerate x (T y)) hadj.symm

end HodgeLean.Foundations.Program.GeneralTypeIII
