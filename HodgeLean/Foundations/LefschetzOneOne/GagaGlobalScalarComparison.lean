module

public import HodgeLean.Foundations.LefschetzOneOne.GagaGlobalHolomorphicConstants
public import HodgeLean.Foundations.LefschetzOneOne.GagaRegularEvaluation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace

@[expose] public section

/-! # The actual global regular-to-holomorphic scalar comparison -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- A complex constant as an actual global regular section by pullback from the base. -/
def globalAlgebraicConstant (X : Over (Spec ↧ℂ)) : ℂ →+* Γ(X.left, ⊤) :=
  X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

/-- The actual base pullback evaluates to the specified scalar at each complex point. -/
theorem globalAlgebraicConstant_evaluate (X : Over (Spec ↧ℂ)) (c : ℂ) (z : ComplexPoint X) :
    Point.evaluate ⊤ (globalAlgebraicConstant X c) z = c := by
  rw [ComplexPoint.evaluate_top_eq_appTop]
  have hz : X.hom.appTop ≫ z.left.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, z.w]
    simp
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((X.hom.appTop ≫ z.left.appTop) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := rfl
    _ = c := by
      rw [hz]
      exact congr($((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id) c)

/-- Every actual global holomorphic scalar section is the image of a global regular section. -/
theorem regularToHolomorphic_top_surjective (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    Function.Surjective (regularToHolomorphic X ⊤) := by
  intro s
  obtain ⟨c, hc⟩ := globalHolomorphicSection_constant X s
  refine ⟨globalAlgebraicConstant X c, ?_⟩
  apply Subtype.ext
  funext z
  exact (globalAlgebraicConstant_evaluate X c z.1).trans (hc z).symm

/-- The fixed regular-to-holomorphic comparison is bijective on actual global scalar sections. -/
theorem regularToHolomorphic_top_bijective (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    Function.Bijective (regularToHolomorphic X ⊤) :=
  ⟨regularToHolomorphic_injective X ⊤, regularToHolomorphic_top_surjective X⟩

#print axioms globalAlgebraicConstant
#print axioms globalAlgebraicConstant_evaluate
#print axioms regularToHolomorphic_top_surjective
#print axioms regularToHolomorphic_top_bijective
end HodgeLean.Foundations.LefschetzOneOne
