module

public import HodgeLean.Foundations.LefschetzOneOne.GagaNativeLocalComparison
public import HodgeLean.Foundations.LefschetzOneOne.GagaNativePullbackScalar
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

@[expose] public section

/-! # Faithful flatness for the actual ring-valued analytification scalar route -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The actual analytification scalar route to native germs is faithfully flat. -/
theorem nativeAnalytificationScalarStalk_faithfullyFlat (X : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral X.left] [Smooth X.hom] [SmoothOfRelativeDimension d X.hom]
    [IsProjective X.hom] (p : AlgebraicGeometry.ComplexPoint X) :
    letI : CommRing ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
      X.left.ringCatSheaf.obj p.underlying) := ringValuedStalkCommRing X.left.presheaf p.underlying
    ((holomorphicStalk_nativeAnalyticGerm X d p).comp
      (analytificationScalarStalkMap X p)).FaithfullyFlat := by
  letI : CommRing ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
    X.left.ringCatSheaf.obj p.underlying) := ringValuedStalkCommRing X.left.presheaf p.underlying
  rw [analytificationScalarStalkMap_native]
  let e : ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
      X.left.ringCatSheaf.obj p.underlying) ≃+* X.left.presheaf.stalk p.underlying :=
    scalarStalkRingEquiv X.left.presheaf p.underlying
  have he : e.toRingHom.FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective (f := e.toRingHom) e.bijective
  have hf : (s2e_stalk_nativeAnalyticGerm X d p).FaithfullyFlat :=
    nativeAnalyticGerm_faithfullyFlat X d p
  exact RingHom.FaithfullyFlat.stableUnderComposition e.toRingHom
    (s2e_stalk_nativeAnalyticGerm X d p) he hf

#print axioms nativeAnalytificationScalarStalk_faithfullyFlat
end HodgeLean.Foundations.LefschetzOneOne
