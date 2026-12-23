module

public import HodgeLean.Foundations.Motives.CorrespondenceLocalizedNormalization

@[expose] public section

/-! # The actual constant-cohomology normalization in the derived category
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

local instance constantCohomologySiteDerived (X : Over (Spec ↧ℂ)) :
    HasDerivedCategory (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) :=
  analyticHasDerivedCategory X

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original comparison with constant-sheaf cohomology uses its literal source and target isomorphisms. -/
theorem constantCohomologyComparison_hom (K : Type) [Field K]
    (X : Over (Spec ↧ℂ)) (n : ℕ) (α : ℍ^(n : ℤ)(X; constantFieldSheafComplexInt K X)) :
    (hypercohomologyAddEquivConstantCohomology K X n α).hom =
      DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift X).inv ≫
        hypercohomologyDerivedEquiv X (constantFieldSheafComplexInt K X) n α ≫
          (DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle K X).hom)⟦(n : ℤ)⟧' := by
  let I := constantIntegerSheafComplexIntIsoSingleULift X
  let J := constantFieldSheafComplexIntIsoSingle K X
  have hqi : analyticQuasiIsomorphisms X I.hom :=
    (HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance
  let γ := ((Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X)
      (0 : ℤ) rfl I.hom hqi).comp α (add_zero (n : ℤ))).comp
        (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl J.hom)
        (zero_add (n : ℤ))
  calc
    _ = Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q γ := by
      change Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0} γ) = _
      erw [Localization.SmallShiftedHom.equiv_chgUniv]
    _ = _ := localizedIso_normalization X I J (n : ℤ) α

end HodgeLean.Foundations.Motives
