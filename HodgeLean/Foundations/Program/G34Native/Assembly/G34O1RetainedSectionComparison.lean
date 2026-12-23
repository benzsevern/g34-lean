module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34O1RetainedSectionComparisonProofs

/-! Implication from the retained projective presentation to its section values in
the graph theta normalization. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

namespace HodgeLean.Foundations.Program.G34Native.G34O1Theta

open G34PaperModuliA2W G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

/-- In the graph marking, the analytified sections of the specified retained presentation
have the values of the selected cubic basis on every graph lift.
Source: G34 v1.5 §2.1, TeX line 150, and §6, lines 369–371, checked against source for
the marked fibres. The section comparison uses `referenceFactorCoordinates_of_thetaPresentation`
and the values in `GraphCubeFrameData.thetaPresentation`. -/
theorem g34RetainedSections_analytify_eq_graphBasis
    {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) {n : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
    (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f (graphCubeFrameAt b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let L := (Scheme.Modules.pullback δ.inv.left).obj A.pol
    let σ := fun i ↦ ((Scheme.Modules.pullbackPushforwardAdjunction δ.inv.left).unit.app
      A.pol).app ⊤ (P.σ i)
    ∃ (u : MarkedUniformization X[w.val]) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (C : HasFactorCoordinates X[w.val] L u Q 3 0)
      (lift : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration),
      (∀ z, u.cover (lift z) =
        theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))) ∧
      ∀ i z, (C.sections ⊤ (analytifyGlobalSection X[w.val] L (σ i))).val ⟨lift z, trivial⟩ =
        ((graphCubeFrameAt b).basis w i).val (graphThetaCoordinates w.val z) :=
  G34O1ThetaProofs.g34RetainedSections_analytify_eq_graphBasis_aux w A δ P hP

example {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) {n : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
    (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f (graphCubeFrameAt b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let L := (Scheme.Modules.pullback δ.inv.left).obj A.pol
    let σ := fun (i : Fin ((graphCubeFrameAt b).n + 1)) ↦ ((Scheme.Modules.pullbackPushforwardAdjunction δ.inv.left).unit.app
      A.pol).app ⊤ (P.σ i)
    ∃ (u : MarkedUniformization X[w.val]) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (C : HasFactorCoordinates X[w.val] L u Q 3 0)
      (lift : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration),
      u.cover 0 = theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift 0))) ∧
      ∀ (i : Fin ((graphCubeFrameAt b).n + 1)) (z : Cover),
        (C.sections ⊤ (analytifyGlobalSection X[w.val] L (σ i))).val ⟨lift z, trivial⟩ =
          ((graphCubeFrameAt b).basis w i).val (graphThetaCoordinates w.val z) := by
  have comparison := g34RetainedSections_analytify_eq_graphBasis w A δ P hP
  obtain ⟨u, Q, C, lift, hcover, hsections⟩ := comparison
  refine ⟨u, Q, C, lift, ?_, hsections⟩
  calc
    u.cover 0 = u.cover (lift (0 : Cover)) := congrArg u.cover (map_zero lift).symm
    _ = _ := hcover 0

#print axioms g34RetainedSections_analytify_eq_graphBasis

end HodgeLean.Foundations.Program.G34Native.G34O1Theta
