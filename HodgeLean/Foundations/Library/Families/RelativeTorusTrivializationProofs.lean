module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs
public import HodgeLean.Foundations.Library.Families.EhresmannTriviality
public import HodgeLean.Foundations.Library.Families.RelativeTorusFibre

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

theorem relTorus_pullback_trivialization_aux (M : Over (Spec (CommRingCat.of ℂ)))
    [Smooth M.hom] (A : RelativeAbelianScheme M.left) {B : Type} [TopologicalSpace B]
    [ContractibleSpace B] [T2Space B] [ParacompactSpace B] (q : B → ComplexPoint M)
    (hq : Continuous q) (b₀ : B) :
    ∃ (φ : ∀ b, ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        ComplexPoint (b1_complexFiber A (q b)).total)
      (Φ : B × ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
          Point.map (relTorus_totalProj M A) x.2 = q x.1}),
      φ b₀ = Homeomorph.refl _ ∧
      ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y)) :=
  relTorus_pullback_trivialization_of_steps M A q hq b₀ (relTorus_totalProj_locallyTrivial M A)
    (fun pr hloc ↦ bundle_trivial_of_contractible_normalized pr hloc b₀)

end HodgeLean.Foundations.Library.Families
