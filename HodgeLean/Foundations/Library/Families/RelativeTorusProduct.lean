module

public import HodgeLean.Foundations.Library.Families.RelativeTorusProductProofs

/-! # Normalized relative torus product

The normalized integral marking is an implication from a continuous pullback of a relative
abelian scheme over a smooth complex base to a contractible paracompact Hausdorff space,
with projective fibres and a prescribed group comparison at one point. It gives a product
on complex points by fibrewise group isomorphisms, with compatibility of degree-one periods.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families

/-- A continuous pullback of a relative abelian scheme over a contractible paracompact Hausdorff
space has an integral product marking with multiplicative fibre maps and the prescribed comparison
at `b₀`.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX line 150, and §6, proof of `thm:transfer`,
TeX lines 369–371 (checked against source). The normalized group product is the bridge to
integral period transport. -/
theorem relTorus_exists_normalizedIntegralProductMarking
    (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom]
    (A : RelativeAbelianScheme M.left) {B : Type} [TopologicalSpace B]
    [ContractibleSpace B] [T2Space B] [ParacompactSpace B]
    (q : B → ComplexPoint M) (hq : Continuous q) (b₀ : B)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec (CommRingCat.of ℂ))) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (e : (b1_complexFiber A (q b₀)).total ≅ X) [IsMonHom e.hom] :
    ∃ P : IntegralProductMarking A q X hP,
      (∀ x, P.fibre b₀ x = Point.map e.inv x) ∧
      ∀ b x y, P.fibre b (x * y) = P.fibre b x * P.fibre b y :=
  relTorus_exists_normalizedIntegralProductMarking_aux M A q hq b₀ hP X e

#print axioms relTorus_exists_normalizedIntegralProductMarking

end HodgeLean.Foundations.Library.Families
