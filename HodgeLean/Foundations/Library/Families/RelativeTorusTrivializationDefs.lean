module

public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs

@[expose] public section

/-! # Pulled-back relative abelian families on complex points: definitions

For a relative abelian scheme `A` over `M` (with `M` over `Spec ℂ`), the structure map of the
total space `A → M` as a morphism of `Over (Spec ℂ)` objects, and the inclusion of the complex
points of the fibre `A_σ` over a complex point `σ` into the complex points of `A`. These are the
library copies of `G34PDBridge.totalProj` and `G34PDBridge.fibreIncl` (same bodies), used to state
the trivialization of the pulled-back family `B ×_{M(ℂ)} A(ℂ)` in
`Library/Families/RelativeTorusTrivialization.lean`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- The structure map of the total space `A` to `M`, on `Over.mk` objects.
Source: `RelativeAbelianScheme.total`. -/
abbrev relTorus_totalProj (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) :
    Over.mk (A.total.hom ≫ M.hom) ⟶ Over.mk M.hom :=
  Over.homMk A.total.hom rfl

example (M : Over (Spec (CommRingCat.of ℂ))) (A : RelativeAbelianScheme M.left) :
    (relTorus_totalProj M A).left = A.total.hom := rfl

/-- The inclusion of the complex points of the fibre `A_σ` into those of `A`.
Source: `b1_complexFiberPointMap` (Hartshorne, Algebraic Geometry, 1977, II.3.3, universal
property of the fibre product; citation not checked against the text). -/
def relTorus_fibreIncl (M : Over (Spec (CommRingCat.of ℂ))) (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (P : ComplexPoint (b1_complexFiber A σ).total) :
    ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) :=
  Over.homMk (b1_complexFiberPointMap A σ P).left
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ M.hom) (Over.w (b1_complexFiberPointMap A σ P))).trans (Over.w σ)))

example (M : Over (Spec (CommRingCat.of ℂ))) (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (P : ComplexPoint (b1_complexFiber A σ).total) :
    (relTorus_fibreIncl M A σ P).left = P.left ≫ pullback.fst A.total.hom σ.left := rfl

end HodgeLean.Foundations.Library.Families
