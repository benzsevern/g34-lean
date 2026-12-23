module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamily
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

open HodgeLean.Foundations.Curves.Picard.Families (ideal_pullback_id ideal_pullback_comp)

/-- The presheaf of `IsFixedHilbertFamily` for the supplied twists, with restriction by
pullback of the actual ideal. The classical fixed-polynomial interpretation applies
for projective `X` with twists given by powers of a chosen very ample line bundle.
Source: Stacks Project, Tag 0CZY, and `fixedHilbertFamily_comap`. -/
def fixedHilbertPresheaf (X : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules)
    (P : Polynomial ℚ) : (Over (Spec ↧ℂ))ᵒᵖ ⥤ Type where
  obj T := { I : (Product X T.unop).IdealSheafData // IsFixedHilbertFamily X T.unop twist P I }
  map f := TypeCat.ofHom fun D =>
    ⟨D.val.comap (productMap X f.unop), fixedHilbertFamily_comap f.unop D.property⟩
  map_id T := TypeCat.homEquiv.injective (funext fun D =>
    Subtype.ext (ideal_pullback_id X T.unop D.val))
  map_comp f g := TypeCat.homEquiv.injective (funext fun D =>
    Subtype.ext (ideal_pullback_comp X g.unop f.unop D.val))

example {X T U : Over (Spec ↧ℂ)} {twist : ℕ → X.left.Modules} {P : Polynomial ℚ}
    (f : U ⟶ T) (D : (fixedHilbertPresheaf X twist P).obj (Opposite.op T)) :
    ((fixedHilbertPresheaf X twist P).map f.op D).val =
      D.val.comap (productMap X f) :=
  rfl

end HodgeLean.Foundations.Library.Hilbert
