module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLine
public import HodgeLean.Foundations.Library.Families.AbelianDeformLineTensorProofs

/-!
# Pullback and tensor formula for the line obstruction class

Unit 6 compares the Čech class of a pullback tensored with a second line
with the pulled-back class plus the class of the second line.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

universe u

/-- For a line presented as a pullback tensored with a second line, its obstruction
class is the sum of the pulled-back obstruction and that of the second line.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem line_lift_obstruction_pullback_tensor
    {X Y X' Y' : Scheme.{u}} (i : X ⟶ Y) (i' : X' ⟶ Y') [IsClosedImmersion i']
    (hI' : i'.ker * i'.ker = ⊥) (f : Y' ⟶ Y) (f₀ : X' ⟶ X) (comm : i' ≫ f = f₀ ≫ i)
    (K : Y.OrderedAffineCover) (K' : Y'.OrderedAffineCover)
    (hAff' : ∀ a b, IsAffineOpen (K'.U a ⊓ K'.U b)) (F : IdealCechPullback i i' f K K')
    (g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a))
    (h p : Scheme.Modules.UnitCocycle (fun a => i' ⁻¹ᵁ K'.U a))
    (hTensor : Nonempty (Scheme.Modules.glueOfCocycle p ≅
      (Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g) ⊗
        Scheme.Modules.glueOfCocycle h))
    (e : LiftedTransitions i K g) (d : LiftedTransitions i' K' h) (t : LiftedTransitions i' K' p)
    (ze : (idealCech i K).cycles 2) (zd zt : (idealCech i' K').cycles 2)
    (he : e.RepresentsDefect ze) (hd : d.RepresentsDefect zd) (ht : t.RepresentsDefect zt) :
    ((idealCech i' K').homologyπ 2).hom zt =
      F.onH 2 (((idealCech i K).homologyπ 2).hom ze) +
        ((idealCech i' K').homologyπ 2).hom zd :=
  line_lift_obstruction_pullback_tensor_aux i i' hI' f f₀ comm K K' hAff' F g h p hTensor e d t ze zd zt he hd ht

#print axioms line_lift_obstruction_pullback_tensor

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
