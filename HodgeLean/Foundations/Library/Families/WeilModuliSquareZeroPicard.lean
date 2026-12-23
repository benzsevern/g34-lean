module

public import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardProofs

/-! # Tensor-square roots on first-order thickenings over the complex numbers

Given a reference invertible lift, the first input prescribes both the reduction
and tensor square of a lift. The second input compares two lifts with the same
reduction and tensor square.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicard

/-- An invertible line on a square-zero thickening has a tensor-square root
with the prescribed reduction when that reduction already has an invertible lift.
Source: Stacks Project (2026), Lemma 37.4.1, Tag 0C6R (checked against source).
The defect of the reference lift belongs to the Picard kernel and comes from
the first cohomology of the square-zero ideal, where multiplication by two is surjective. -/
theorem exists_tensor_square_root_with_prescribed_lift
    {X Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (P₀ : X.Modules) (hP₀ : Nonempty ((Scheme.Modules.pullback c).obj P ≅ P₀))
    (N : Y.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hN₀ : Nonempty ((Scheme.Modules.pullback c).obj N ≅ P₀ ⊗ P₀)) :
    ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧
      Nonempty ((Scheme.Modules.pullback c).obj M ≅ P₀) ∧
      Nonempty (M ⊗ M ≅ N) :=
  exists_tensor_square_root_with_prescribed_lift_aux f c hc P hP P₀ hP₀ N hN hN₀

/-- Two invertible lines on a square-zero thickening with isomorphic reductions
and tensor squares are isomorphic when every global unit on the reduction lifts.
Source: Stacks Project (2026), Lemma 37.4.1, Tag 0C6R (checked against source).
Lifting units identifies the Picard kernel with the first cohomology of the
square-zero ideal, where multiplication by two is injective. -/
theorem iso_of_tensor_square_iso_of_square_zero
    {X Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (hu : Function.Surjective (Units.map c.appTop.hom.toMonoidHom))
    (M M' : Y.Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h₀ : Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj M'))
    (hsq : Nonempty (M ⊗ M ≅ M' ⊗ M')) :
    Nonempty (M ≅ M') :=
  iso_of_tensor_square_iso_of_square_zero_aux f c hc hu M M' hM hM' h₀ hsq

#print axioms exists_tensor_square_root_with_prescribed_lift
#print axioms iso_of_tensor_square_iso_of_square_zero

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicard
