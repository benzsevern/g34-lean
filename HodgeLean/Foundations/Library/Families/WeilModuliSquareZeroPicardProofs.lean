module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
import all HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardRoot
import all HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardUnique

/-! # Proof inputs for tensor-square roots on a first-order thickening -/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicard

theorem exists_tensor_square_root_with_prescribed_lift_aux
    {X Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (P₀ : X.Modules) (hP₀ : Nonempty ((Scheme.Modules.pullback c).obj P ≅ P₀))
    (N : Y.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hN₀ : Nonempty ((Scheme.Modules.pullback c).obj N ≅ P₀ ⊗ P₀)) :
    ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧
      Nonempty ((Scheme.Modules.pullback c).obj M ≅ P₀) ∧
      Nonempty (M ⊗ M ≅ N) := by
  obtain ⟨eP⟩ := hP₀
  obtain ⟨eN⟩ := hN₀
  obtain ⟨M, hM, ⟨eM⟩, hMsq⟩ := WeilModuliSquareZeroPicardRoot.exists_corrected_lift
    f c hc P hP N hN (eN ≪≫ MonoidalCategory.tensorIso eP.symm eP.symm)
  exact ⟨M, hM, ⟨eM ≪≫ eP⟩, hMsq⟩

theorem iso_of_tensor_square_iso_of_square_zero_aux
    {X Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (hu : Function.Surjective (Units.map c.appTop.hom.toMonoidHom))
    (M M' : Y.Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h₀ : Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj M'))
    (hsq : Nonempty (M ⊗ M ≅ M' ⊗ M')) :
    Nonempty (M ≅ M') := by
  exact WeilModuliSquareZeroPicardUnique.compare_tensor_square_roots f c hc hu M M' hM hM' h₀ hsq

#print axioms exists_tensor_square_root_with_prescribed_lift_aux
#print axioms iso_of_tensor_square_iso_of_square_zero_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicard
