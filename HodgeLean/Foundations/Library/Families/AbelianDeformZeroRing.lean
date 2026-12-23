module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The identity lift of a scheme over the zero ring, with its unit module. -/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformZeroRing

universe u

/-- Over the zero ring the identity on the thickened base is a smooth proper lift,
and its unit module lifts every module on the original scheme. -/
theorem zeroRing_smallLift {R' R : Type u} [CommRing R'] [CommRing R] [Subsingleton R]
    (π : R' →+* R) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) :
    let σ := Spec.map (CommRingCat.ofHom π)
    let Y := Spec (CommRingCat.of R')
    IsPullback (f ≫ σ) f (𝟙 Y) σ ∧ Smooth (𝟙 Y) ∧ IsProper (𝟙 Y) ∧
      ∀ M : X.Modules, ∃ N : Y.Modules, Scheme.Modules.IsInvertible N ∧
        Nonempty ((Scheme.Modules.pullback (f ≫ σ)).obj N ≅ M) := by
  dsimp only
  letI : IsEmpty (Spec (CommRingCat.of R)) :=
    PrimeSpectrum.isEmpty_iff_subsingleton.mpr inferInstance
  haveI : IsIso f := AlgebraicGeometry.isIso_of_isEmpty f
  refine ⟨IsPullback.of_vert_isIso ⟨Category.comp_id _⟩, inferInstance, inferInstance, ?_⟩
  intro M
  letI : IsEmpty X := Function.isEmpty f
  let Y := Spec (CommRingCat.of R')
  let N : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let P := (Scheme.Modules.pullback (f ≫ Spec.map (CommRingCat.ofHom π))).obj N
  let φ : P ⟶ M := 0
  let φSheaf : (⟨P.presheaf, P.isSheaf⟩ : TopCat.Sheaf Ab X) ⟶ ⟨M.presheaf, M.isSheaf⟩ :=
    ⟨(Scheme.Modules.toPresheaf X).map φ⟩
  haveI : IsIso φSheaf :=
    (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso φSheaf).2 (fun x ↦ isEmptyElim x)
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map φ) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab X) φSheaf
  haveI : IsIso φ := isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)
  exact ⟨N, Scheme.Modules.isInvertible_unit Y, ⟨asIso φ⟩⟩

#print axioms zeroRing_smallLift

end HodgeLean.Foundations.Library.Families.AbelianDeformZeroRing
