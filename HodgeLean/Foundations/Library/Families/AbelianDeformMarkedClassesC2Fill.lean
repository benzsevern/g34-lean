module

import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionSquareZeroBaseChange
import all HodgeLean.Foundations.Library.Families.AbelianDeformGluingDescentProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGluingProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedLiftProofs
import HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Affine descent and the degree-one change cycle on a fixed lift atlas. -/

open AlgebraicGeometry CategoryTheory
open Stacks.CategoryTheory.CechComplex

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.AbelianDeformMarkedClassesC2Fill

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}

private theorem realizes_on_atlas
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (A : LiftAtlas π f K) (L : MarkedSmoothLift f π) :
    ∃ e : A.Transitions, e.IsCocycle ∧ e.Realizes L := by
  obtain ⟨hClosed, hSquare⟩ :=
    BaseChange.ClosedImmersionSquareZeroBaseChange.isClosedImmersion_and_ker_mul_self_of_isPullback
      hπ hI L.pullback
  letI : IsClosedImmersion L.reduction := hClosed
  apply Support.exists_realized_cocycle_of_affine_markedLift_opens A L hπ hI
  intro i V hV
  refine (SquareZeroThickeningAffine.isAffineOpen_iff_preimage_of_squareZero
    L.reduction ?_ V).mpr (hV.symm ▸ K.isAffineOpen i)
  intro U
  simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_bot,
    Pi.bot_apply] using congrArg (fun J : L.Y.IdealSheafData => J.ideal U) hSquare

local notation "σ" => Spec.map (CommRingCat.ofHom π)
local notation "C" => derivationCech (f ≫ σ) (RingHom.ker π) K
local notation "P" => derivationPresheaf (f ≫ σ) (RingHom.ker π)

private theorem change_cycle
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {A : LiftAtlas π f K} {e e' : A.Transitions} (he : e.IsCocycle) (he' : e'.IsCocycle) :
    ∃ z : (C).cycles 1, e.ChangesBy e' z := by
  obtain ⟨b, hb⟩ := exists_transition_adjustment hπ hI e e'
  let span : ModuleCat.of R' R' ⟶ (C).X 1 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ b)
  -- Both triple-overlap defects vanish, so the adjustment has zero differential.
  have hClosed : span ≫ (C).d 1 2 = 0 := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext K.U P
    intro s
    rw [Limits.zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (Stacks.CategoryTheory.CechComplex.π K.U P 2 s).hom
      (((C).d 1 2).hom ((1 : R') • b)) = 0
    rw [one_smul]
    apply Subtype.ext
    funext W
    let h := W.property.1
    let hW := W.property.2
    let hi := h.trans (leOfHom (interπ K.U s 0))
    let hj := h.trans (leOfHom (interπ K.U s 1))
    let hk := h.trans (leOfHom (interπ K.U s 2))
    have hij : W.val ≤ inter K.U (![s 0, s 1] : Fin 2 → K.ι) := by
      rw [inter_eq_inf]
      exact le_inf hi hj
    have hik : W.val ≤ inter K.U (![s 0, s 2] : Fin 2 → K.ι) := by
      rw [inter_eq_inf]
      exact le_inf hi hk
    have hjk : W.val ≤ inter K.U (![s 1, s 2] : Fin 2 → K.ι) := by
      rw [inter_eq_inf]
      exact le_inf hj hk
    change Support.cechComponent s h hW (((C).d 1 2).hom b) = 0
    rw [Support.cechComponent_d_one s h hW b hi hj hk]
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ σ) W.val
    apply Derivation.ext
    intro y
    obtain ⟨x, rfl⟩ := (A.idealSections (s 2) W.val hk hW).surj y
    have hCocycle (t : A.Transitions) (ht : t.IsCocycle) :
        (t.app (s 0) (s 1) W.val hi hj).hom ((t.app (s 1) (s 2) W.val hj hk).hom x) =
          (t.app (s 0) (s 2) W.val hi hk).hom x :=
      congrArg (fun m : A.ring (s 2) hk ⟶ A.ring (s 0) hi => m.hom x)
        (ht (s 0) (s 1) (s 2) W.val hi hj hk)
    have hApp₀₁ : (e'.app (s 0) (s 1) W.val hi hj).hom =
        (Support.adjustedSectionIso hπ hI e hi hj hW
          (Support.cechComponent ![s 0, s 1] hij hW b)).hom :=
      hb ![s 0, s 1] W.val hij hW hi hj
    have hApp₀₂ : (e'.app (s 0) (s 2) W.val hi hk).hom =
        (Support.adjustedSectionIso hπ hI e hi hk hW
          (Support.cechComponent ![s 0, s 2] hik hW b)).hom :=
      hb ![s 0, s 2] W.val hik hW hi hk
    have hApp₁₂ : (e'.app (s 1) (s 2) W.val hj hk).hom =
        (Support.adjustedSectionIso hπ hI e hj hk hW
          (Support.cechComponent ![s 1, s 2] hjk hW b)).hom :=
      hb ![s 1, s 2] W.val hjk hW hj hk
    have hDefect := Support.adjustedSectionIso_defect hπ hI e hi hj hk hW
      (Support.cechComponent ![s 0, s 1] hij hW b) (Support.cechComponent ![s 0, s 2] hik hW b)
      (Support.cechComponent ![s 1, s 2] hjk hW b) x
    dsimp only at hDefect
    rw [← hApp₀₁, ← hApp₀₂, ← hApp₁₂, hCocycle e' he', hCocycle e he, sub_self,
      sub_self, zero_add] at hDefect
    apply (A.idealSections (s 0) W.val hi hW).injective
    rw [Derivation.zero_apply, map_zero]
    exact hDefect.symm
  let hNext : (ComplexShape.up ℕ).next 1 = 2 :=
    (ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk (α := ℕ) 1 2 rfl)
  let lift := (C).liftCycles span 2 hNext hClosed
  have hLift : ((C).iCycles 1).hom (lift.hom 1) = b :=
    (ConcreteCategory.congr_hom ((C).liftCycles_i span 2 hNext hClosed) (1 : R')).trans
      (LinearMap.toSpanSingleton_apply_one R' _ b)
  refine ⟨lift.hom 1, fun s W h hW hi hj x => ?_⟩
  change (e'.app (s 0) (s 1) W hi hj).hom x - (e.app (s 0) (s 1) W hi hj).hom x =
    (A.idealSections (s 0) W hi hW).coeff
      (Support.cechComponent s h hW (((C).iCycles 1).hom (lift.hom 1))
        (((A.chart (s 1)).reduce hj).hom x))
  rw [hLift, hb s W h hW hi hj, Support.adjustedSectionIso_hom, add_sub_cancel_left]

#print axioms realizes_on_atlas
#print axioms change_cycle

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.AbelianDeformMarkedClassesC2Fill
