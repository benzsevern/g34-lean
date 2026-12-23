module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGluingDescentProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedLiftProofs
import HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! Auxiliary statements for the Čech construction of smooth lifts. -/

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

theorem exists_liftAtlas_transitions_of_squareZero_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f] :
    ∃ (K : X.OrderedAffineCover) (A : LiftAtlas π f K), Nonempty A.Transitions := by
  classical
  obtain ⟨K, ⟨chart⟩⟩ := AbelianDeformAtlas.exists_finite_chartLifts π hπ hI f
  let A : LiftAtlas π f K := {
    chart := chart
    idealSections := fun i W h hW =>
      (AbelianDeformAtlas.nonempty_idealSections_of_affine_liftOpen (chart i) h hπ hI
        (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (chart i) h hπ hI hW)).some
  }
  exact ⟨K, A, AbelianDeformAtlas.nonempty_transitions_of_squareZero hπ hI A⟩

#print axioms exists_liftAtlas_transitions_of_squareZero_aux

section CocycleComparison

open Stacks.CategoryTheory.CechComplex

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable {π : R' →+* R} {K : X.OrderedAffineCover} {A : LiftAtlas π f K}

local notation "σ" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "C" => derivationCech (f ≫ σ) (RingHom.ker π) K
local notation "defectPresheaf" => derivationPresheaf (f ≫ σ) (RingHom.ker π)

private theorem exists_transition_adjustment
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (e e' : A.Transitions) :
    ∃ b : (C).X 1, ∀ (s : Fin 2 → K.ι) (W : X.Opens) (h : W ≤ inter K.U s)
      (hW : IsAffineOpen W) (hi : W ≤ K.U (s 0)) (hj : W ≤ K.U (s 1)),
      (e'.app (s 0) (s 1) W hi hj).hom =
        (Support.adjustedSectionIso hπ hI e hi hj hW (Support.cechComponent s h hW b)).hom := by
  have hDiff (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j)
      (hW : IsAffineOpen W) :
      ∃ D : derivationsAt (f ≫ σ) (RingHom.ker π) W, ∀ x : A.ring j hj,
        (A.idealSections i W hi hW).coeff (D (((A.chart j).reduce hj).hom x)) =
          (e'.app i j W hi hj).hom x - (e.app i j W hi hj).hom x := by
    letI := sectionAlg (f ≫ σ) W
    letI := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
    letI := sectionAlg (A.chart j).lift.g ((A.chart j).liftOpen ⟨W, hj⟩)
    let qi := Support.reductionAlgHom (A := A) hi
      (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW)
    let qj := Support.reductionAlgHom (A := A) hj
      (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart j) hj hπ hI hW)
    let M := A.idealSections j W hj hW
    let N := A.idealSections i W hi hW
    exact Support.exists_differenceDerivation (q := qj) (q' := qi) M.surj N.surj M.coeff N.coeff
      M.coeff_tmul N.coeff_tmul M.range_eq_ker N.range_eq_ker N.injective
      (Support.overlapAlgEquiv e' hi hj).toAlgHom (Support.overlapAlgEquiv e hi hj).toAlgHom
      (Support.transition_app_reduce e' hi hj) (Support.transition_app_reduce e hi hj)
  choose D hD using hDiff
  have hRes {i j : K.ι} {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i) (hj : W ≤ K.U j)
      (hV : IsAffineOpen V) (hW : IsAffineOpen W) (x : Γ(X, W)) :
      restrictIdealCoefficient (f ≫ σ) (RingHom.ker π) l (D i j W hi hj hW x) =
        D i j V (l.trans hi) (l.trans hj) hV (sectionRes (f ≫ σ) l x) := by
    obtain ⟨y, rfl⟩ := (A.idealSections j W hj hW).surj x
    apply (A.idealSections i V (l.trans hi) hV).injective
    have hr := congrArg (fun m : A.ring j hj ⟶ Γ(X, V) => m.hom y) (Support.chartReduce_res l hj)
    change ((A.chart j).reduce (l.trans hj)).hom ((A.res j l hj).hom y) =
      sectionRes (f ≫ σ) l (((A.chart j).reduce hj).hom y) at hr
    rw [← Support.res_idealCoefficient l hi hV hW, hD, ← hr, hD]
    simp only [map_sub, Support.transition_app_res]
  let d (s : Fin 2 → K.ι) : derivationsOn (f ≫ σ) (RingHom.ker π) (inter K.U s) :=
    ⟨fun W => D (s 0) (s 1) W
        (W.property.1.trans (leOfHom (interπ K.U s 0)))
        (W.property.1.trans (leOfHom (interπ K.U s 1))) W.property.2,
      fun V W l => hRes l _ _ V.property.2 W.property.2⟩
  refine ⟨(Support.cochainLift (n := 1) d).hom 1, fun s W h hW hi hj => ?_⟩
  rw [Support.cochainLift_component (n := 1) (f := f) (π := π) (K := K) d s h hW]
  apply CommRingCat.Hom.ext
  apply RingHom.ext
  intro x
  have hApp := Support.adjustedSectionIso_hom hπ hI e hi hj hW ((d s).val ⟨W, h, hW⟩) x
  exact ((sub_eq_iff_eq_add.mp (hD (s 0) (s 1) W hi hj hW x).symm).trans
    (add_comm _ _)).trans hApp.symm

private theorem defect_vanishes_of_cocycle
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (e e' : A.Transitions) (he' : e'.IsCocycle) (z : (C).cycles 2)
    (hz : e.RepresentsDefect z) : ((C).homologyπ 2).hom z = 0 := by
  obtain ⟨b, hb⟩ := exists_transition_adjustment hπ hI e e'
  have hComp (s : Fin 3 → K.ι) (W : X.Opens) (h : W ≤ inter K.U s)
      (hW : IsAffineOpen W) :
      Support.cechComponent s h hW (((C).iCycles 2).hom z) +
        Support.cechComponent s h hW (((C).d 1 2).hom b) = 0 := by
    letI := sectionAlg (f ≫ σ) W
    let hi := h.trans (leOfHom (interπ K.U s 0))
    let hj := h.trans (leOfHom (interπ K.U s 1))
    let hk := h.trans (leOfHom (interπ K.U s 2))
    have hij : W ≤ inter K.U (![s 0, s 1] : Fin 2 → K.ι) := by
      rw [inter_eq_inf]
      exact le_inf hi hj
    have hik : W ≤ inter K.U (![s 0, s 2] : Fin 2 → K.ι) := by
      rw [inter_eq_inf]
      exact le_inf hi hk
    have hjk : W ≤ inter K.U (![s 1, s 2] : Fin 2 → K.ι) := by
      rw [inter_eq_inf]
      exact le_inf hj hk
    apply Derivation.ext
    intro y
    obtain ⟨x, rfl⟩ := (A.idealSections (s 2) W hk hW).surj y
    have hd := Support.adjustedSectionIso_defect hπ hI e hi hj hk hW
      (Support.cechComponent ![s 0, s 1] hij hW b) (Support.cechComponent ![s 0, s 2] hik hW b)
      (Support.cechComponent ![s 1, s 2] hjk hW b) x
    dsimp only at hd
    have hc := congrArg (fun m : A.ring (s 2) hk ⟶ A.ring (s 0) hi => m.hom x)
      (he' (s 0) (s 1) (s 2) W hi hj hk)
    change (e'.app (s 0) (s 1) W hi hj).hom ((e'.app (s 1) (s 2) W hj hk).hom x) =
      (e'.app (s 0) (s 2) W hi hk).hom x at hc
    have hApp (i j : K.ι) (hi : W ≤ K.U i) (hj : W ≤ K.U j)
        (hij : W ≤ inter K.U (![i, j] : Fin 2 → K.ι)) (v : A.ring j hj) :
        (Support.adjustedSectionIso hπ hI e hi hj hW
          (Support.cechComponent ![i, j] hij hW b)).hom v = (e'.app i j W hi hj).hom v :=
      congrArg (fun m : A.ring j hj ⟶ A.ring i hi => m.hom v) (hb ![i, j] W hij hW hi hj).symm
    have h₁₂ := hApp (s 1) (s 2) hj hk hjk x
    have h₀₁ := hApp (s 0) (s 1) hi hj hij
      ((Support.adjustedSectionIso hπ hI e hj hk hW
        (Support.cechComponent ![s 1, s 2] hjk hW b)).hom x)
    have hcomp := h₀₁.trans
      (congrArg (fun v : A.ring (s 1) hj => (e'.app (s 0) (s 1) W hi hj).hom v) h₁₂)
    have hzero := (congrArg₂ (· - ·) hcomp (hApp (s 0) (s 2) hi hk hik x)).trans
      (sub_eq_zero.mpr hc)
    have hRep := hz s W h hW hi hj hk x
    change _ = (A.idealSections (s 0) W hi hW).coeff
      (Support.cechComponent s h hW (((C).iCycles 2).hom z) (((A.chart (s 2)).reduce hk).hom x)) at hRep
    apply (A.idealSections (s 0) W hi hW).injective
    rw [Derivation.add_apply, Derivation.zero_apply, map_add, map_zero, ← hRep,
      Support.cechComponent_d_one s h hW b hi hj hk]
    exact hd.symm.trans hzero
  let span (x : (C).X 2) : ModuleCat.of R' R' ⟶ (C).X 2 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ x)
  have hm : span (((C).iCycles 2).hom z) = span (((C).d 1 2).hom (-b)) := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext K.U defectPresheaf
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (Stacks.CategoryTheory.CechComplex.π K.U defectPresheaf 2 s).hom
        ((1 : R') • ((C).iCycles 2).hom z) =
      (Stacks.CategoryTheory.CechComplex.π K.U defectPresheaf 2 s).hom
        ((1 : R') • ((C).d 1 2).hom (-b))
    simp only [one_smul]
    apply Subtype.ext
    funext W
    change Support.cechComponent s W.property.1 W.property.2 (((C).iCycles 2).hom z) =
      Support.cechComponent s W.property.1 W.property.2 (((C).d 1 2).hom (-b))
    rw [map_neg, map_neg, eq_neg_iff_add_eq_zero]
    exact hComp s W W.property.1 W.property.2
  have hi := congrArg (fun m : ModuleCat.of R' R' ⟶ (C).X 2 => m.hom 1) hm
  change (1 : R') • ((C).iCycles 2).hom z = (1 : R') • ((C).d 1 2).hom (-b) at hi
  simp only [one_smul] at hi
  have hCycle : z = ((C).toCycles 1 2).hom (-b) := by
    apply (ModuleCat.mono_iff_injective ((C).iCycles 2)).mp inferInstance
    rw [← (C).toCycles_i 1 2] at hi
    exact hi
  rw [hCycle]
  change (((C).toCycles 1 2 ≫ (C).homologyπ 2).hom) (-b) = 0
  rw [(C).toCycles_comp_homologyπ 1 2]
  rfl

#print axioms exists_transition_adjustment
#print axioms defect_vanishes_of_cocycle

private theorem obstruction_eq_zero_iff_realized_cocycle [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (e : A.Transitions) :
    ∃ z : (C).cycles 2, e.RepresentsDefect z ∧
      (((C).homologyπ 2).hom z = 0 ↔
        ∃ (e' : A.Transitions) (L : MarkedSmoothLift f π), e'.IsCocycle ∧ e'.Realizes L) := by
  obtain ⟨z, hz⟩ := Support.exists_defect_cycle hπ hI e
  exact ⟨z, hz, Support.exists_realized_cocycle_of_vanishing_defect hπ hI e z hz,
    fun ⟨e', _, he', _⟩ => defect_vanishes_of_cocycle hπ hI e e' he' z hz⟩

#print axioms obstruction_eq_zero_iff_realized_cocycle

end CocycleComparison

theorem smooth_lift_obstruction_eq_zero_iff_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (e : A.Transitions) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∃ z : C.cycles 2, e.RepresentsDefect z ∧
      ((C.homologyπ 2).hom z = 0 ↔
        ∃ (e' : A.Transitions) (L : MarkedSmoothLift f π), e'.IsCocycle ∧ e'.Realizes L) ∧
      (Nonempty (MarkedSmoothLift f π) → (C.homologyπ 2).hom z = 0) := by
  dsimp only
  obtain ⟨z, hz, hrealizes⟩ := obstruction_eq_zero_iff_realized_cocycle hπ hI e
  refine ⟨z, hz, hrealizes, ?_⟩
  rintro ⟨L⟩
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  haveI : IsClosedImmersion L.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      L.pullback.flip inferInstance
  obtain ⟨e', hc, hr⟩ := Support.exists_realized_cocycle_of_affine_markedLift_opens A L hπ hI
    (fun i V hV => (SquareZeroThickeningAffine.isAffineOpen_iff_preimage_of_squareZero
      L.reduction (Support.markedLift_reduction_sq_zero L hπ hI) V).mpr
      (hV.symm ▸ K.isAffineOpen i))
  exact hrealizes.mpr ⟨e', L, hc, hr⟩

#print axioms smooth_lift_obstruction_eq_zero_iff_aux

theorem smooth_lift_twist_by_H1_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (e : A.Transitions) (he : e.IsCocycle)
    (ξ : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).homology 1) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∃ (z : C.cycles 1) (e' : A.Transitions) (Y : MarkedSmoothLift f π),
      (C.homologyπ 1).hom z = ξ ∧ e.ChangesBy e' z ∧ e'.IsCocycle ∧ e'.Realizes Y := by
  dsimp only
  let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance ξ
  obtain ⟨e', Y, hE, hCocycle, hY⟩ := Support.exists_realized_twisted_cocycle hπ hI e he z
  exact ⟨z, e', Y, hz, hE, hCocycle, hY⟩

#print axioms smooth_lift_twist_by_H1_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
