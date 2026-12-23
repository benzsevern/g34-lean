module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
public import HodgeLean.Foundations.Library.Families.AbelianDeformJointLiftDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishing
import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import HodgeLean.Foundations.Library.Families.AbelianDeformLine
import HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC5Fill
import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesIsoChecks
import HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCoordinatesChecks
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistLineSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalization
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionSquareZeroBaseChange
import HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle
import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Proof targets for translation coordinates of marked abelian lifts -/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

open AbelianDeformCohomology (CechPullback structureCech structureSections)
open AbelianDeformPolarisation (Lie tangentPoint TranslationCocycle)
open CerednikDrinfeld.QM (pushPt)

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

section WedgeSteps

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AbelianDeformLine (idealCech)
open AbelianDeformLineTwist (LiftCover line_lift_obstruction_twist)
open AbelianDeformMorphism (ComparisonMaps MorphismCover
  morphism_lift_obstruction_eq_zero_iff morphism_lift_obstruction_twist
  nonempty_morphismCover scheme_obstruction_natural_for_morphism)
open AbelianDeformTwistHandoff (TwistClosedFibre)
open BaseChange.ClosedImmersionSquareZeroBaseChange (isClosedImmersion_and_ker_mul_self_of_isPullback)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)
open scoped CategoryTheory.MonObj

private noncomputable def twistClosedFibre_of_endomorphism {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom) (j : X ⟶ X)
    {K L : X.left.OrderedAffineCover} (F : CechPullback j K L) (R : CechPullback (𝟙 X) K L)
    (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ j.left) :
    TwistClosedFibre (RingHom.id k) X.hom j.left K where
  fibre := X
  reduction := 𝟙 _
  square := by
    change IsPullback (𝟙 X.left) X.hom X.hom (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact IsPullback.id_horiz X.hom
  cover := K
  index := Equiv.refl _
  preimage := by intro i; simp
  group := G
  generator := j
  reduces := by simp
  refinement := L
  pullGenerator := F
  pullIdentity := R
  U := U
  U_on_refinement := hU
  D := D
  D_on_points := hD

private theorem isMonHom_of_pushPt_mul {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom) (j : X ⟶ X)
    (hj : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of k)) (p q : SchemeHomOver t X.hom),
      pushPt j.left (Over.w j) (G.mul t p q) =
        G.mul t (pushPt j.left (Over.w j) p) (pushPt j.left (Over.w j) q)) :
    letI := G.grpObjOverMk
    IsMonHom (Over.homMk j.left (Over.w j) : Over.mk X.hom ⟶ Over.mk X.hom) := by
  letI := G.grpObjOverMk
  let j₀ : Over.mk X.hom ⟶ Over.mk X.hom := Over.homMk j.left (Over.w j)
  change IsMonHom j₀
  have hmul (T : Over (Spec (CommRingCat.of k))) (p q : T ⟶ Over.mk X.hom) :
      (p * q) ≫ j₀ = (p ≫ j₀) * (q ≫ j₀) := by
    have hpush (a : T ⟶ Over.mk X.hom) :
        overHomEquivSchemeHomOver T X.hom (a ≫ j₀) =
          pushPt j.left (Over.w j) (overHomEquivSchemeHomOver T X.hom a) := Subtype.ext rfl
    apply (overHomEquivSchemeHomOver T X.hom).injective
    rw [hpush, G.overHomEquivSchemeHomOver_mul T, G.overHomEquivSchemeHomOver_mul T,
      hpush, hpush]
    exact hj T.hom _ _
  constructor
  · rw [MonObj.one_eq_one]
    have h := hmul _ (1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk X.hom) 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  · rw [MonObj.mul_eq_mul, hmul, MonObj.comp_mul, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd]

private theorem locIsoOnBase_spec_field_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (M N : X.Modules) :
    Polarisation.LocIsoOnBase f M N ↔ Nonempty (M ≅ N) := by
  refine ⟨ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field f, ?_⟩
  rintro ⟨e⟩ s
  exact ⟨⊤, Set.mem_univ s, ⟨(Scheme.Modules.pullback (f ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "E[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K

section SplitLift

variable {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
  [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}

private theorem exists_endomorphism_split_lift (j : X ⟶ X) (hj : j ≫ f = f)
    (x₀ : MarkedSmoothLift f (π[k, I])) (p : x₀.Y ⟶ X)
    (hp : IsPullback p x₀.g f (SquareZero.toBase k I)) (hr : x₀.reduction ≫ p = 𝟙 X) :
    ∃ j' : x₀.Y ⟶ x₀.Y, j' ≫ x₀.g = x₀.g ∧ j ≫ x₀.reduction = x₀.reduction ≫ j' := by
  have h : (p ≫ j) ≫ f = x₀.g ≫ SquareZero.toBase k I := by
    rw [Category.assoc, hj, hp.w]
  let j' := hp.lift (p ≫ j) x₀.g h
  have hjp : j' ≫ p = p ≫ j := hp.lift_fst _ _ _
  have hjg : j' ≫ x₀.g = x₀.g := hp.lift_snd _ _ _
  refine ⟨j', hjg, hp.hom_ext ?_ ?_⟩
  · calc
      (j ≫ x₀.reduction) ≫ p = j := by rw [Category.assoc, hr, Category.comp_id]
      _ = (x₀.reduction ≫ j') ≫ p := by
        rw [Category.assoc, hjp, ← Category.assoc, hr, Category.id_comp]
  · simp only [Category.assoc, hjg, x₀.pullback.w, reassoc_of% hj]

private theorem generator_extends_iff_comparison_eq [Smooth f] [IsSeparated f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (A : LiftAtlas (π[k, I]) f K) (e : A.Transitions) (he : e.IsCocycle)
    (x₀ : MarkedSmoothLift f (π[k, I])) (hx₀ : e.Realizes x₀) (p : x₀.Y ⟶ X)
    (hp : IsPullback p x₀.g f (SquareZero.toBase k I)) (hr : x₀.reduction ≫ p = 𝟙 X) :
    let hbase : j ≫ (f ≫ σ[π[k, I]]) = f ≫ σ[π[k, I]] :=
      (Category.assoc j f σ[π[k, I]]).symm.trans (congrArg (· ≫ σ[π[k, I]]) hj)
    let E := E[f; π[k, I]; K]
    ∃ (F : MorphismCover j K K) (T : ComparisonMaps j hbase (RingHom.ker (π[k, I])) F),
      ∀ (x : MarkedSmoothLift f (π[k, I])) (e' : A.Transitions) (z : E.cycles 1),
        e'.IsCocycle → e'.Realizes x → e.ChangesBy e' z →
        ((∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j ≫ x.reduction = x.reduction ≫ j') ↔
          (HomologicalComplex.homologyMap T.target 1).hom ((E.homologyπ 1).hom z) =
            (HomologicalComplex.homologyMap T.source 1).hom ((E.homologyπ 1).hom z)) := by
  intro hbase E
  let π := π[k, I]
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hI : RingHom.ker π * RingHom.ker π = ⊥ := by
    have hker : RingHom.ker π = TrivSqZeroExt.kerIdeal k I :=
      RingHom.ker_coe_toRingHom (TrivSqZeroExt.fstHom k k I)
    rw [hker, ← pow_two, TrivSqZeroExt.kerIdeal_sq]
  obtain ⟨F⟩ := nonempty_morphismCover j K K
  obtain ⟨v, hv, _, _⟩ := smooth_lift_obstruction_eq_zero_iff π hπ hI f A e
  obtain ⟨T, _, _, _, _, _⟩ :=
    scheme_obstruction_natural_for_morphism π hπ hI f f j hj F A A e e v v hv hv
  refine ⟨F, T, ?_⟩
  intro x e' z he' hx htwist
  obtain ⟨⟨a⟩, o₀, ho₀, hlift₀⟩ :=
    morphism_lift_obstruction_eq_zero_iff π hπ hI f f j hj F A A e e he he x₀ x₀ hx₀ hx₀
  obtain ⟨j₀, hj₀, hred₀⟩ := exists_endomorphism_split_lift j hj x₀ p hp hr
  have hzero := hlift₀.mpr ⟨⟨j₀, hj₀, hred₀.symm⟩⟩
  obtain ⟨w, hw⟩ := (ho₀ a).1
  obtain ⟨_, o, ho, hlift⟩ :=
    morphism_lift_obstruction_eq_zero_iff π hπ hI f f j hj F A A e' e' he' he' x x hx hx
  obtain ⟨w', hw', _, hchange⟩ :=
    morphism_lift_obstruction_twist π hπ hI f f j hj F A A he he a z z htwist htwist w hw T
  rw [(ho a).2 w' hw', (ho₀ a).2 w hw, hzero, zero_add] at hchange
  rw [← sub_eq_zero, ← hchange, hlift]
  exact ⟨fun ⟨j', hj', hr'⟩ => ⟨⟨j', hj', hr'.symm⟩⟩,
    fun ⟨J⟩ => ⟨J.hom, J.overBase, J.reduce.symm⟩⟩

private theorem line_extends_split_lift (x₀ : MarkedSmoothLift f (π[k, I])) (p : x₀.Y ⟶ X)
    (hr : x₀.reduction ≫ p = 𝟙 X) (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback p).obj M) ∧
      Nonempty ((Scheme.Modules.pullback x₀.reduction).obj ((Scheme.Modules.pullback p).obj M) ≅
        M) :=
  ⟨hM.pullback p, ⟨(Scheme.Modules.pullbackComp x₀.reduction p).app M ≪≫
    (Scheme.Modules.pullbackCongr hr).app M ≪≫ (Scheme.Modules.pullbackId X).app M⟩⟩

private theorem line_extends_iff_logDerivative_class_eq_zero [IsSeparated f]
    {K : X.OrderedAffineCover} (M : X.Modules) (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ M))
    (A : LiftAtlas (π[k, I]) f K) (e e' : A.Transitions)
    (x₀ x : MarkedSmoothLift f (π[k, I])) (hx₀ : e.Realizes x₀) (hx : e'.Realizes x)
    (p : x₀.Y ⟶ X) (hr : x₀.reduction ≫ p = 𝟙 X)
    (z : (E[f; π[k, I]; K]).cycles 1) (htwist : e.ChangesBy e' z) :
    ∃ (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
      (B' : LiftCover A x) (δ : (idealCech x.reduction B'.cover).cycles 2),
      B'.Realizes e' ∧ B'.RepresentsLogDerivative (fun s => hAff s) g z δ ∧
        ((∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
            Polarisation.LocIsoOnBase f ((Scheme.Modules.pullback x.reduction).obj M') M) ↔
          ((idealCech x.reduction B'.cover).homologyπ 2).hom δ = 0) := by
  let π := π[k, I]
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hI : RingHom.ker π * RingHom.ker π = ⊥ := by
    have hker : RingHom.ker π = TrivSqZeroExt.kerIdeal k I :=
      RingHom.ker_coe_toRingHom (TrivSqZeroExt.fstHom k k I)
    rw [hker, ← pow_two, TrivSqZeroExt.kerIdeal_sq]
  haveI : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have hAff {n : ℕ} (s : Fin (n + 1) → K.ι) : IsAffineOpen (inter K.U s) := by
    rw [inter_eq_iInf]
    exact IsAffineOpen.iInf fun a => K.isAffineOpen (s a)
  obtain ⟨B, hB⟩ := AbelianDeformRetwistInputs.exists_liftCover_of_realizes hπ hI A e x₀ hx₀
  obtain ⟨B', hB'⟩ := AbelianDeformRetwistInputs.exists_liftCover_of_realizes hπ hI A e' x hx
  have hGlue {V : K.ι → X.Opens} (h : V = K.U) : Nonempty (Scheme.Modules.glueOfCocycle
      ((congrArg (fun U : K.ι → X.Opens => Scheme.Modules.UnitCocycle U) h).mpr g) ≅ M) := by
    subst V
    exact hg
  let lineCriterion (y : MarkedSmoothLift f π) (D : LiftCover A y) :=
    let hReduction := isClosedImmersion_and_ker_mul_self_of_isPullback hπ hI y.pullback
    letI : IsClosedImmersion y.reduction := hReduction.1
    have hAffineSq (U : y.Y.affineOpens) :
        y.reduction.ker.ideal U * y.reduction.ker.ideal U = ⊥ := by
      simpa only [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_bot,
        Pi.mul_apply, Pi.bot_apply] using
        congrArg (fun J : y.Y.IdealSheafData => J.ideal U) hReduction.2
    have hPair (a b : K.ι) : IsAffineOpen (D.cover.U a ⊓ D.cover.U b) := by
      change IsAffineOpen (D.U a ⊓ D.U b)
      apply (SquareZeroThickeningAffine.isAffineOpen_iff_preimage_of_squareZero
        y.reduction hAffineSq _).mpr
      rw [Scheme.Hom.preimage_inf, D.preimage a, D.preimage b]
      exact (K.isAffineOpen a).inf (K.isAffineOpen b)
    AbelianDeformLine.line_lift_obstruction_eq_zero_iff y.reduction hReduction.2 D.cover hPair
      (D.lineCocycle g) M (hGlue (funext D.preimage))
  obtain ⟨⟨b⟩, hb⟩ := lineCriterion x₀ B
  obtain ⟨⟨b'⟩, hb'⟩ := lineCriterion x B'
  obtain ⟨w, hw, hwLift⟩ := hb b
  obtain ⟨w', hw', hw'Lift⟩ := hb' b'
  let N := Scheme.Modules.glueOfCocycle g
  have hN : Scheme.Modules.IsInvertible N := Scheme.Modules.isInvertible_glueOfCocycle K.iSup_eq_top g
  obtain ⟨hP, ⟨eP⟩⟩ := line_extends_split_lift x₀ p hr N hN
  obtain ⟨eM⟩ := hg
  have hzero := hwLift.mpr ⟨(Scheme.Modules.pullback p).obj N, hP, ⟨eP ≪≫ eM⟩⟩
  obtain ⟨_, δ, _, hδ, hchange⟩ :=
    line_lift_obstruction_twist π hπ hI f A @hAff e e' z htwist B B' hB hB' g b b' w w' hw hw'
  rw [hzero, map_zero, zero_add] at hchange
  refine ⟨@hAff, B', δ, hB', hδ, ?_⟩
  rw [← hchange, hw'Lift]
  exact ⟨fun ⟨M', hM', hloc⟩ => ⟨M', hM', (locIsoOnBase_spec_field_iff f _ _).mp hloc⟩,
    fun ⟨M', hM', hiso⟩ => ⟨M', hM', (locIsoOnBase_spec_field_iff f _ _).mpr hiso⟩⟩

#print axioms twistClosedFibre_of_endomorphism
#print axioms isMonHom_of_pushPt_mul
#print axioms locIsoOnBase_spec_field_iff
#print axioms exists_endomorphism_split_lift
#print axioms generator_extends_iff_comparison_eq
#print axioms line_extends_split_lift
#print axioms line_extends_iff_logDerivative_class_eq_zero

end SplitLift

example {k I : Type u} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup I] [Module k I]
    [Module.Finite k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
    (j : X ⟶ X) {K : X.left.OrderedAffineCover} (M : X.left.Modules)
    (g : Scheme.Modules.UnitCocycle K.U) (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ M))
    (A : LiftAtlas (π[k, I]) X.hom K) (e e' : A.Transitions)
    (x₀ x : MarkedSmoothLift X.hom (π[k, I])) (p : x₀.Y ⟶ X.left)
    (hp : IsPullback p x₀.g X.hom (SquareZero.toBase k I)) (hr : x₀.reduction ≫ p = 𝟙 X.left)
    (he : e.IsCocycle) (hx₀ : e.Realizes x₀) (he' : e'.IsCocycle) (hx : e'.Realizes x)
    (z : (E[X.hom; π[k, I]; K]).cycles 1) (htwist : e.ChangesBy e' z) :
    let f := X.hom
    let hbase : j.left ≫ (f ≫ σ[π[k, I]]) = f ≫ σ[π[k, I]] :=
      (Category.assoc j.left f σ[π[k, I]]).symm.trans (congrArg (· ≫ σ[π[k, I]]) (Over.w j))
    let E := E[f; π[k, I]; K]
    ∃ (F : MorphismCover j.left K K) (T : ComparisonMaps j.left hbase (RingHom.ker (π[k, I])) F)
      (B' : LiftCover A x) (δ : (idealCech x.reduction B'.cover).cycles 2),
      (((HomologicalComplex.homologyMap T.target 1).hom ((E.homologyπ 1).hom z) =
          (HomologicalComplex.homologyMap T.source 1).hom ((E.homologyπ 1).hom z)) ∧
        ((idealCech x.reduction B'.cover).homologyπ 2).hom δ = 0) ↔
      (∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j.left ≫ x.reduction = x.reduction ≫ j') ∧
        ∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
          Polarisation.LocIsoOnBase f ((Scheme.Modules.pullback x.reduction).obj M') M := by
  obtain ⟨F, T, hGenerator⟩ :=
    generator_extends_iff_comparison_eq j.left (Over.w j) A e he x₀ hx₀ p hp hr
  obtain ⟨_, B', δ, _, _, hLine⟩ :=
    line_extends_iff_logDerivative_class_eq_zero M g hg A e e' x₀ x hx₀ hx p hr z htwist
  exact ⟨F, T, B', δ, and_congr (hGenerator x e' z he' hx htwist).symm hLine.symm⟩

section WedgeCoordinates

open AbelianDeformCohomology (abelian_Cech_kunneth abelian_H2_eq_exteriorSquare_H1
  cechPullbackOfCharts cupComponent double exists_kunneth_addition_cover
  exists_orderedAffineCover_subordinate orderedAffineCover_chart_at)
open AbelianDeformIdealCechSteps (idealCech_homology_equiv_closedFibre_tensor)
open AbelianDeformJointLift (wedgeTwist)
open AbelianDeformLine (idealPresheaf)
open AbelianDeformPolarisation (epsilonSection)
open AbelianDeformTwistHandoff (GeneratorTwistCoordinates line_logDerivative_eq_wedgeTwist)
open AbelianDeformUnpolarized.AbelianDeformTwistNormalization
  (exists_generatorTwistCoordinates_translationNormalized)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (preimage_inter)

variable {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
  [Module kᵐᵒᵖ I] [IsCentralScalar k I]

local notation "J" => RingHom.ker (π[k, I])
local notation "fπ" => TrivSqZeroExt.fstHom k k I
local notation "ρ₀" => AlgHom.id k k
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "front" => Fin.castLE (Nat.succ_le_succ (Nat.le_add_right 1 1))
local notation "back" => fun i : Fin 2 => Fin.cast (Eq.symm (Nat.add_assoc 1 1 1)) (Fin.natAdd 1 i)
local notation "overBase[" j ";" f ";" hj "]" =>
  Eq.trans (Eq.symm (Category.assoc j f σ[π[k, I]])) (congrArg (· ≫ σ[π[k, I]]) hj)

private def splitCoefficientModule : Module k J :=
  Module.compHom _ (algebraMap k (TrivSqZeroExt k I))

attribute [local instance] splitCoefficientModule

private theorem splitCoefficient_small :
    J * RingHom.ker (((ρ₀).comp fπ).toRingHom) = ⊥ := by
  change J * J = ⊥
  have hker : J = TrivSqZeroExt.kerIdeal k I := RingHom.ker_coe_toRingHom fπ
  rw [hker, ← pow_two, TrivSqZeroExt.kerIdeal_sq]

/-- The translation normalization shared by the generator and line criteria. -/
private def IsTranslationNormalized {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (RingHom.id k) f j K)
    (twist : ((E[f; π[k, I]; K]).homology 1) ≃ₗ[ℤ]
      (((structureCech P.fibre P.cover).homology 1 ⊗[k] Lie P.fibre P.group) ⊗[k] J)) : Prop :=
  ∀ (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : J) (z : (E[f; π[k, I]; K]).cycles 1),
    (∀ (t : Fin 2 → P.cover.ι)
        (W : {W : X.Opens // W ≤ inter K.U (P.index ∘ t) ∧ IsAffineOpen W})
        (hW : P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U t)
        (h y : Γ(X, W.val)) (d : Γ(P.fibre.left, P.reduction ⁻¹ᵁ W.val))
        (hopen : pullback.fst P.fibre.hom (SquareZero.toBase k k) ⁻¹ᵁ
            (P.reduction ⁻¹ᵁ W.val) ≤
          P.group.mulRight (SquareZero.toBase k k)
            ⟨(tangentPoint P.fibre P.group v).val,
              (tangentPoint P.fibre P.group v).property.1⟩ ⁻¹ᵁ (P.reduction ⁻¹ᵁ W.val)),
        (let pv := tangentPoint P.fibre P.group v
          let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
          let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
          let U₀ := P.reduction ⁻¹ᵁ W.val
          (tr.appLE U₀ (proj ⁻¹ᵁ U₀) hopen).hom ((P.reduction.app W.val).hom h) =
            (proj.app U₀).hom ((P.reduction.app W.val).hom h) +
              epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
        (P.reduction.app W.val).hom y =
          (P.fibre.left.presheaf.map (homOfLE hW).op).hom
            ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x)) * d →
        letI := sectionAlg (f ≫ σ[π[k, I]]) W.val
        ((cechπ K.U (derivationPresheaf (f ≫ σ[π[k, I]]) J) 1 (P.index ∘ t)).hom
            (((E[f; π[k, I]; K]).iCycles 1).hom z)).val W h = y ⊗ₜ[TrivSqZeroExt k I] a) →
    twist (((E[f; π[k, I]; K]).homologyπ 1).hom z) =
      (((structureCech P.fibre P.cover).homologyπ 1).hom x ⊗ₜ[k] v) ⊗ₜ[k] a

set_option maxHeartbeats 400000 in
/-- The split generator criterion in translation-normalized tensor coordinates. -/
private theorem generator_extends_iff_twist_equation {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (RingHom.id k) f j K)
    (hMon : letI := P.group.grpObjOverMk
      IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
        Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom))
    (A : LiftAtlas (π[k, I]) f K) (e : A.Transitions) (he : e.IsCocycle)
    (x₀ : MarkedSmoothLift f (π[k, I])) (hx₀ : e.Realizes x₀) (p : x₀.Y ⟶ X)
    (hp : IsPullback p x₀.g f (SquareZero.toBase k I)) (hr : x₀.reduction ≫ p = 𝟙 X) :
    ∃ (F : MorphismCover j K K) (T : ComparisonMaps j overBase[j; f; hj] J F)
      (Q : GeneratorTwistCoordinates (π[k, I]) (RingHom.id k) f j hj T P),
      IsTranslationNormalized P Q.twist ∧
      ∀ (x : MarkedSmoothLift f (π[k, I])) (e' : A.Transitions)
        (z : (E[f; π[k, I]; K]).cycles 1),
        e'.IsCocycle → e'.Realizes x → e.ChangesBy e' z →
        let w := Q.twist (((E[f; π[k, I]; K]).homologyπ 1).hom z)
        (TensorProduct.map (TensorProduct.map P.U LinearMap.id) LinearMap.id w =
            TensorProduct.map (TensorProduct.map LinearMap.id P.D) LinearMap.id w) ↔
          ∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j ≫ x.reduction = x.reduction ≫ j' := by
  obtain ⟨F, T, hGenerator⟩ := generator_extends_iff_comparison_eq j hj A e he x₀ hx₀ p hp hr
  obtain ⟨Q, hQ⟩ := exists_generatorTwistCoordinates_translationNormalized fπ ρ₀
    TrivSqZeroExt.fst_surjective splitCoefficient_small f j hj F T P hMon
  refine ⟨F, T, Q, hQ, fun x e' z he' hx hz => ?_⟩
  refine Iff.trans ?_ (hGenerator x e' z he' hx hz).symm
  constructor
  · intro h
    apply Q.comparison.injective
    exact (Q.target_commutes z).trans (h.trans (Q.source_commutes z).symm)
  · intro h
    exact (Q.target_commutes z).symm.trans
      ((congrArg (fun v => Q.comparison v) h).trans (Q.source_commutes z))

variable (X : Over (Spec (CommRingCat.of k))) {K : X.left.OrderedAffineCover}
  {A : LiftAtlas (π[k, I]) X.hom K} {x : MarkedSmoothLift X.hom (π[k, I])}

/-- Tensor the inverse cup equivalence with the coefficient ideal. -/
private noncomputable def lineCoordinate (B : LiftCover A x)
    (Θ : (idealCech x.reduction B.cover).homology 2 ≃ₗ[ℤ]
      (structureCech X K).homology 2 ⊗[k] J)
    (cup : (⋀[k]^2 ((structureCech X K).homology 1)) ≃ₗ[k] (structureCech X K).homology 2) :
    (idealCech x.reduction B.cover).homology 2 ≃ₗ[ℤ]
      (⋀[k]^2 ((structureCech X K).homology 1)) ⊗[k] J :=
  Θ.trans ((TensorProduct.congr cup.symm (LinearEquiv.refl k J)).restrictScalars ℤ)

set_option maxHeartbeats 400000 in
/-- The degree-two ideal comparison sends lifted cup components to pure wedges. -/
private theorem exists_lineCoordinate [CharZero k] [Smooth X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (G : RelativeGroupLaw k X.hom) (hcomm : G.IsCommutative)
    (B : LiftCover A x)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s)) :
    ∃ line : (idealCech x.reduction B.cover).homology 2 ≃ₗ[ℤ]
        (⋀[k]^2 ((structureCech X K).homology 1)) ⊗[k] J,
      ∀ (v w : (structureCech X K).cycles 1) (a : J)
        (δ : (idealCech x.reduction B.cover).cycles 2)
        (l : ∀ s : Fin 3 → K.ι, Γ(x.Y, inter B.cover.U (Equiv.refl K.ι ∘ s)))
        (hle : ∀ s : Fin 3 → K.ι,
          inter K.U s ≤ (𝟙 X.left ≫ x.reduction) ⁻¹ᵁ inter B.cover.U (Equiv.refl K.ι ∘ s)),
        (∀ s, ((𝟙 X.left ≫ x.reduction).appLE (inter B.cover.U (Equiv.refl K.ι ∘ s))
            (inter K.U s) (hle s)).hom (l s) =
          cupComponent (X := X) (K := K) (a := 1) (b := 1) s
            ((cechπ K.U (structureSections X) 1 (s ∘ front)).hom
              (((structureCech X K).iCycles 1).hom v))
            ((cechπ K.U (structureSections X) 1 (s ∘ back)).hom
              (((structureCech X K).iCycles 1).hom w))) →
        (∀ s, ((cechπ B.cover.U (idealPresheaf x.reduction) 2 (Equiv.refl K.ι ∘ s)).hom
            (((idealCech x.reduction B.cover).iCycles 2).hom δ)).val =
          letI := sectionAlg x.g (inter B.cover.U (Equiv.refl K.ι ∘ s))
          l s * algebraMap (TrivSqZeroExt k I) Γ(x.Y, inter B.cover.U (Equiv.refl K.ι ∘ s))
            (a : TrivSqZeroExt k I)) →
        line (((idealCech x.reduction B.cover).homologyπ 2).hom δ) =
          exteriorPower.ιMulti k 2 ![((structureCech X K).homologyπ 1).hom v,
            ((structureCech X K).homologyπ 1).hom w] ⊗ₜ[k] a := by
  letI : GrpObj X := G.grpObjOverMk
  letI : IsCommMonObj X :=
    G.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t v w => hcomm t v w
  obtain ⟨P, h₁, h₂, hμ⟩ := exists_kunneth_addition_cover X K
  obtain ⟨D⟩ := abelian_Cech_kunneth X K P h₁ h₂
  choose mulChart hMulChart using hμ
  let m := cechPullbackOfCharts μ[X] K P mulChart hMulChart
  let d := double X
  obtain ⟨L, hL⟩ := exists_orderedAffineCover_subordinate K
    (fun ab : K.ι × K.ι => (𝟙 X : X ⟶ X).left ⁻¹ᵁ K.U ab.1 ⊓ d.left ⁻¹ᵁ K.U ab.2) (by
      intro y
      obtain ⟨a, ha⟩ := orderedAffineCover_chart_at K ((𝟙 X : X ⟶ X).left y)
      obtain ⟨b, hb⟩ := orderedAffineCover_chart_at K (d.left y)
      exact ⟨(a, b), TopologicalSpace.Opens.mem_inf.mpr ⟨ha, hb⟩⟩)
  choose chart hChart using hL
  obtain ⟨cup, hCup, -⟩ := abelian_H2_eq_exteriorSquare_H1 X K P L D m
    (cechPullbackOfCharts d K L (fun i => (chart i).2) fun i => (hChart i).trans inf_le_right)
    (cechPullbackOfCharts (𝟙 X) K L (fun i => (chart i).1) fun i => (hChart i).trans inf_le_left)
  have hSq : J * J = ⊥ := splitCoefficient_small
  obtain ⟨hClosed, hKer⟩ := isClosedImmersion_and_ker_mul_self_of_isPullback
    TrivSqZeroExt.fst_surjective hSq x.pullback
  letI : IsClosedImmersion x.reduction := hClosed
  have hAffineSq (V : x.Y.affineOpens) :
      x.reduction.ker.ideal V * x.reduction.ker.ideal V = ⊥ := by
    simpa only [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_bot,
      Pi.mul_apply, Pi.bot_apply] using
      congrArg (fun K : x.Y.IdealSheafData => K.ideal V) hKer
  have hAffLift {n : ℕ} (s : Fin (n + 1) → B.cover.ι) : IsAffineOpen (inter B.cover.U s) := by
    apply (SquareZeroThickeningAffine.isAffineOpen_iff_preimage_of_squareZero
      x.reduction hAffineSq _).mpr
    rw [preimage_inter, show (fun i => x.reduction ⁻¹ᵁ B.cover.U i) = K.U from funext B.preimage]
    exact hAff s
  have hId : IsPullback (𝟙 X.left) X.hom X.hom σ[(ρ₀ : k →ₐ[k] k).toRingHom] := by
    change IsPullback (𝟙 X.left) X.hom X.hom (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact IsPullback.id_horiz X.hom
  letI : Smooth x.g := x.smooth
  have hPreimage (i : K.ι) :
      K.U i = (𝟙 X.left ≫ x.reduction) ⁻¹ᵁ B.cover.U (Equiv.refl K.ι i) := by
    change K.U i = (𝟙 X.left ≫ x.reduction) ⁻¹ᵁ B.U i
    rw [Category.id_comp]
    exact (B.preimage i).symm
  obtain ⟨Θ, hΘ, -⟩ := idealCech_homology_equiv_closedFibre_tensor fπ ρ₀ splitCoefficient_small
    X.hom x.g x.reduction x.pullback X (𝟙 X.left) hId B.cover (fun s => hAffLift s)
    K (Equiv.refl _) hPreimage 2
  refine ⟨lineCoordinate X B Θ cup, ?_⟩
  intro v w a δ l hle hl hδ
  obtain ⟨c, hc, hclass⟩ := D.baseCup.represents v w
  have hImage := hΘ c δ a l (fun s => (hl s).trans (hc s).symm) hδ
  have hCupClass := hclass.trans (hCup _ _).1.symm
  change TensorProduct.congr cup.symm (LinearEquiv.refl k J)
    (Θ (((idealCech x.reduction B.cover).homologyπ 2).hom δ)) = _
  rw [hImage, hCupClass]
  let wedge := exteriorPower.ιMulti k 2 ![((structureCech X K).homologyπ 1).hom v,
    ((structureCech X K).homologyπ 1).hom w]
  change TensorProduct.congr cup.symm (LinearEquiv.refl k J) (cup wedge ⊗ₜ[k] a) = wedge ⊗ₜ[k] a
  simpa only [cup.symm_apply_apply, LinearEquiv.refl_apply] using
    TensorProduct.congr_tmul cup.symm (LinearEquiv.refl k J) (cup wedge) a

variable (G : RelativeGroupLaw k X.hom) (j : X ⟶ X)
  {L : X.left.OrderedAffineCover} (F : CechPullback j K L) (R : CechPullback (𝟙 X) K L)
  (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
  (hU : ∀ w, R.onH 1 (U w) = F.onH 1 w) (D : Lie X G →ₗ[k] Lie X G)
  (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ j.left)

local notation "P₀" => twistClosedFibre_of_endomorphism X G j F R U hU D hD

set_option maxHeartbeats 400000 in
/-- The line extends exactly when the wedge of the normalized twist vanishes. -/
private theorem line_extends_iff_wedgeTwist_eq_zero [CharZero k] [Smooth X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (hcomm : G.IsCommutative)
    (M : X.left.Modules) (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ M)) (C : TranslationCocycle X G g)
    (κ : Lie X G ≃ₗ[k] (structureCech X K).homology 1) (hκ : κ.toLinearMap = C.onH)
    {FC : MorphismCover j.left K K}
    {T : ComparisonMaps j.left overBase[j.left; X.hom; Over.w j] J FC}
    (Q : GeneratorTwistCoordinates (π[k, I]) (RingHom.id k) X.hom j.left (Over.w j) T P₀)
    (hQ : IsTranslationNormalized P₀ Q.twist)
    (e e' : A.Transitions) (x₀ : MarkedSmoothLift X.hom (π[k, I]))
    (hx₀ : e.Realizes x₀) (hx : e'.Realizes x) (p : x₀.Y ⟶ X.left)
    (hr : x₀.reduction ≫ p = 𝟙 X.left)
    (z : (E[X.hom; π[k, I]; K]).cycles 1) (hz : e.ChangesBy e' z) :
    wedgeTwist κ.toLinearMap (Q.twist (((E[X.hom; π[k, I]; K]).homologyπ 1).hom z)) = 0 ↔
      ∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
        Polarisation.LocIsoOnBase X.hom ((Scheme.Modules.pullback x.reduction).obj M') M := by
  obtain ⟨hAff, B, δ, _, hδ, hLine⟩ :=
    line_extends_iff_logDerivative_class_eq_zero M g hg A e e' x₀ x hx₀ hx p hr z hz
  obtain ⟨line, hline⟩ := exists_lineCoordinate X G hcomm B (fun s => hAff s)
  have hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g ≅
      (Scheme.Modules.pullback (P₀).reduction).obj (Scheme.Modules.glueOfCocycle g)) :=
    ⟨((Scheme.Modules.pullbackId X.left).app _).symm⟩
  have hIdentity := line_logDerivative_eq_wedgeTwist fπ ρ₀ TrivSqZeroExt.fst_surjective
    splitCoefficient_small X.hom j.left P₀ A (fun s => hAff s) B g g hg₀ C
    line.toLinearMap hline Q.twist (fun v w a ξ h => hQ v w a ξ
      (fun t W hW h' y d _ => h t W hW h' y d)) z δ hδ
  have hWedge : line (((idealCech x.reduction B.cover).homologyπ 2).hom δ) =
      wedgeTwist κ.toLinearMap (Q.twist (((E[X.hom; π[k, I]; K]).homologyπ 1).hom z)) := by
    rw [hκ]
    exact hIdentity
  rw [← hWedge]
  exact line.map_eq_zero_iff.trans hLine.symm

example [IsAlgClosed k] [CharZero k] [Module.Finite k I] [Smooth X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (hcomm : G.IsCommutative)
    (hj : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of k)) (p q : SchemeHomOver t X.hom),
      pushPt j.left (Over.w j) (G.mul t p q) =
        G.mul t (pushPt j.left (Over.w j) p) (pushPt j.left (Over.w j) q))
    (M : X.left.Modules) (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ M)) (C : TranslationCocycle X G g)
    (κ : Lie X G ≃ₗ[k] (structureCech X K).homology 1) (hκ : κ.toLinearMap = C.onH)
    (e e' : A.Transitions) (x₀ : MarkedSmoothLift X.hom (π[k, I])) (p : x₀.Y ⟶ X.left)
    (hp : IsPullback p x₀.g X.hom (SquareZero.toBase k I)) (hr : x₀.reduction ≫ p = 𝟙 X.left)
    (he : e.IsCocycle) (hx₀ : e.Realizes x₀) (he' : e'.IsCocycle) (hx : e'.Realizes x)
    (z : (E[X.hom; π[k, I]; K]).cycles 1) (hz : e.ChangesBy e' z) :
    ∃ twist : ((E[X.hom; π[k, I]; K]).homology 1) ≃ₗ[ℤ]
        (((structureCech X K).homology 1 ⊗[k] Lie X G) ⊗[k] J),
      let w := twist (((E[X.hom; π[k, I]; K]).homologyπ 1).hom z)
      ((TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id w =
          TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id w) ↔
        ∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j.left ≫ x.reduction = x.reduction ≫ j') ∧
      (wedgeTwist κ.toLinearMap w = 0 ↔
        ∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
          Polarisation.LocIsoOnBase X.hom ((Scheme.Modules.pullback x.reduction).obj M') M) := by
  obtain ⟨_, _, Q, hQ, hGenerator⟩ := generator_extends_iff_twist_equation j.left (Over.w j) P₀
    (isMonHom_of_pushPt_mul X G j hj) A e he x₀ hx₀ p hp hr
  exact ⟨Q.twist, hGenerator x e' z he' hx hz,
    line_extends_iff_wedgeTwist_eq_zero X G j F R U hU D hD hcomm M g hg C κ hκ Q hQ
      e e' x₀ hx₀ hx p hr z hz⟩

#print axioms splitCoefficientModule
#print axioms splitCoefficient_small
#print axioms IsTranslationNormalized
#print axioms generator_extends_iff_twist_equation
#print axioms lineCoordinate
#print axioms exists_lineCoordinate
#print axioms line_extends_iff_wedgeTwist_eq_zero

end WedgeCoordinates

set_option maxHeartbeats 400000 in
/-- Every class is realized by twisting the reference cocycle on its atlas. -/
private theorem classMap_surjective {R' R : Type u} [CommRing R'] [CommRing R]
    {π : R' →+* R} (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f] [IsSeparated f]
    {K : X.OrderedAffineCover} {A : LiftAtlas π f K} {e : A.Transitions} (he : e.IsCocycle)
    {H : Type u} [AddCommGroup H] (ξ : MarkedSmoothLift f π → H)
    (compare : H ≃+ (E[f; π; K]).homology 1)
    (hcocycle : ∀ x : MarkedSmoothLift f π,
      ∃ (e' : A.Transitions) (z : (E[f; π; K]).cycles 1), e'.Realizes x ∧ e.ChangesBy e' z ∧
        compare (ξ x) = ((E[f; π; K]).homologyπ 1).hom z) :
    Function.Surjective ξ := by
  intro t
  obtain ⟨z, e', x, hz, hchange, _, hx⟩ :=
    smooth_lift_twist_by_H1 π hπ hI f A e he (compare t)
  obtain ⟨e'', z', hx', hchange', hz'⟩ := hcocycle x
  have hclass := (homologyπ_eq_iff_realizes hπ hI hx z z' hchange hchange').mpr hx'
  exact ⟨x, compare.injective (hz'.trans (hclass.symm.trans hz))⟩

#print axioms classMap_surjective

set_option maxHeartbeats 400000 in
/-- Pull back a marked smooth lift along the base map induced by a coefficient map. -/
private theorem exists_markedSmoothLift_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (x : MarkedSmoothLift f π[k, I]) :
    ∃ (y : MarkedSmoothLift f π[k, J]) (c : y.Y ⟶ x.Y),
      IsPullback c y.g x.g (SquareZero.specMap k φ) ∧ y.reduction ≫ c = x.reduction := by
  let s := SquareZero.specMap k φ
  have hb : σ[π[k, J]] ≫ s = σ[π[k, I]] := SquareZero.basePoint_specMap k φ
  have hsq : x.reduction ≫ x.g = (f ≫ σ[π[k, J]]) ≫ s := by
    rw [Category.assoc, hb]
    exact x.pullback.w
  let c := pullback.fst x.g s
  let g := pullback.snd x.g s
  let r := pullback.lift x.reduction (f ≫ σ[π[k, J]]) hsq
  have hc : IsPullback c g x.g s := IsPullback.of_hasPullback x.g s
  have hr : r ≫ c = x.reduction := pullback.lift_fst _ _ _
  have hmark : IsPullback r f g σ[π[k, J]] := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) hc
    rw [hr, hb]
    exact x.pullback
  exact ⟨⟨pullback x.g s, g, r, hmark, MorphismProperty.of_isPullback (P := @Smooth) hc x.smooth⟩,
    c, hc, hr⟩

#print axioms exists_markedSmoothLift_baseChange

section CoefficientNaturality

open AbelianDeformInvariantDifferentials (IsTranslationDerivative
  translation_trivializes_derivationPresheaf_exp)
open AbelianDeformInvariantDifferentialsSupportAffine (isTranslationDerivative_unique)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (cechMapIso cechIsoOfComponents)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks
  (cechMapIso_hom_f_comp_π cechIsoOfComponents_hom_f_comp_π)
open AbelianDeformMarkedClassesC5Fill (muCech cyclesAddMap π_iCycles_cyclesAddMap)
open AbelianDeformPolarisation (epsilonSection)
open Opposite
open scoped MonoidalCategory

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "KI[" k "," I "]" => RingHom.ker (π[k, I])

attribute [local instance] splitCoefficientModule

/-- The kernel of the split projection consists of the elements `inr a`. -/
private def splitCoefficientEquiv {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] : I ≃ₗ[k] KI[k, I] where
  toFun a := ⟨TrivSqZeroExt.inr a, RingHom.mem_ker.mpr (TrivSqZeroExt.fst_inr k a)⟩
  invFun a := a.val.snd
  left_inv a := TrivSqZeroExt.snd_inr k a
  right_inv a := Subtype.ext (TrivSqZeroExt.ext (RingHom.mem_ker.mp a.property).symm rfl)
  map_add' a b := Subtype.ext (TrivSqZeroExt.inr_add k a b)
  map_smul' c a := by
    apply Subtype.ext
    change TrivSqZeroExt.inr (c • a) = algebraMap k (TrivSqZeroExt k I) c *
      TrivSqZeroExt.inr a
    rw [TrivSqZeroExt.inr_smul, Algebra.smul_def]

set_option maxHeartbeats 400000 in
/-- Pure tensors in translation coordinates have Čech representatives given by translation
derivatives on affine opens. -/
private theorem exists_translationClass_representatives {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (G : RelativeGroupLaw k X.hom) (K : X.left.OrderedAffineCover) :
    let C := derivationCech X.hom k K
    let S := structureCech X K
    ∃ e : C.homology 1 ≃ₗ[k] S.homology 1 ⊗[k] Lie X G,
      ∀ (z : S.cycles 1) (v : Lie X G), ∃ a : C.cycles 1,
        (C.homologyπ 1).hom a = e.symm ((S.homologyπ 1).hom z ⊗ₜ[k] v) ∧
        ∀ (s : Fin 2 → K.ι) (W : X.left.affineOpens) (hs : W.1 ≤ inter K.U s),
          ∃ δ : Γ(X.left, W.1) → Γ(X.left, W.1), IsTranslationDerivative X G v W.1 δ ∧
          ∀ h : Γ(X.left, W.1),
            letI := sectionAlg X.hom W.1
            TensorProduct.rid k Γ(X.left, W.1)
              (((cechπ K.U (derivationPresheaf X.hom k) 1 s).hom
                ((C.iCycles 1).hom a)).val ⟨W.1, hs, W.2⟩ h) =
              (X.left.presheaf.map (homOfLE hs).op).hom
                ((cechπ K.U (structureSections X) 1 s).hom ((S.iCycles 1).hom z)) * δ h := by
  intro C S
  obtain ⟨θ, hθ⟩ := translation_trivializes_derivationPresheaf_exp X G
  let P := structureSections X
  let D := derivationPresheaf X.hom k
  let M := MonoidalCategory.tensorRight (ModuleCat.of k (Lie X G))
  let S' := (M.mapHomologicalComplex (ComplexShape.up ℕ)).obj S
  let A := cechMapIso M K.U P
  let B := cechIsoOfComponents K.U K.U (P ⋙ M) D
    (fun _ s => θ.symm.app (op (inter K.U s)))
    (fun _ s i => θ.inv.naturality (Stacks.CategoryTheory.CechComplex.interMap K.U s
      i.succAbove).op)
  let α : S' ≅ C := A ≪≫ B
  haveI : PreservesFiniteColimits M :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight
      (ModuleCat.of k (Lie X G)))
  haveI : M.PreservesHomology := Functor.preservesHomologyOfExact M
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) 1
  let β : S'.homology 1 ≅ M.obj (S.homology 1) := (S.sc 1).mapHomologyIso M
  let cycleIso : S'.cycles 1 ≅ M.obj (S.cycles 1) := (S.sc 1).mapCyclesIso M
  let e : C.homology 1 ≃ₗ[k] S.homology 1 ⊗[k] Lie X G :=
    ((H.mapIso α).symm ≪≫ β).toLinearEquiv
  refine ⟨e, fun z v => ?_⟩
  let y : S'.cycles 1 := cycleIso.inv.hom (z ⊗ₜ[k] v)
  let a : C.cycles 1 := (HomologicalComplex.cyclesMap α.hom 1).hom y
  have hclass : β.inv.hom ((S.homologyπ 1).hom z ⊗ₜ[k] v) = (S'.homologyπ 1).hom y :=
    ConcreteCategory.congr_hom ((S.sc 1).π_comp_mapHomologyIso_inv M) (z ⊗ₜ[k] v)
  refine ⟨a, ?_, fun s W hs => ?_⟩
  · change (C.homologyπ 1).hom a =
      (H.map α.hom).hom (β.inv.hom ((S.homologyπ 1).hom z ⊗ₜ[k] v))
    rw [hclass]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality α.hom 1) y).symm
  · letI := sectionAlg X.hom W.1
    letI := sectionAlg X.hom (inter K.U s)
    let f₀ := (cechπ K.U P 1 s).hom ((S.iCycles 1).hom z)
    let f := (X.left.presheaf.map (homOfLE hs).op).hom f₀
    let d := (cechπ K.U D 1 s).hom ((C.iCycles 1).hom a)
    have hy : (S'.iCycles 1).hom y = (S.iCycles 1).hom z ⊗ₜ[k] v :=
      ConcreteCategory.congr_hom ((S.sc 1).mapCyclesIso_inv_comp_iCycles M) (z ⊗ₜ[k] v)
    have ha : (C.iCycles 1).hom a = (α.hom.f 1).hom ((S.iCycles 1).hom z ⊗ₜ[k] v) := by
      rw [← hy]
      exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i α.hom 1) y
    have hπ : α.hom.f 1 ≫ cechπ K.U D 1 s =
        M.map (cechπ K.U P 1 s) ≫ θ.inv.app (op (inter K.U s)) := by
      rw [show α.hom.f 1 = A.hom.f 1 ≫ B.hom.f 1 from rfl, Category.assoc,
        cechIsoOfComponents_hom_f_comp_π, ← Category.assoc, cechMapIso_hom_f_comp_π]
      rfl
    have hd : d = (θ.inv.app (op (inter K.U s))).hom (f₀ ⊗ₜ[k] v) := by
      change (cechπ K.U D 1 s).hom ((C.iCycles 1).hom a) = _
      rw [ha]
      exact ConcreteCategory.congr_hom hπ ((S.iCycles 1).hom z ⊗ₜ[k] v)
    have hres (h : Γ(X.left, W.1)) :
        ((D.map (homOfLE hs).op).hom d).val ⟨W.1, le_rfl, W.2⟩ h =
        ((θ.inv.app (op W.1)).hom (f ⊗ₜ[k] v)).val ⟨W.1, le_rfl, W.2⟩ h := by
      rw [hd]
      exact congrArg (fun b : D.obj (op W.1) => b.val ⟨W.1, le_rfl, W.2⟩ h)
        (ConcreteCategory.congr_hom (θ.inv.naturality (homOfLE hs).op)
          (f₀ ⊗ₜ[k] v)).symm
    obtain ⟨δ, hδ, heval⟩ := hθ v W f
    refine ⟨δ, hδ, fun h => ?_⟩
    change TensorProduct.rid k Γ(X.left, W.1)
      (((D.map (homOfLE hs).op).hom d).val ⟨W.1, le_rfl, W.2⟩ h) = f * δ h
    rw [hres]
    exact heval h

set_option maxHeartbeats 400000 in
/-- The normalized twist after the canonical comparison is a tensor map over every
coefficient space. -/
private theorem exists_normalized_twist_tensor {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (G : RelativeGroupLaw k X.hom) (j : X ⟶ X)
    {K L : X.left.OrderedAffineCover} (F : CechPullback j K L) (R : CechPullback (𝟙 X) K L)
    (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ j.left) :
    let H := (derivationCech X.hom k K).homology 1
    let V := (structureCech X K).homology 1 ⊗[k] Lie X G
    ∃ e : H ≃ₗ[k] V,
      ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
        (c : H ⊗[k] I ≃+ (E[X.hom; π[k, I]; K]).homology 1),
        IsIdealTensorComparison X.hom K I c →
        ∀ t : (E[X.hom; π[k, I]; K]).homology 1 ≃ₗ[ℤ] V ⊗[k] KI[k, I],
        IsTranslationNormalized (twistClosedFibre_of_endomorphism X G j F R U hU D hD) t →
        ∀ a : H ⊗[k] I,
          t (c a) = TensorProduct.map e.toLinearMap (splitCoefficientEquiv (k := k)).toLinearMap a := by
  classical
  intro H V
  obtain ⟨e, he⟩ := exists_translationClass_representatives X G K
  refine ⟨e, fun I _ _ _ _ c hc t ht a => ?_⟩
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b a =>
    obtain ⟨q, rfl⟩ := e.symm.surjective b
    rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    induction q using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul x v =>
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((structureCech X K).homologyπ 1)).mp inferInstance x
      obtain ⟨b, hb, hrep⟩ := he z v
      let b' := cyclesAddMap K.U (muCech X.hom a) (fun _ _ _ _ => rfl) b
      have hcoeff (s : Fin 2 → K.ι) (W : X.left.Opens) (hs : W ≤ inter K.U s)
          (hW : IsAffineOpen W) (h : Γ(X.left, W)) :
          ((cechπ K.U (derivationPresheaf (X.hom ≫ σ[π[k, I]]) KI[k, I]) 1 s).hom
            (((E[X.hom; π[k, I]; K]).iCycles 1).hom b')).val ⟨W, hs, hW⟩ h =
            idealTensorCoeff X.hom I a W
              (((cechπ K.U (derivationPresheaf X.hom k) 1 s).hom
                (((derivationCech X.hom k K).iCycles 1).hom b)).val ⟨W, hs, hW⟩ h) :=
        congrArg (fun d : derivationsOn (X.hom ≫ σ[π[k, I]]) KI[k, I] (inter K.U s) =>
          d.val ⟨W, hs, hW⟩ h)
          (π_iCycles_cyclesAddMap K.U (muCech X.hom a) (fun _ _ _ _ => rfl) b s)
      rw [← hb, hc b a b' hcoeff]
      refine ht z v (splitCoefficientEquiv a) b' (fun s W hW h y d hopen htranslation hsection => ?_)
      obtain ⟨δ, ⟨hopen', hδ⟩, hvalue⟩ := hrep s ⟨W.val, W.property.2⟩ W.property.1
      have hid (g : Γ(X.left, W.val)) : ((𝟙 X.left : X.left ⟶ X.left).app W.val).hom g = g := rfl
      let upd : Γ(X.left, W.val) → Γ(X.left, W.val) :=
        Function.update (β := fun _ => Γ(X.left, W.val)) δ h d
      have hup : upd h = d := Function.update_self (β := fun _ => Γ(X.left, W.val)) h d δ
      have hδ' : IsTranslationDerivative X G v W.val upd := by
        refine ⟨hopen', fun g => ?_⟩
        by_cases hg : g = h
        · subst g
          rw [hup]
          let t := SquareZero.toBase k k
          let proj := pullback.fst X.hom t
          let tr := G.mulRight t ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩
          have htr :
              (tr.appLE W.val (proj ⁻¹ᵁ W.val) hopen').hom
                  (((𝟙 X.left : X.left ⟶ X.left).app W.val).hom h) =
                (proj.app W.val).hom (((𝟙 X.left : X.left ⟶ X.left).app W.val).hom h) +
                  epsilonSection X (proj ⁻¹ᵁ W.val) * (proj.app W.val).hom d := htranslation
          rw [hid h] at htr
          exact htr
        · rw [show upd g = δ g from
            Function.update_of_ne (β := fun _ => Γ(X.left, W.val)) hg d δ]
          exact hδ g
      have hd : δ h = d := by
        have eq := isTranslationDerivative_unique X G v ⟨W.val, W.property.2⟩
          δ upd ⟨hopen', hδ⟩ hδ'
        exact (congrFun eq h).trans hup
      change ((𝟙 X.left : X.left ⟶ X.left).app W.val).hom y = _ at hsection
      have hv := hvalue h
      rw [hd] at hv
      refine (hcoeff
        ((twistClosedFibre_of_endomorphism X G j F R U hU D hD).index ∘ s)
        W.val W.property.1 W.property.2 h).trans ?_
      have hvalue' := hv.trans ((hid y).symm.trans hsection).symm
      letI := sectionAlg (X.hom ≫ σ[π[k, I]]) W.val
      change (letI := sectionAlg X.hom W.val; TensorProduct.rid k Γ(X.left, W.val) _) ⊗ₜ[TrivSqZeroExt k I]
        (splitCoefficientEquiv a) = y ⊗ₜ[TrivSqZeroExt k I] (splitCoefficientEquiv a)
      exact congrArg (fun f : Γ(X.left, W.val) => f ⊗ₜ[TrivSqZeroExt k I] (splitCoefficientEquiv a))
        hvalue'

/-- A split reference and the two comparisons used to normalize a marked lift class. -/
private structure SplitLiftClassCoordinates {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (K : X.OrderedAffineCover)
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (ξ : MarkedSmoothLift f π[k, I] → (derivationCech f k K).homology 1 ⊗[k] I) where
  atlas : LiftAtlas π[k, I] f K
  reference : atlas.Transitions
  splitLift : MarkedSmoothLift f π[k, I]
  projection : splitLift.Y ⟶ X
  pullback : IsPullback projection splitLift.g f (SquareZero.toBase k I)
  retraction : splitLift.reduction ≫ projection = 𝟙 X
  cocycle : reference.IsCocycle
  realizes : reference.Realizes splitLift
  compare : (derivationCech f k K).homology 1 ⊗[k] I ≃+ (E[f; π[k, I]; K]).homology 1
  canonical : (derivationCech f k K).homology 1 ⊗[k] I ≃+ (E[f; π[k, I]; K]).homology 1
  canonical_spec : IsIdealTensorComparison f K I canonical
  represents : ∀ x : MarkedSmoothLift f π[k, I],
    ∃ (e' : atlas.Transitions) (z : (E[f; π[k, I]; K]).cycles 1),
      e'.IsCocycle ∧ e'.Realizes x ∧ reference.ChangesBy e' z ∧
        compare (ξ x) = ((E[f; π[k, I]; K]).homologyπ 1).hom z

set_option maxHeartbeats 400000 in
/-- The normalized class coordinates commute with a linear map on coefficients. -/
private theorem twistCoordinates_natural
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    [Smooth f] [IsSeparated f] {K : X.OrderedAffineCover}
    {I J V : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]
    [AddCommGroup V] [Module k V]
    {ξI : MarkedSmoothLift f π[k, I] → (derivationCech f k K).homology 1 ⊗[k] I}
    {ξJ : MarkedSmoothLift f π[k, J] → (derivationCech f k K).homology 1 ⊗[k] J}
    (dI : SplitLiftClassCoordinates f K I ξI) (dJ : SplitLiftClassCoordinates f K J ξJ)
    (e : (derivationCech f k K).homology 1 ≃ₗ[k] V) (φ : I →ₗ[k] J)
    (hbase : ∀ (x : MarkedSmoothLift f π[k, I]) (y : MarkedSmoothLift f π[k, J]),
      (∃ c : y.Y ⟶ x.Y,
        IsPullback c y.g x.g (SquareZero.specMap k φ) ∧ y.reduction ≫ c = x.reduction) →
      ξJ y = TensorProduct.map LinearMap.id φ (ξI x))
    (a : (derivationCech f k K).homology 1 ⊗[k] I) :
    let ψI := (dI.compare.trans dI.canonical.symm).trans
      (TensorProduct.congr e (LinearEquiv.refl k I)).toAddEquiv
    let ψJ := (dJ.compare.trans dJ.canonical.symm).trans
      (TensorProduct.congr e (LinearEquiv.refl k J)).toAddEquiv
    ψJ (TensorProduct.map LinearMap.id φ a) = TensorProduct.map LinearMap.id φ (ψI a) := by
  intro ψI ψJ
  have hI := splitCoefficient_small (k := k) (I := I)
  have hJ := splitCoefficient_small (k := k) (I := J)
  have hsurj := classMap_surjective TrivSqZeroExt.fst_surjective hI dI.cocycle ξI
    dI.compare (fun x => by
      obtain ⟨e', z, _, hx, hz, hclass⟩ := dI.represents x
      exact ⟨e', z, hx, hz, hclass⟩)
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, c, hc, hcr⟩ := exists_markedSmoothLift_baseChange φ x
  obtain ⟨c₀, hc₀, hc₀r⟩ := exists_baseChange_of_split_markedSmoothLift φ
    dI.splitLift dI.projection dI.pullback dI.retraction
    dJ.splitLift dJ.projection dJ.pullback dJ.retraction
  obtain ⟨_, ⟨B⟩⟩ := exists_atlasBaseChange φ dI.atlas
  obtain ⟨r, z, _, hx, hz, hclass⟩ := dI.represents x
  obtain ⟨eJ, zJ, _, hy, hzJ, hclassJ⟩ := dJ.represents y
  obtain ⟨r', hr', hr'y, hr'B⟩ :=
    exists_realizes_baseChange B dI.realizes dJ.splitLift c₀ hc₀ hc₀r
  obtain ⟨e', he', hy', he'B⟩ := exists_realizes_baseChange B hx y c hc hcr
  obtain ⟨z', hz'⟩ := exists_changesBy_of_isCocycle TrivSqZeroExt.fst_surjective hJ hr' he'
  have hatlas := homologyπ_eq_of_realizes_two_atlases TrivSqZeroExt.fst_surjective hJ
    dJ.realizes hy hr'y hy' zJ z' hzJ hz'
  have hchange := homologyπ_baseChange B dI.canonical_spec dJ.canonical_spec hr'B he'B z z' hz hz'
  have hcoeff :
      dJ.canonical.symm (dJ.compare (ξJ y)) =
        TensorProduct.map LinearMap.id φ (dI.canonical.symm (dI.compare (ξI x))) := by
    rw [hclassJ, hatlas, hclass]
    exact hchange
  change TensorProduct.map e.toLinearMap LinearMap.id (dJ.canonical.symm
      (dJ.compare (TensorProduct.map LinearMap.id φ (ξI x)))) =
    TensorProduct.map LinearMap.id φ
      (TensorProduct.map e.toLinearMap LinearMap.id (dI.canonical.symm (dI.compare (ξI x))))
  rw [← hbase x y ⟨c, hc, hcr⟩, hcoeff]
  simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.comp_id, LinearMap.id_comp]

set_option maxHeartbeats 400000 in
/-- The inverse natural family is tensoring one linear equivalence with the coefficient space.
Source: Mac Lane, Categories for the Working Mathematician (2nd ed., 1998), §III.2,
as cited in `natural_class_map_eq_map_tensor` (citation not checked against the text). -/
private theorem exists_uniform_coordinates {k H V : Type u} [Field k]
    [AddCommGroup H] [Module k H] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ψ : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I], H ⊗[k] I ≃+ V ⊗[k] I)
    (hψ : ∀ (I J : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
      [Module.Finite k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
      (t : H ⊗[k] I),
      ψ J (TensorProduct.map LinearMap.id φ t) = TensorProduct.map LinearMap.id φ (ψ I t)) :
    ∃ e : H ≃ₗ[k] V,
      ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I] (t : H ⊗[k] I),
        ψ I t = TensorProduct.map e.toLinearMap LinearMap.id t := by
  have hn : ∀ (I J : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
      [Module.Finite k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
      (t : V ⊗[k] I),
      (ψ J).symm (TensorProduct.map LinearMap.id φ t) =
        TensorProduct.map LinearMap.id φ ((ψ I).symm t) := by
    intro I J _ _ _ _ _ _ _ _ _ _ φ t
    apply (ψ J).injective
    rw [AddEquiv.apply_symm_apply, hψ, AddEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := AbelianDeformTranslationCoordinatesChecks.natural_class_map_eq_map_tensor
    (fun I _ _ _ _ _ => (ψ I).symm) hn
  have heq (v : V) : σ v =
      TensorProduct.rid k H ((ψ k).symm ((TensorProduct.rid k V).symm v)) := by
    rw [hσ k, TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.rid_tmul, one_smul]
  have hbij : Function.Bijective σ := by
    rw [show (σ : V → H) = _ from funext heq]
    exact (TensorProduct.rid k H).bijective.comp
      ((ψ k).symm.bijective.comp (TensorProduct.rid k V).symm.bijective)
  let r := LinearEquiv.ofBijective σ hbij
  refine ⟨r.symm, fun I _ _ _ _ _ t => (ψ I).symm.injective ?_⟩
  rw [AddEquiv.symm_apply_apply, hσ I, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  change t = TensorProduct.map (r.toLinearMap.comp r.symm.toLinearMap)
    (LinearMap.id.comp LinearMap.id) t
  simp only [LinearEquiv.comp_symm, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]

#print axioms twistCoordinates_natural
#print axioms exists_uniform_coordinates

end CoefficientNaturality

end WedgeSteps

set_option maxHeartbeats 400000 in
theorem translation_trivializes_derivationPresheaf_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (G : RelativeGroupLaw k X.hom) :
    Nonempty (derivationPresheaf X.hom k ≅
      structureSections X ⋙ MonoidalCategory.tensorRight (ModuleCat.of k (Lie X G))) := by
  obtain ⟨θ, -⟩ := AbelianDeformInvariantDifferentials.translation_trivializes_derivationPresheaf_exp X G
  exact ⟨θ⟩

open AbelianDeformJointLift (wedgeTwist)
attribute [local instance] splitCoefficientModule

set_option maxHeartbeats 400000 in
theorem markedAbelianLift_generator_wedge_coordinates_aux
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (G : RelativeGroupLaw k X.hom) (hcomm : G.IsCommutative)
    (j : X ⟶ X)
    (hj : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of k)) (p q : SchemeHomOver t X.hom),
      pushPt j.left (Over.w j) (G.mul t p q) =
        G.mul t (pushPt j.left (Over.w j) p) (pushPt j.left (Over.w j) q))
    {K L : X.left.OrderedAffineCover} (F : CechPullback j K L) (R : CechPullback (𝟙 X) K L)
    (M : X.left.Modules) (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ M)) (C : TranslationCocycle X G g)
    (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ j.left)
    (κ : Lie X G ≃ₗ[k] (structureCech X K).homology 1) (hκ : κ.toLinearMap = C.onH)
    (ξ : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I],
      MarkedSmoothLift X.hom (π[k, I]) → (derivationCech X.hom k K).homology 1 ⊗[k] I)
    (hbase : ∀ (I J : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
      [Module.Finite k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
      (x : MarkedSmoothLift X.hom (π[k, I])) (y : MarkedSmoothLift X.hom (π[k, J])),
      (∃ c : y.Y ⟶ x.Y,
        IsPullback c y.g x.g (SquareZero.specMap k φ) ∧ y.reduction ≫ c = x.reduction) →
      ξ J y = TensorProduct.map LinearMap.id φ (ξ I x))
    (hcocycle : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I],
      let H := (derivationCech X.hom k K).homology 1
      let E := derivationCech (X.hom ≫ Spec.map (CommRingCat.ofHom (π[k, I])))
        (RingHom.ker (π[k, I])) K
      ∃ (A : LiftAtlas (π[k, I]) X.hom K) (e : A.Transitions)
        (x₀ : MarkedSmoothLift X.hom (π[k, I])) (p : x₀.Y ⟶ X.left)
        (compare : (H ⊗[k] I) ≃+ E.homology 1),
        IsPullback p x₀.g X.hom (SquareZero.toBase k I) ∧ x₀.reduction ≫ p = 𝟙 X.left ∧
        ξ I x₀ = 0 ∧ e.IsCocycle ∧ e.Realizes x₀ ∧
        ∀ x : MarkedSmoothLift X.hom (π[k, I]), ∃ (e' : A.Transitions) (z : E.cycles 1),
          e'.IsCocycle ∧ e'.Realizes x ∧ e.ChangesBy e' z ∧ compare (ξ I x) = (E.homologyπ 1).hom z) :
    let H := (derivationCech X.hom k K).homology 1
    let W := (structureCech X K).homology 1
    let T := Lie X G
    ∃ e : H ≃ₗ[k] W ⊗[k] T,
      ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I] (x : MarkedSmoothLift X.hom (π[k, I])),
        let z := TensorProduct.map e.toLinearMap LinearMap.id (ξ I x)
        ((TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z =
            TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z) ↔
          ∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j.left ≫ x.reduction = x.reduction ≫ j') ∧
        (AbelianDeformJointLift.wedgeTwist κ.toLinearMap z = 0 ↔
          ∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
            Polarisation.LocIsoOnBase X.hom ((Scheme.Modules.pullback x.reduction).obj M') M) := by
  classical
  intro H W T
  let V := W ⊗[k] T
  have hd : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I], Nonempty (SplitLiftClassCoordinates X.hom K I (ξ I)) := by
    intro I _ _ _ _ _
    obtain ⟨A, r, x₀, p, compare, hp, hpr, _, hr, hrx, hrep⟩ := hcocycle I
    obtain ⟨canonical, hcanonical⟩ := exists_isIdealTensorComparison X.hom K I
    exact ⟨⟨A, r, x₀, p, hp, hpr, hr, hrx, compare, canonical, hcanonical, hrep⟩⟩
  let d (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] : SplitLiftClassCoordinates X.hom K I (ξ I) :=
    Classical.choice (hd I)
  obtain ⟨e₀, he₀⟩ := exists_normalized_twist_tensor X G j F R U hU D hD
  let ψ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] : H ⊗[k] I ≃+ V ⊗[k] I :=
    ((d I).compare.trans (d I).canonical.symm).trans
      (TensorProduct.congr e₀ (LinearEquiv.refl k I)).toAddEquiv
  letI := AbelianDeformPolarisation.identityStalkAlgebra X G
  letI := AbelianDeformInvariantDifferentials.finiteDimensional_cotangentSpace_of_section
    X (G.one (𝟙 _)).val (G.one (𝟙 _)).2
  letI : Module.Finite k T := inferInstanceAs (Module.Finite k (Lie X G))
  letI : Module.Finite k W := Module.Finite.of_surjective κ.toLinearMap κ.surjective
  letI : Module.Finite k V := inferInstanceAs (Module.Finite k (W ⊗[k] T))
  obtain ⟨e, he⟩ := exists_uniform_coordinates ψ
    (fun I J _ _ _ _ _ _ _ _ _ _ φ a =>
      twistCoordinates_natural (d I) (d J) e₀ φ (hbase I J φ) a)
  refine ⟨e, fun I _ _ _ _ _ x => ?_⟩
  let w := TensorProduct.map e.toLinearMap LinearMap.id (ξ I x)
  let E := derivationCech (X.hom ≫ Spec.map (CommRingCat.ofHom π[k, I]))
    (RingHom.ker π[k, I]) K
  let data := d I
  obtain ⟨r', z, hr', hx, hz, hclass⟩ := data.represents x
  let P := twistClosedFibre_of_endomorphism X G j F R U hU D hD
  obtain ⟨_, _, Q, hQ, hGen⟩ := generator_extends_iff_twist_equation j.left (Over.w j) P
    (isMonHom_of_pushPt_mul X G j hj) data.atlas data.reference data.cocycle data.splitLift
    data.realizes data.projection data.pullback data.retraction
  let ι : I ≃ₗ[k] RingHom.ker π[k, I] := splitCoefficientEquiv
  let b := TensorProduct.congr (LinearEquiv.refl k V) ι
  have hTwist : Q.twist ((E.homologyπ 1).hom z) = b w := by
    rw [← hclass]
    have hnorm := he₀ I data.canonical data.canonical_spec Q.twist hQ
      (data.canonical.symm (data.compare (ξ I x)))
    rw [AddEquiv.apply_symm_apply] at hnorm
    refine hnorm.trans ?_
    change _ = TensorProduct.map LinearMap.id ι.toLinearMap w
    rw [show w = ψ I (ξ I x) from (he I (ξ I x)).symm]
    let a := data.canonical.symm (data.compare (ξ I x))
    change TensorProduct.map e₀.toLinearMap ι.toLinearMap a =
      TensorProduct.map LinearMap.id ι.toLinearMap (TensorProduct.map e₀.toLinearMap LinearMap.id a)
    have hcomp := TensorProduct.map_comp (LinearMap.id : V →ₗ[k] V) ι.toLinearMap
      e₀.toLinearMap (LinearMap.id : I →ₗ[k] I)
    simpa only [LinearMap.id_comp, LinearMap.comp_id, LinearMap.comp_apply] using
      DFunLike.congr_fun hcomp a
  have hmap {Y : Type u} [AddCommGroup Y] [Module k Y] (m : V →ₗ[k] Y) :
      TensorProduct.map m LinearMap.id (b w) =
        TensorProduct.congr (LinearEquiv.refl k Y) ι (TensorProduct.map m LinearMap.id w) := by
    change TensorProduct.map m LinearMap.id (TensorProduct.map LinearMap.id ι.toLinearMap w) =
      TensorProduct.map LinearMap.id ι.toLinearMap (TensorProduct.map m LinearMap.id w)
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
      LinearMap.comp_id, LinearMap.id_comp]
  have hGenerator := hGen x r' z hr' hx hz
  dsimp only at hGenerator
  rw [hTwist] at hGenerator
  have hLine := line_extends_iff_wedgeTwist_eq_zero X G j F R U hU D hD hcomm M g hg C κ hκ Q hQ
    data.reference r' data.splitLift data.realizes hx data.projection data.retraction z hz
  rw [hTwist] at hLine
  refine ⟨Iff.trans ?_ hGenerator, Iff.trans ?_ hLine⟩
  · let uMap : V →ₗ[k] V := TensorProduct.map U LinearMap.id
    let dMap : V →ₗ[k] V := TensorProduct.map LinearMap.id D
    change TensorProduct.map uMap LinearMap.id w = TensorProduct.map dMap LinearMap.id w ↔
      TensorProduct.map uMap LinearMap.id (b w) = TensorProduct.map dMap LinearMap.id (b w)
    constructor
    · intro heq
      exact (hmap uMap).trans ((congrArg b heq).trans (hmap dMap).symm)
    · intro heq
      exact b.injective ((hmap uMap).symm.trans (heq.trans (hmap dMap)))
  · change wedgeTwist κ.toLinearMap w = 0 ↔ wedgeTwist κ.toLinearMap (b w) = 0
    have hwedge :
        wedgeTwist κ.toLinearMap (b w) =
          TensorProduct.congr (LinearEquiv.refl k (⋀[k]^2 W)) ι (wedgeTwist κ.toLinearMap w) :=
      hmap _
    rw [hwedge, LinearEquiv.map_eq_zero_iff]

#print axioms translation_trivializes_derivationPresheaf_aux
#print axioms markedAbelianLift_generator_wedge_coordinates_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
