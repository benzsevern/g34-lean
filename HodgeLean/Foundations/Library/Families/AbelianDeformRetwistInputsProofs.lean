module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionSquareZeroBaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_dual
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_pullback_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_of_iso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension
import Mathlib.AlgebraicGeometry.Group.Abelian
import HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCocycle
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
import all HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputsS1Proofs

/-! Proof of the one-step inputs to the Unit 10 matching retwist (S1–S13). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformTwistHandoff (TwistClosedFibre markedTwistMumfordThickening)
open AbelianDeformPolarisation (TranslationCocycle tangentPoint)
open AbelianDeformLine (IdealCechPullback)
open AbelianDeformMorphism (MarkedMorphism)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism onLeftFactor onRightFactor)
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

theorem exists_liftAtlas_transitions_lineCocycle_of_squareZero_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ (K : X.OrderedAffineCover) (A : LiftAtlas π f K) (g : Scheme.Modules.UnitCocycle K.U),
      Nonempty A.Transitions ∧ Nonempty (Scheme.Modules.glueOfCocycle g ≅ L) := by
  obtain ⟨K, A, hA, hframe⟩ := s1_exists_liftAtlas_transitions_frames π hπ hI f L hL
  obtain ⟨g, hg⟩ := s1_exists_unitCocycle_glue_iso K L hframe
  exact ⟨K, A, g, hA, hg⟩

open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interπ) in
theorem exists_liftCover_of_realizes_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (e : A.Transitions) (L : MarkedSmoothLift f π) (hL : e.Realizes L) :
    ∃ B : LiftCover A L, B.Realizes e := by
  obtain ⟨j, hj, hbase, hred, hcompat⟩ := hL
  -- `Spec π` is surjective (the kernel is nilpotent) and a closed immersion, so every
  -- reduction of a marked lift is bijective on points.
  have hsurj : Surjective σ[π] := by
    refine ⟨Set.range_eq_univ.1 ?_⟩
    change Set.range (PrimeSpectrum.comap π) = Set.univ
    rw [_root_.range_comap_of_surjective _ _ hπ, PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    refine mem_nilradical.2 ⟨2, ?_⟩
    have hxx : x * x ∈ RingHom.ker π * RingHom.ker π := Ideal.mul_mem_mul hx hx
    rw [hI, Ideal.mem_bot] at hxx
    rw [pow_two]
    exact hxx
  have hcl : IsClosedImmersion σ[π] :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π) hπ
  have hbij : ∀ {T : Scheme.{u}} {f' : T ⟶ Spec (CommRingCat.of R)}
      (M : MarkedSmoothLift f' π), Function.Bijective M.reduction := by
    intro T f' M
    have : Surjective M.reduction :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
        M.pullback.flip hsurj
    have : IsClosedImmersion M.reduction :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
        M.pullback.flip hcl
    exact ⟨M.reduction.isClosedEmbedding.injective, M.reduction.surjective⟩
  have hLb := hbij L
  have hC : ∀ i, Function.Bijective (A.chart i).lift.reduction := fun i => hbij (A.chart i).lift
  have hpt : ∀ i (z : (K.U i).toScheme),
      j i ((A.chart i).lift.reduction z) = L.reduction ((K.U i).ι z) := by
    intro i z
    have h := congrArg (fun φ : (K.U i).toScheme ⟶ L.Y => φ z) (hred i)
    simpa only [Scheme.Hom.comp_apply] using h
  let U : K.ι → L.Y.Opens := fun i => letI := hj i; (j i).opensRange
  have hmemU : ∀ i (y : L.Y), y ∈ U i ↔ ∃ x, j i x = y := fun _ _ => Iff.rfl
  have hpre : ∀ i, L.reduction ⁻¹ᵁ U i = K.U i := by
    intro i
    refine SetLike.ext fun x => ?_
    change L.reduction x ∈ U i ↔ x ∈ K.U i
    rw [hmemU]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := (hC i).2 y
      rw [hpt] at hy
      obtain rfl := hLb.1 hy
      exact z.2
    · intro hx
      exact ⟨_, hpt i (⟨x, hx⟩ : K.U i)⟩
  have hcov : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hLb.2 y
    have hx : x ∈ ⨆ i, K.U i := by
      rw [K.iSup_eq_top]
      exact TopologicalSpace.Opens.mem_top x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, (hmemU i _).2 ⟨_, hpt i (⟨x, hi⟩ : K.U i)⟩⟩
  have hmemInf : ∀ {T : Scheme.{u}} {n : ℕ} (V : Fin n → T.Opens) (y : T),
      y ∈ (⨅ a, V a) ↔ ∀ a, y ∈ V a := by
    intro T n V y
    show y ∈ ((⨅ a, V a : T.Opens) : Set T) ↔ _
    simp only [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter, SetLike.mem_coe]
  have hinter : ∀ {n : ℕ} (s : Fin n → K.ι) (x : X),
      L.reduction x ∈ inter U s ↔ x ∈ inter K.U s := by
    intro n s x
    rw [inter_eq_iInf, inter_eq_iInf, hmemInf, hmemInf]
    exact forall_congr' fun a => by simp only [← hpre (s a), Scheme.Hom.mem_preimage]
  have hip : ∀ {n : ℕ} (s : Fin n → K.ι) (a : Fin n),
      (A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩ =
        j (s a) ⁻¹ᵁ inter U s := by
    intro n s a
    refine SetLike.ext fun y => ?_
    obtain ⟨z, rfl⟩ := (hC (s a)).2 y
    change z ∈ (A.chart (s a)).lift.reduction ⁻¹ᵁ
        (A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩ ↔
      j (s a) ((A.chart (s a)).lift.reduction z) ∈ inter U s
    rw [(A.chart (s a)).liftOpen_reduce, hpt, hinter, Scheme.Hom.mem_preimage]
  have himg : ∀ {n : ℕ} (s : Fin n → K.ι) (a : Fin n),
      letI := hj (s a)
      j (s a) ''ᵁ (A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩ =
        inter U s := by
    intro n s a
    let := hj (s a)
    rw [hip s a, Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.2 (leOfHom (interπ U s a))
  let B : LiftCover A L :=
    { U := U
      affine := fun i => letI := hj i; haveI := (A.chart i).affine; isAffineOpen_opensRange (j i)
      covers := hcov
      preimage := hpre
      chart := j
      openChart := hj
      range_eq := fun _ => rfl
      overBase := hbase
      reduce := hred
      inter_preimage := hip }
  refine ⟨B, ?_⟩
  intro n s a b
  obtain ⟨h, hc⟩ := hcompat (s a) (s b) (inter K.U s) (leOfHom (interπ K.U s a))
    (leOfHom (interπ K.U s b))
  have key : ∀ (V : L.Y.Opens) (_ : V = inter U s)
      (p₁ : (A.chart (s b)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s b)⟩ ≤ j (s b) ⁻¹ᵁ V)
      (p₂ : (A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩ ≤ j (s a) ⁻¹ᵁ V),
      (j (s b)).appLE V _ p₁ ≫ (e.app (s a) (s b) (inter K.U s) (leOfHom (interπ K.U s a))
          (leOfHom (interπ K.U s b))).hom = (j (s a)).appLE V _ p₂ →
        B.sections s b ≫ (e.app (s a) (s b) (inter K.U s) (leOfHom (interπ K.U s a))
          (leOfHom (interπ K.U s b))).hom = B.sections s a := by
    rintro V rfl p₁ p₂ hV
    exact hV
  exact key _ (himg s a) _ _ hc

/-- A unit cocycle reindexed along a map of chart indices, on a cover whose opens are the
reindexed ones, glues to the same module: the glued frames of the original cocycle are frames
with the reindexed transition units. -/
private theorem exists_reindex_glueOfCocycle_iso {Y : Scheme.{0}} {I J : Type} (e : I → J)
    {W : I → Y.Opens} {V : J → Y.Opens} (hW : ⨆ i, W i = ⊤)
    (c : Scheme.Modules.UnitCocycle V) (hWV : ∀ i, W i = V (e i)) :
    ∃ c' : Scheme.Modules.UnitCocycle W,
      Nonempty (Scheme.Modules.glueOfCocycle c' ≅ Scheme.Modules.glueOfCocycle c) := by
  obtain rfl : W = fun i ↦ V (e i) := funext hWV
  let c' : Scheme.Modules.UnitCocycle (fun i ↦ V (e i)) :=
    { u := fun i j ↦ c.u (e i) (e j)
      refl := fun i ↦ c.refl (e i)
      cocycle := fun i j k ↦ c.cocycle (e i) (e j) (e k) }
  obtain ⟨φ, -⟩ := Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame hW c'
    (M := Scheme.Modules.glueOfCocycle c) (fun i ↦ Scheme.Modules.glueFrame c (e i))
    (fun i ↦ Scheme.Modules.isFrameOn_glueFrame c (e i))
    (fun i j ↦ Scheme.Modules.map_glueFrame_eq_smul c (e i) (e j))
  exact ⟨c', ⟨φ.symm⟩⟩

theorem exists_translationCocycle_aux
    {R : Type} [CommRing R] {ρ : R →+* ℂ}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (g : Scheme.Modules.UnitCocycle K.U) :
    ∃ g₀ : Scheme.Modules.UnitCocycle P.cover.U,
      Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
        (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)) ∧
      Nonempty (TranslationCocycle P.fibre P.group g₀) := by
  obtain ⟨Φ, -⟩ :=
    Scheme.Modules.exists_pullback_glueOfCocycle_iso P.reduction K.iSup_eq_top g
  obtain ⟨g₀, ⟨ψ⟩⟩ := exists_reindex_glueOfCocycle_iso (⇑P.index)
    (V := fun a ↦ P.reduction ⁻¹ᵁ K.U a) P.cover.iSup_eq_top (g.comap P.reduction) P.preimage
  exact ⟨g₀, ⟨ψ ≪≫ Φ.symm⟩,
    AbelianDeformPolarisation.nonempty_translationCocycle P.fibre P.group g₀⟩

/-- The group-law product of two points is the addition morphism on their pair. -/
private theorem mul_val_eq_lift_addMor {S : Type u} [CommRing S] {A Y : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (s : Y ⟶ Spec (CommRingCat.of S)) (x y : Y ⟶ A) (hx : x ≫ f = s) (hy : y ≫ f = s) :
    (L.mul s ⟨x, hx⟩ ⟨y, hy⟩).1 =
      pullback.lift x y (hx.trans hy.symm) ≫ Polarisation.addMor f L := by
  have hψ : pullback.lift x y (hx.trans hy.symm) ≫ (pullback.fst f f ≫ f) = s := by
    rw [← Category.assoc, pullback.lift_fst]; exact hx
  have nat := L.mul_natural (pullback.fst f f ≫ f) s (pullback.lift x y (hx.trans hy.symm)) hψ
    ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
  have hP : schemeHomOverComp (pullback.lift x y (hx.trans hy.symm)) hψ
      ⟨pullback.fst f f, rfl⟩ = ⟨x, hx⟩ :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hQ : schemeHomOverComp (pullback.lift x y (hx.trans hy.symm)) hψ
      ⟨pullback.snd f f, pullback.condition.symm⟩ = ⟨y, hy⟩ :=
    Subtype.ext (pullback.lift_snd _ _ _)
  rw [hP, hQ] at nat
  exact (congrArg Subtype.val nat).symm

open MonoidalCategory in
/-- S8a step: on a group-law-compatible base change square, the Mumford bundle of the pulled-back
invertible module is the pullback of the Mumford bundle along the induced map of fibre products. -/
private theorem nonempty_mumfordBundle_baseChange_iso
    {S S' : Type} [CommRing S] [CommRing S']
    (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (G : RelativeGroupLaw S f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    {Y : Scheme.{0}} {g : Y ⟶ Spec (CommRingCat.of S')} (H : RelativeGroupLaw S' g)
    (r : Y ⟶ X) (w : g ≫ b = r ≫ f)
    (hadd : pullback.map g g f f r r b w w ≫ Polarisation.addMor f G =
      Polarisation.addMor g H ≫ r) :
    Nonempty (Polarisation.mumfordBundle g H ((Scheme.Modules.pullback r).obj L) ≅
      (Scheme.Modules.pullback (pullback.map g g f f r r b w w)).obj
        (Polarisation.mumfordBundle f G L)) := by
  set r₂ := pullback.map g g f f r r b w w with hr₂
  have h₁ : r₂ ≫ pullback.fst f f = pullback.fst g g ≫ r := pullback.lift_fst _ _ _
  have h₂ : r₂ ≫ pullback.snd f f = pullback.snd g g ≫ r := pullback.lift_snd _ _ _
  obtain ⟨d⟩ := hL.pullback_dual r
  let J₁ : (Scheme.Modules.pullback (Polarisation.addMor g H)).obj
        ((Scheme.Modules.pullback r).obj L) ≅
      (Scheme.Modules.pullback r₂).obj
        ((Scheme.Modules.pullback (Polarisation.addMor f G)).obj L) :=
    (Scheme.Modules.pullbackComp (Polarisation.addMor g H) r).app L ≪≫
      (Scheme.Modules.pullbackCongr hadd.symm).app L ≪≫
        ((Scheme.Modules.pullbackComp r₂ (Polarisation.addMor f G)).app L).symm
  let J₂ : (Scheme.Modules.pullback (pullback.fst g g)).obj
        (Scheme.Modules.dual ((Scheme.Modules.pullback r).obj L)) ≅
      (Scheme.Modules.pullback r₂).obj
        ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual L)) :=
    (Scheme.Modules.pullback (pullback.fst g g)).mapIso d.symm ≪≫
      (Scheme.Modules.pullbackComp (pullback.fst g g) r).app (Scheme.Modules.dual L) ≪≫
        (Scheme.Modules.pullbackCongr h₁.symm).app (Scheme.Modules.dual L) ≪≫
          ((Scheme.Modules.pullbackComp r₂ (pullback.fst f f)).app (Scheme.Modules.dual L)).symm
  let J₃ : (Scheme.Modules.pullback (pullback.snd g g)).obj
        (Scheme.Modules.dual ((Scheme.Modules.pullback r).obj L)) ≅
      (Scheme.Modules.pullback r₂).obj
        ((Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual L)) :=
    (Scheme.Modules.pullback (pullback.snd g g)).mapIso d.symm ≪≫
      (Scheme.Modules.pullbackComp (pullback.snd g g) r).app (Scheme.Modules.dual L) ≪≫
        (Scheme.Modules.pullbackCongr h₂.symm).app (Scheme.Modules.dual L) ≪≫
          ((Scheme.Modules.pullbackComp r₂ (pullback.snd f f)).app (Scheme.Modules.dual L)).symm
  exact ⟨(J₁ ⊗ᵢ (J₂ ⊗ᵢ J₃)) ≪≫
    (whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso r₂ _ _)).symm ≪≫
      (Scheme.Modules.pullbackTensorObjIso r₂ _ _).symm⟩

open MonoidalCategory in
/-- S8b step: for a commutative law the Mumford bundle is invariant under the swap of the two
factors. -/
private theorem nonempty_pullback_swap_mumfordBundle_iso
    {S : Type} [CommRing S] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (G : RelativeGroupLaw S f) (hcomm : G.IsCommutative) (L : X.Modules) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm)).obj
          (Polarisation.mumfordBundle f G L) ≅ Polarisation.mumfordBundle f G L) := by
  set τ := pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm with hτ
  have h₁ : τ ≫ pullback.fst f f = pullback.snd f f := pullback.lift_fst _ _ _
  have h₂ : τ ≫ pullback.snd f f = pullback.fst f f := pullback.lift_snd _ _ _
  have hψ : τ ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by
    rw [← Category.assoc, h₁]; exact pullback.condition.symm
  have hadd : τ ≫ Polarisation.addMor f G = Polarisation.addMor f G := by
    have nat := congrArg Subtype.val (G.mul_natural (pullback.fst f f ≫ f)
      (pullback.fst f f ≫ f) τ hψ ⟨pullback.fst f f, rfl⟩
      ⟨pullback.snd f f, pullback.condition.symm⟩)
    have e₁ : schemeHomOverComp τ hψ ⟨pullback.fst f f, rfl⟩ =
        ⟨pullback.snd f f, pullback.condition.symm⟩ := Subtype.ext h₁
    have e₂ : schemeHomOverComp τ hψ ⟨pullback.snd f f, pullback.condition.symm⟩ =
        ⟨pullback.fst f f, rfl⟩ := Subtype.ext h₂
    rw [e₁, e₂, hcomm.mul_comm (pullback.fst f f ≫ f) ⟨pullback.snd f f, pullback.condition.symm⟩
      ⟨pullback.fst f f, rfl⟩] at nat
    exact nat
  let K₁ : (Scheme.Modules.pullback τ).obj
        ((Scheme.Modules.pullback (Polarisation.addMor f G)).obj L) ≅
      (Scheme.Modules.pullback (Polarisation.addMor f G)).obj L :=
    (Scheme.Modules.pullbackComp τ (Polarisation.addMor f G)).app L ≪≫
      (Scheme.Modules.pullbackCongr hadd).app L
  let K₂ : (Scheme.Modules.pullback τ).obj
        ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual L)) ≅
      (Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual L) :=
    (Scheme.Modules.pullbackComp τ (pullback.fst f f)).app (Scheme.Modules.dual L) ≪≫
      (Scheme.Modules.pullbackCongr h₁).app (Scheme.Modules.dual L)
  let K₃ : (Scheme.Modules.pullback τ).obj
        ((Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual L)) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual L) :=
    (Scheme.Modules.pullbackComp τ (pullback.snd f f)).app (Scheme.Modules.dual L) ≪≫
      (Scheme.Modules.pullbackCongr h₂).app (Scheme.Modules.dual L)
  exact ⟨Scheme.Modules.pullbackTensorObjIso τ _ _ ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso τ _ _) ≪≫ (K₁ ⊗ᵢ (K₂ ⊗ᵢ K₃)) ≪≫
      whiskerLeftIso _ (β_ _ _)⟩

/-- A local isomorphism over the base pulls back to a global one along a morphism that lies over
one point of the spectrum of a field. -/
private theorem nonempty_pullback_iso_of_locIsoOnBase_of_field
    {S K : Type} [CommRing S] [Field K] {Z Y : Scheme.{0}} {g : Z ⟶ Spec (CommRingCat.of S)}
    {M M' : Z.Modules} (hM : Polarisation.LocIsoOnBase g M M')
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S)) (h : Y ⟶ Z)
    (q : Y ⟶ Spec (CommRingCat.of K)) (hq : h ≫ g = q ≫ b) :
    Nonempty ((Scheme.Modules.pullback h).obj M ≅ (Scheme.Modules.pullback h).obj M') := by
  have : Unique (Spec (CommRingCat.of K)) := inferInstanceAs (Unique (PrimeSpectrum K))
  obtain ⟨U, hU, ⟨e⟩⟩ := hM (b default)
  have hrange : Set.range h ⊆ Set.range (g ⁻¹ᵁ U).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show g (h y) ∈ U
    rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply, Subsingleton.elim (q y) default]
    exact hU
  let k := IsOpenImmersion.lift (g ⁻¹ᵁ U).ι h hrange
  have hk : k ≫ (g ⁻¹ᵁ U).ι = h := IsOpenImmersion.lift_fac _ _ _
  exact ⟨(Scheme.Modules.pullbackCongr hk.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp k (g ⁻¹ᵁ U).ι).app M).symm ≪≫
      (Scheme.Modules.pullback k).mapIso e ≪≫ (Scheme.Modules.pullbackComp k (g ⁻¹ᵁ U).ι).app M' ≪≫
        (Scheme.Modules.pullbackCongr hk).app M'⟩

theorem rosatiCompatible_closedFibre_of_locIsoOnBase_aux
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L)
    (j jConj : Over.mk f ⟶ Over.mk f) (b : ℤ)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L)))
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j.left K)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction) :
    letI := P.group.grpObjOverMk
    let gen : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom :=
      Over.homMk P.generator.left (Over.w P.generator)
    let conj := (𝟙 (Over.mk P.fibre.hom)) ^ b * gen⁻¹
    Polarisation.RosatiCompatible P.fibre.hom P.group ((Scheme.Modules.pullback P.reduction).obj L)
      (fun c : Bool => (cond c gen conj).left) (fun c => Over.w (cond c gen conj)) not := by
  intro gen conj
  let _ := P.group.grpObjOverMk
  let _ := G.grpObjOverMk
  have hconj' : jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹ := hconj
  have hgenRed : gen.left ≫ P.reduction = P.reduction ≫ j.left := P.reduces
  -- The conjugate on the fibre reduces to the conjugate on the base: reduction is a group
  -- homomorphism by `hadd₀`.
  have hconjRed : conj.left ≫ P.reduction = P.reduction ≫ jConj.left := by
    let T' : Over (Spec (CommRingCat.of R)) := Over.mk (P.reduction ≫ f)
    have hu (u : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom) :
        u.left ≫ P.fibre.hom = P.fibre.hom := Over.w u
    have hw (u : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom) :
        (u.left ≫ P.reduction) ≫ f = P.reduction ≫ f := by
      rw [Category.assoc, P.square.w, ← Category.assoc, hu u]
    let Φ (u : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom) : T' ⟶ Over.mk f :=
      Over.homMk (u.left ≫ P.reduction) (hw u)
    have hΦmul (u v : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom) : Φ (u * v) = Φ u * Φ v := by
      apply Over.OverMorphism.ext
      have e₁ : (u * v).left =
          (P.group.mul P.fibre.hom ⟨u.left, hu u⟩ ⟨v.left, hu v⟩).1 :=
        congrArg Subtype.val
          (P.group.overHomEquivSchemeHomOver_mul (Over.mk P.fibre.hom) u v)
      have e₂ : (Φ u * Φ v).left =
          (G.mul (P.reduction ≫ f) ⟨u.left ≫ P.reduction, hw u⟩
            ⟨v.left ≫ P.reduction, hw v⟩).1 :=
        congrArg Subtype.val (G.overHomEquivSchemeHomOver_mul T' (Φ u) (Φ v))
      have e₃ : pullback.lift u.left v.left ((hu u).trans (hu v).symm) ≫
          pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction σ[ρ]
            P.square.w.symm P.square.w.symm =
          pullback.lift (u.left ≫ P.reduction) (v.left ≫ P.reduction)
            ((hw u).trans (hw v).symm) :=
        pullback.hom_ext (by simp) (by simp)
      change (u * v).left ≫ P.reduction = (Φ u * Φ v).left
      rw [e₁, e₂, mul_val_eq_lift_addMor, mul_val_eq_lift_addMor, Category.assoc, ← hadd₀,
        ← Category.assoc, e₃]
    let Φh : (Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom) →* (T' ⟶ Over.mk f) :=
      MonoidHom.mk' Φ hΦmul
    let r : T' ⟶ Over.mk f := Over.homMk P.reduction rfl
    have hgen : Φ gen = r ≫ j := Over.OverMorphism.ext P.reduces
    have hid : Φ (𝟙 (Over.mk P.fibre.hom)) = r ≫ 𝟙 (Over.mk f) := by
      apply Over.OverMorphism.ext
      change 𝟙 _ ≫ P.reduction = P.reduction ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    have hΦconj : Φ conj = r ≫ jConj := by
      calc Φ conj = Φh (𝟙 (Over.mk P.fibre.hom)) ^ b * (Φh gen)⁻¹ := by
            rw [← map_zpow, ← map_inv, ← map_mul]; rfl
        _ = (r ≫ 𝟙 (Over.mk f)) ^ b * (r ≫ j)⁻¹ := by rw [← hgen, ← hid]; rfl
        _ = r ≫ jConj := by
            rw [hconj', MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_inv]
    exact congrArg CommaMorphism.left hΦconj
  -- S8a: the fibre's Mumford bundle is the pullback of the base one.
  obtain ⟨eΛ⟩ := nonempty_mumfordBundle_baseChange_iso σ[ρ] G L hL P.group P.reduction
    P.square.w.symm hadd₀
  set r₂ := pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction σ[ρ]
    P.square.w.symm P.square.w.symm with hr₂
  have h₁ : r₂ ≫ pullback.fst f f = pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction :=
    pullback.lift_fst _ _ _
  have h₂ : r₂ ≫ pullback.snd f f = pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction :=
    pullback.lift_snd _ _ _
  -- Over the one point of `Spec ℂ`, a global isomorphism of pullbacks of the base bundle gives
  -- the Rosati comparison on the fibre.
  have key : ∀ (a a' : pullback P.fibre.hom P.fibre.hom ⟶ pullback P.fibre.hom P.fibre.hom)
      (h h' : pullback P.fibre.hom P.fibre.hom ⟶ pullback f f)
      (m m' : pullback f f ⟶ pullback f f), a ≫ r₂ = h ≫ m → a' ≫ r₂ = h' ≫ m' →
      Nonempty ((Scheme.Modules.pullback h).obj
          ((Scheme.Modules.pullback m).obj (Polarisation.mumfordBundle f G L)) ≅
        (Scheme.Modules.pullback h').obj
          ((Scheme.Modules.pullback m').obj (Polarisation.mumfordBundle f G L))) →
      Polarisation.LocIsoOnBase (pullback.fst P.fibre.hom P.fibre.hom ≫ P.fibre.hom)
        ((Scheme.Modules.pullback a).obj (Polarisation.mumfordBundle P.fibre.hom P.group
          ((Scheme.Modules.pullback P.reduction).obj L)))
        ((Scheme.Modules.pullback a').obj (Polarisation.mumfordBundle P.fibre.hom P.group
          ((Scheme.Modules.pullback P.reduction).obj L))) := by
    rintro a a' h h' m m' ha ha' ⟨e⟩ s
    refine ⟨⊤, by simp, ⟨(Scheme.Modules.pullback _).mapIso ?_⟩⟩
    exact (Scheme.Modules.pullback a).mapIso eΛ ≪≫
      (Scheme.Modules.pullbackComp a r₂).app _ ≪≫ (Scheme.Modules.pullbackCongr ha).app _ ≪≫
        ((Scheme.Modules.pullbackComp h m).app _).symm ≪≫ e ≪≫
          (Scheme.Modules.pullbackComp h' m').app _ ≪≫
            (Scheme.Modules.pullbackCongr ha'.symm).app _ ≪≫
              ((Scheme.Modules.pullbackComp a' r₂).app _).symm ≪≫
                (Scheme.Modules.pullback a').mapIso eΛ.symm
  intro c
  cases c
  · -- S8b: the `false` index is the swap of the `true` one, by the commutativity of `G`.
    let τ := pullback.lift (pullback.snd f f) (pullback.fst f f) pullback.condition.symm
    have hτ₁ : τ ≫ pullback.fst f f = pullback.snd f f := pullback.lift_fst _ _ _
    have hτ₂ : τ ≫ pullback.snd f f = pullback.fst f f := pullback.lift_snd _ _ _
    let hs : pullback P.fibre.hom P.fibre.hom ⟶ pullback f f :=
      pullback.lift (pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction)
        (pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction)
        (by simp only [Category.assoc, P.square.w, pullback.condition_assoc])
    have hs₁ : hs ≫ pullback.fst f f = pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction :=
      pullback.lift_fst _ _ _
    have hs₂ : hs ≫ pullback.snd f f = pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction :=
      pullback.lift_snd _ _ _
    refine key _ _ hs hs (onLeftFactor f jConj.left (Over.w jConj) ≫ τ)
      (onRightFactor f j.left (Over.w j) ≫ τ) ?_ ?_ ?_
    · apply pullback.hom_ext <;>
        simp only [Category.assoc, h₁, h₂, hτ₁, hτ₂, hs₂, reassoc_of% hs₁, onLeftFactor,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
          Bool.cond_false, hconjRed]
    · apply pullback.hom_ext <;>
        simp only [Category.assoc, h₁, h₂, hτ₁, hτ₂, hs₁, reassoc_of% hs₂, onRightFactor,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
          Bool.not_false, Bool.cond_true, hgenRed]
    · obtain ⟨eτ⟩ := nonempty_pullback_swap_mumfordBundle_iso G hcomm L
      obtain ⟨eR⟩ := nonempty_pullback_iso_of_locIsoOnBase_of_field hRosati σ[ρ] hs
        (pullback.snd P.fibre.hom P.fibre.hom ≫ P.fibre.hom)
        (by rw [← Category.assoc, hs₁, Category.assoc, P.square.w, ← Category.assoc])
      exact ⟨(Scheme.Modules.pullback hs).mapIso
          (((Scheme.Modules.pullbackComp _ τ).app _).symm ≪≫
            (Scheme.Modules.pullback _).mapIso eτ) ≪≫ eR.symm ≪≫
        (Scheme.Modules.pullback hs).mapIso
          (((Scheme.Modules.pullbackComp _ τ).app _).symm ≪≫
            (Scheme.Modules.pullback _).mapIso eτ).symm⟩
  · -- the `true` index: `hRosati` pulled back to the fibre.
    refine key _ _ r₂ r₂ (onRightFactor f j.left (Over.w j))
      (onLeftFactor f jConj.left (Over.w jConj)) ?_ ?_ ?_
    · apply pullback.hom_ext <;>
        simp only [Category.assoc, h₁, h₂, reassoc_of% h₂, onRightFactor,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
          Bool.cond_true, hgenRed]
    · apply pullback.hom_ext <;>
        simp only [Category.assoc, h₁, h₂, reassoc_of% h₁, onLeftFactor,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
          Bool.not_true, Bool.cond_false, hconjRed]
    · exact nonempty_pullback_iso_of_locIsoOnBase_of_field hRosati σ[ρ] r₂
        (pullback.fst P.fibre.hom P.fibre.hom ≫ P.fibre.hom)
        (by rw [← Category.assoc, h₁, Category.assoc, P.square.w, ← Category.assoc])

theorem markedSmoothLift_reduction_ker_mul_self_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : MarkedSmoothLift f π) :
    L.reduction.ker * L.reduction.ker = ⊥ :=
  (BaseChange.ClosedImmersionSquareZeroBaseChange.isClosedImmersion_and_ker_mul_self_of_isPullback
    hπ hI L.pullback).2

theorem markedSmoothLift_productReduction_squareZero_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : MarkedSmoothLift f π) :
    IsClosedImmersion (pullback.map f f L.g L.g L.reduction L.reduction
        σ[π] L.pullback.w.symm L.pullback.w.symm) ∧
      (pullback.map f f L.g L.g L.reduction L.reduction
          σ[π] L.pullback.w.symm L.pullback.w.symm).ker *
        (pullback.map f f L.g L.g L.reduction L.reduction
          σ[π] L.pullback.w.symm L.pullback.w.symm).ker = ⊥ :=
  BaseChange.ClosedImmersionSquareZeroBaseChange.isClosedImmersion_and_ker_mul_self_of_isPullback
    hπ hI (isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback L.g L.g σ[π] f f
      L.reduction L.reduction L.pullback L.pullback)

theorem twistClosedFibre_isAmpleBySections_aux
    {R : Type} [CommRing R] {ρ : R →+* ℂ}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (L : X.Modules) (hAmp : IsAmpleBySections L f) :
    IsAmpleBySections ((Scheme.Modules.pullback P.reduction).obj L) P.fibre.hom := by
  obtain ⟨k, hk, hCI⟩ := hAmp
  obtain ⟨N, 𝔓, h𝔓⟩ := hCI.pullback_of_isPullback ρ P.reduction P.square
  obtain ⟨𝔓', h𝔓', -⟩ := 𝔓.exists_of_iso (Scheme.Modules.pullbackTensorPowIso P.reduction L k)
  exact ⟨k, hk, N, 𝔓', h𝔓' ▸ h𝔓⟩

section ClosedFibreSteps

open AbelianDeformCohomology (structureCech structureCech_affineRefinement_bijective)
open AbelianDeformGeneratorUnit7Coherent (IsPullbackOperator exists_isPullbackOperator
  isPullbackOperator_id)
open AbelianDeformGeneratorUnit7Tangent (groupLaw tangentDifferential tangentDifferential_mul
  tangentDifferential_id tangentPoint_tangentDifferential)

/-- Two relative group laws with the same multiplication, unit and inverse are equal. -/
private theorem relativeGroupLaw_eq_of_ops {S : Type u} [CommRing S] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of S)} (G H : RelativeGroupLaw S f)
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t f),
      H.mul t x y = G.mul t x y)
    (hone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)), H.one t = G.one t)
    (hinv : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f),
      H.inv t x = G.inv t x) : H = G := by
  cases G with
  | mk m o i _ _ _ _ _ =>
  cases H with
  | mk m' o' i' _ _ _ _ _ =>
  have e₁ : @m' = @m := by funext T t x y; exact hmul t x y
  have e₂ : @o' = @o := by funext T t; exact hone t
  have e₃ : @i' = @i := by funext T t x; exact hinv t x
  subst e₁ e₂ e₃
  rfl

/-- The quadratic relation of `j` holds for the generator of the closed fibre, in the
group of endomorphisms for the fibre's own group law. -/
private theorem twistClosedFibre_generator_quadratic
    {k R : Type u} [Field k] [CommRing R] (ρ : R →+* k)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (G : RelativeGroupLaw R f)
    (j : Over.mk f ⟶ Over.mk f) (a b : ℤ)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j.left K)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction) :
    letI : GrpObj P.fibre := P.group.grpObjOverMk
    P.generator ≫ P.generator = P.generator ^ b * (𝟙 P.fibre) ^ a := by
  let _ : GrpObj P.fibre := P.group.grpObjOverMk
  let _ := G.grpObjOverMk
  have hquad' : j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a := hquad
  let T' : Over (Spec (CommRingCat.of R)) := Over.mk (P.reduction ≫ f)
  have hw (u : P.fibre ⟶ P.fibre) : (u.left ≫ P.reduction) ≫ f = P.reduction ≫ f := by
    rw [Category.assoc, P.square.w, ← Category.assoc, Over.w u]
  let Φ (u : P.fibre ⟶ P.fibre) : T' ⟶ Over.mk f := Over.homMk (u.left ≫ P.reduction) (hw u)
  have hΦinj : Function.Injective Φ := by
    intro u v huv
    apply Over.OverMorphism.ext
    apply P.square.hom_ext
    · exact congrArg CommaMorphism.left huv
    · rw [Over.w u, Over.w v]
  have hΦmul (u v : P.fibre ⟶ P.fibre) : Φ (u * v) = Φ u * Φ v := by
    apply Over.OverMorphism.ext
    have e₁ : (u * v).left =
        (P.group.mul P.fibre.hom ⟨u.left, Over.w u⟩ ⟨v.left, Over.w v⟩).1 :=
      congrArg Subtype.val (P.group.overHomEquivSchemeHomOver_mul P.fibre u v)
    have e₂ : (Φ u * Φ v).left =
        (G.mul (P.reduction ≫ f) ⟨u.left ≫ P.reduction, hw u⟩
          ⟨v.left ≫ P.reduction, hw v⟩).1 :=
      congrArg Subtype.val (G.overHomEquivSchemeHomOver_mul T' (Φ u) (Φ v))
    have e₃ : pullback.lift u.left v.left ((Over.w u).trans (Over.w v).symm) ≫
        pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction σ[ρ]
          P.square.w.symm P.square.w.symm =
        pullback.lift (u.left ≫ P.reduction) (v.left ≫ P.reduction)
          ((hw u).trans (hw v).symm) :=
      pullback.hom_ext (by simp) (by simp)
    change (u * v).left ≫ P.reduction = (Φ u * Φ v).left
    rw [e₁, e₂, mul_val_eq_lift_addMor, mul_val_eq_lift_addMor, Category.assoc, ← hadd₀,
      ← Category.assoc, e₃]
  let Φh : (P.fibre ⟶ P.fibre) →* (T' ⟶ Over.mk f) := MonoidHom.mk' Φ hΦmul
  let r : T' ⟶ Over.mk f := Over.homMk P.reduction rfl
  have hgen : Φ P.generator = r ≫ j := Over.OverMorphism.ext P.reduces
  have hid : Φ (𝟙 P.fibre) = r ≫ 𝟙 (Over.mk f) := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ P.reduction = P.reduction ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  have hcomp : Φ (P.generator ≫ P.generator) = r ≫ (j ≫ j) := by
    apply Over.OverMorphism.ext
    change (P.generator.left ≫ P.generator.left) ≫ P.reduction = P.reduction ≫ j.left ≫ j.left
    rw [Category.assoc, P.reduces, ← Category.assoc, P.reduces, Category.assoc]
  apply hΦinj
  calc Φ (P.generator ≫ P.generator) = r ≫ (j ≫ j) := hcomp
    _ = r ≫ (j ^ b * (𝟙 (Over.mk f)) ^ a) := by rw [hquad']
    _ = (r ≫ j) ^ b * (r ≫ 𝟙 (Over.mk f)) ^ a := by
      rw [MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_zpow]
    _ = Φh P.generator ^ b * Φh (𝟙 P.fibre) ^ a := by rw [← hgen, ← hid]; rfl
    _ = Φ (P.generator ^ b * (𝟙 P.fibre) ^ a) := by rw [← map_zpow, ← map_zpow, ← map_mul]; rfl

/-- Degree-one pullback turns the quadratic relation of the generator into the quadratic
relation of `U`. -/
private theorem twistClosedFibre_U_quadratic_of_generator
    {k R : Type u} [Field k] [CharZero k] [CommRing R] {ρ : R →+* k}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) [GrpObj P.fibre] [IsCommMonObj P.fibre]
    [Smooth P.fibre.hom] [IsProper P.fibre.hom] [GeometricallyIntegral P.fibre.hom] (a b : ℤ)
    (hquad₀ : P.generator ≫ P.generator = P.generator ^ b * (𝟙 P.fibre) ^ a) :
    ∀ w, P.U (P.U w) = (b : k) • P.U w + (a : k) • w := by
  choose Ψ hΨ using fun φ : P.fibre ⟶ P.fibre => exists_isPullbackOperator P.cover φ
  have hΨmul (φ ψ : P.fibre ⟶ P.fibre) : Ψ (φ * ψ) = Ψ φ + Ψ ψ :=
    (hΨ (φ * ψ)).unique ((hΨ φ).mul (hΨ ψ))
  let Ψh : (P.fibre ⟶ P.fibre) →*
      Multiplicative ((structureCech P.fibre P.cover).homology 1 →ₗ[k]
        (structureCech P.fibre P.cover).homology 1) :=
    MonoidHom.mk' (fun φ => Multiplicative.ofAdd (Ψ φ)) fun φ ψ => by
      change Multiplicative.ofAdd (Ψ (φ * ψ)) =
        Multiplicative.ofAdd (Ψ φ) * Multiplicative.ofAdd (Ψ ψ)
      rw [hΨmul]
      rfl
  have hz (φ : P.fibre ⟶ P.fibre) (n : ℤ) : Ψ (φ ^ n) = n • Ψ φ := by
    have h := congrArg Multiplicative.toAdd (map_zpow Ψh φ n)
    rw [toAdd_zpow] at h
    exact h
  have hΨgen : Ψ P.generator = P.U := LinearMap.ext fun w =>
    (structureCech_affineRefinement_bijective P.fibre P.pullIdentity 1 Nat.one_pos).1
      (((hΨ P.generator) P.refinement P.pullGenerator P.pullIdentity w).symm.trans
        (P.U_on_refinement w).symm)
  have hΨid : Ψ (𝟙 P.fibre) = LinearMap.id := (hΨ _).unique (isPullbackOperator_id P.cover)
  have hΨcomp : Ψ (P.generator ≫ P.generator) = P.U ∘ₗ P.U := by
    rw [← hΨgen]
    exact (hΨ _).unique ((hΨ _).comp (hΨ _))
  intro w
  have h1 : P.U (P.U w) = Ψ (P.generator ≫ P.generator) w := by
    rw [hΨcomp, LinearMap.comp_apply]
  rw [h1, hquad₀, hΨmul, hz, hz, hΨgen, hΨid]
  simp [Int.cast_smul_eq_zsmul]

/-- On a group object over a field, an endomorphism `h` acting on dual-number points at the
identity by `D` sends them under `𝟙 ^ b * h⁻¹` by `b • v - D v`. -/
private theorem tangentPoint_zpow_mul_inv_of_groupLaw
    {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (G : RelativeGroupLaw k Y.hom) (hG : groupLaw Y = G) (h : Y ⟶ Y)
    (D : AbelianDeformPolarisation.Lie Y G →ₗ[k] AbelianDeformPolarisation.Lie Y G)
    (hD : ∀ v, (tangentPoint Y G (D v)).val = (tangentPoint Y G v).val ≫ h.left) (b : ℤ)
    (v : AbelianDeformPolarisation.Lie Y G) :
    (tangentPoint Y G ((b : k) • v - D v)).val =
      (tangentPoint Y G v).val ≫ ((𝟙 Y) ^ b * h⁻¹).left := by
  subst hG
  have hh : (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y) ≫ h = 1 := by
    apply Over.OverMorphism.ext
    have e := (tangentPoint Y (groupLaw Y) 0).property.2
    have e0 := hD 0
    rw [map_zero] at e0
    change ((groupLaw Y).one (𝟙 _)).val ≫ h.left = ((groupLaw Y).one (𝟙 _)).val
    rw [← e, Category.assoc, ← e0]
  let S : Subgroup (Y ⟶ Y) :=
    { carrier := {g | (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y) ≫ g = 1}
      mul_mem' := fun {g g'} hg hg' => by
        change _ ≫ (g * g') = 1
        rw [MonObj.comp_mul, show _ ≫ g = 1 from hg, show _ ≫ g' = 1 from hg', mul_one]
      one_mem' := by
        change _ ≫ (1 : Y ⟶ Y) = 1
        exact MonObj.comp_one _
      inv_mem' := fun {g} hg => by
        change _ ≫ g⁻¹ = 1
        rw [GrpObj.comp_inv, show _ ≫ g = 1 from hg, inv_one] }
  let Φ : S →* Multiplicative (AbelianDeformPolarisation.Lie Y (groupLaw Y) →ₗ[k]
      AbelianDeformPolarisation.Lie Y (groupLaw Y)) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (tangentDifferential g.1 g.2)) fun g g' => by
      change Multiplicative.ofAdd (tangentDifferential (g.1 * g'.1) _) = _
      rw [tangentDifferential_mul g.2 g'.2]
      rfl
  let s₁ : S := ⟨𝟙 Y, Category.comp_id _⟩
  let sh : S := ⟨h, hh⟩
  have hs₁ : Multiplicative.toAdd (Φ s₁) = LinearMap.id := tangentDifferential_id
  have hsh : Multiplicative.toAdd (Φ sh) = D := by
    refine LinearMap.ext fun w => (tangentPoint Y (groupLaw Y)).injective ?_
    apply TangentPoints.ext
    exact (tangentPoint_tangentDifferential h hh w).trans (hD w).symm
  have hv : tangentDifferential (s₁ ^ b * sh⁻¹).1 (s₁ ^ b * sh⁻¹).2 v = (b : k) • v - D v := by
    change Multiplicative.toAdd (Φ (s₁ ^ b * sh⁻¹)) v = _
    rw [map_mul, map_zpow, map_inv, toAdd_mul, toAdd_zpow, toAdd_inv, hs₁, hsh]
    simp [Int.cast_smul_eq_zsmul, sub_eq_add_neg]
  rw [← hv, tangentPoint_tangentDifferential]
  rfl

end ClosedFibreSteps

theorem twistClosedFibre_U_quadratic_aux
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (j : Over.mk f ⟶ Over.mk f) (hj : letI := G.grpObjOverMk; IsMonHom j) (a b : ℤ)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j.left K)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction) :
    ∀ w, P.U (P.U w) = (b : ℂ) • P.U w + (a : ℂ) • w := by
  have : Smooth f := hA.smooth
  have : IsProper f := hA.proper
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have : Smooth P.fibre.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) P.square inferInstance
  have : IsProper P.fibre.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) P.square inferInstance
  have : GeometricallyIntegral P.fibre.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @GeometricallyIntegral) P.square
      inferInstance
  let _ : GrpObj P.fibre := P.group.grpObjOverMk
  have : IsCommMonObj P.fibre := isCommMonObj_of_isProper_of_geometricallyIntegral P.fibre
  exact twistClosedFibre_U_quadratic_of_generator P a b
    (twistClosedFibre_generator_quadratic ρ f G j a b hquad P hadd₀)

theorem twistClosedFibre_tangent_conjugate_aux
    {R : Type} [CommRing R] {ρ : R →+* ℂ}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (b : ℤ) :
    letI := P.group.grpObjOverMk
    let gen : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom :=
      Over.homMk P.generator.left (Over.w P.generator)
    let conj := (𝟙 (Over.mk P.fibre.hom)) ^ b * gen⁻¹
    ∀ v, (tangentPoint P.fibre P.group ((b : ℂ) • v - P.D v)).val =
      (tangentPoint P.fibre P.group v).val ≫ conj.left := by
  intro gen conj v
  let _ : GrpObj P.fibre := P.group.grpObjOverMk
  have hG : AbelianDeformGeneratorUnit7Tangent.groupLaw P.fibre = P.group :=
    relativeGroupLaw_eq_of_ops P.group (AbelianDeformGeneratorUnit7Tangent.groupLaw P.fibre)
      (fun t x y => relativeGroupLawOfGrpObj_grpObjOverMk_mul P.group t x y)
      (fun t => relativeGroupLawOfGrpObj_grpObjOverMk_one P.group t)
      (fun t x => relativeGroupLawOfGrpObj_grpObjOverMk_inv P.group t x)
  exact tangentPoint_zpow_mul_inv_of_groupLaw P.group hG P.generator P.D P.D_on_points b v

theorem exists_liftedGroupLaw_addMor_aux
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] [CommRing R] [Nontrivial R]
    (π : R' →+* R) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L₁ : MarkedSmoothLift f π) (hp₁ : IsProper L₁.g) :
    ∃ G' : RelativeGroupLaw R' L₁.g, G'.IsCommutative ∧
      pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction
          σ[π] L₁.pullback.w.symm L₁.pullback.w.symm ≫
        Polarisation.addMor L₁.g G' = Polarisation.addMor f G ≫ L₁.reduction := by
  have hker_le : RingHom.ker π ≤ IsLocalRing.maximalIdeal R' :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π)
  have hker : IsNilpotent (RingHom.ker π) := ⟨2, by
    rw [Ideal.zero_eq_bot, sq]
    exact le_bot_iff.mp ((Ideal.mul_mono_right hker_le).trans hsmall.le)⟩
  obtain ⟨G', hc', -, hmul⟩ :=
    RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension R' R π hπ hker hsmall
      f G hcomm hA L₁.g L₁.smooth hp₁ L₁.reduction L₁.pullback
  refine ⟨G', hc', ?_⟩
  have h : Polarisation.addMor f G ≫ L₁.reduction = _ :=
    hmul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩
      ⟨pullback.snd f f, pullback.condition.symm⟩
  rw [h, mul_val_eq_lift_addMor]

theorem exists_conjugate_reducingEndomorphism_aux
    {R' R : Type} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (L₁ : MarkedSmoothLift f π) (G' : RelativeGroupLaw R' L₁.g)
    (hadd : pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction
        σ[π] L₁.pullback.w.symm L₁.pullback.w.symm ≫
        Polarisation.addMor L₁.g G' = Polarisation.addMor f G ≫ L₁.reduction)
    (j : Over.mk f ⟶ Over.mk f) (φ : MarkedMorphism j.left L₁ L₁) (b : ℤ) :
    ∃ jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L₁ G G' hadd),
      jLift.original = j.left ∧
        (letI := G.grpObjOverMk; jConj.original = ((𝟙 (Over.mk f)) ^ b * j⁻¹).left) := by
  let _ := G.grpObjOverMk
  let _ := G'.grpObjOverMk
  let T' : Over (Spec (CommRingCat.of R')) := Over.mk (L₁.reduction ≫ L₁.g)
  have hu (u : Over.mk f ⟶ Over.mk f) : u.left ≫ f = f := Over.w u
  have hw (u : Over.mk f ⟶ Over.mk f) :
      (u.left ≫ L₁.reduction) ≫ L₁.g = L₁.reduction ≫ L₁.g := by
    rw [Category.assoc, L₁.pullback.w, ← Category.assoc, hu u]
  let Φ (u : Over.mk f ⟶ Over.mk f) : T' ⟶ Over.mk L₁.g :=
    Over.homMk (u.left ≫ L₁.reduction) (hw u)
  have hΦmul (u v : Over.mk f ⟶ Over.mk f) : Φ (u * v) = Φ u * Φ v := by
    apply Over.OverMorphism.ext
    have e₁ : (u * v).left = (G.mul f ⟨u.left, hu u⟩ ⟨v.left, hu v⟩).1 :=
      congrArg Subtype.val (G.overHomEquivSchemeHomOver_mul (Over.mk f) u v)
    have e₂ : (Φ u * Φ v).left =
        (G'.mul (L₁.reduction ≫ L₁.g) ⟨u.left ≫ L₁.reduction, hw u⟩
          ⟨v.left ≫ L₁.reduction, hw v⟩).1 :=
      congrArg Subtype.val (G'.overHomEquivSchemeHomOver_mul T' (Φ u) (Φ v))
    have e₃ : pullback.lift u.left v.left ((hu u).trans (hu v).symm) ≫
        pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction σ[π]
          L₁.pullback.w.symm L₁.pullback.w.symm =
        pullback.lift (u.left ≫ L₁.reduction) (v.left ≫ L₁.reduction)
          ((hw u).trans (hw v).symm) :=
      pullback.hom_ext (by simp) (by simp)
    change (u * v).left ≫ L₁.reduction = (Φ u * Φ v).left
    rw [e₁, e₂, mul_val_eq_lift_addMor, mul_val_eq_lift_addMor, Category.assoc, ← hadd,
      ← Category.assoc, e₃]
  let Φh : (Over.mk f ⟶ Over.mk f) →* (T' ⟶ Over.mk L₁.g) := MonoidHom.mk' Φ hΦmul
  let r : T' ⟶ Over.mk L₁.g := Over.homMk L₁.reduction rfl
  let φ' : Over.mk L₁.g ⟶ Over.mk L₁.g := Over.homMk φ.hom φ.overBase
  have hgen : Φ j = r ≫ φ' := Over.OverMorphism.ext φ.reduce.symm
  have hid : Φ (𝟙 (Over.mk f)) = r ≫ 𝟙 (Over.mk L₁.g) := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ L₁.reduction = L₁.reduction ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  have hconj : r ≫ ((𝟙 (Over.mk L₁.g)) ^ b * φ'⁻¹) = Φ ((𝟙 (Over.mk f)) ^ b * j⁻¹) := by
    calc r ≫ ((𝟙 (Over.mk L₁.g)) ^ b * φ'⁻¹)
        = (r ≫ 𝟙 (Over.mk L₁.g)) ^ b * (r ≫ φ')⁻¹ := by
          rw [MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_inv]
      _ = Φh (𝟙 (Over.mk f)) ^ b * (Φh j)⁻¹ := by rw [← hgen, ← hid]; rfl
      _ = Φ ((𝟙 (Over.mk f)) ^ b * j⁻¹) := by rw [← map_zpow, ← map_inv, ← map_mul]; rfl
  refine ⟨⟨j.left, Over.w j, φ.hom, φ.overBase, φ.reduce⟩,
    ⟨((𝟙 (Over.mk f)) ^ b * j⁻¹).left, Over.w _, ((𝟙 (Over.mk L₁.g)) ^ b * φ'⁻¹).left,
      Over.w _, congrArg CommaMorphism.left hconj⟩, rfl, rfl⟩

#print axioms exists_liftAtlas_transitions_lineCocycle_of_squareZero_aux
#print axioms exists_liftCover_of_realizes_aux
#print axioms exists_translationCocycle_aux
#print axioms exists_liftedGroupLaw_addMor_aux
#print axioms exists_conjugate_reducingEndomorphism_aux
#print axioms rosatiCompatible_closedFibre_of_locIsoOnBase_aux
#print axioms markedSmoothLift_reduction_ker_mul_self_aux
#print axioms markedSmoothLift_productReduction_squareZero_aux
#print axioms twistClosedFibre_isAmpleBySections_aux
#print axioms twistClosedFibre_U_quadratic_aux
#print axioms twistClosedFibre_tangent_conjugate_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
