module

public import HodgeLean.Foundations.Library.Families.AbelianDeformJointLiftDefs
import HodgeLean.Foundations.Library.LinearAlgebra.WedgeComplementFrame
import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
import HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist
import HodgeLean.Foundations.Library.Families.AbelianDeformLine
import HodgeLean.Foundations.Library.Families.AbelianDeformRosati
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
import HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension

/-! Proofs for cancelling the line obstruction and assembling the joint lift. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformJointLift

open AbelianDeformGluing (MarkedSmoothLift LiftAtlas derivationCech)
open AbelianDeformMorphism (MarkedMorphism MorphismCover ComparisonMaps)
open AbelianDeformRosati (mixedWedge onLeftFactor onRightFactor RosatiCechCoordinates LineDefect)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformLine (idealCech)
open AbelianDeformTwistHandoff (markedTwistMumfordThickening)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

theorem exists_matching_twist_killing_line_obstruction_aux
    {k W V I : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] [AddCommGroup I] [Module k I]
    (U : W →ₗ[k] W) (D : V →ₗ[k] V) (κ : V ≃ₗ[k] W)
    (leftRoot rightRoot : k)
    (hκ : ∀ v, U (κ v) = (leftRoot + rightRoot) • κ v - κ (D v))
    (o : (⋀[k]^2 W) ⊗[k] I) (ho : o ∈ mixedWedge U leftRoot rightRoot) :
    ∃ ξ : (W ⊗[k] V) ⊗[k] I,
      TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id ξ =
        TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id ξ ∧
      o + wedgeTwist κ.toLinearMap ξ = 0 := by
  unfold mixedWedge at ho
  induction ho using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, t, hx, hy, rfl⟩ := hz
    have hκy : κ (D (κ.symm y)) = leftRoot • y := by
      have h1 := hκ (κ.symm y)
      rw [κ.apply_symm_apply, hy, add_smul, eq_sub_iff_add_eq] at h1
      exact add_left_cancel (h1.trans (add_comm _ _))
    have hD : D (κ.symm y) = leftRoot • κ.symm y :=
      κ.injective (by rw [map_smul, κ.apply_symm_apply]; exact hκy)
    have hpair : Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => κ (κ.symm y)) =
        ![x, κ (κ.symm y)] := by
      funext i
      fin_cases i <;> rfl
    refine ⟨-((x ⊗ₜ[k] κ.symm y) ⊗ₜ[k] t), ?_, ?_⟩
    · rw [map_neg, map_neg, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
        LinearMap.id_apply, hx, hD, TensorProduct.smul_tmul]
    · rw [map_neg]
      simp only [wedgeTwist, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap, exteriorPower.oneEquiv_symm_apply,
        HodgeLean.Foundations.WedgeComplementFrame.wedge_ιMulti, hpair]
      rw [κ.apply_symm_apply]
      exact add_neg_cancel _
  | zero => exact ⟨0, by rw [map_zero, map_zero], by rw [map_zero, add_zero]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨ξ₁, h₁, e₁⟩ := ihx
    obtain ⟨ξ₂, h₂, e₂⟩ := ihy
    refine ⟨ξ₁ + ξ₂, by rw [map_add, map_add, h₁, h₂], ?_⟩
    rw [map_add, add_add_add_comm, e₁, e₂, add_zero]
  | smul c x _ ih =>
    obtain ⟨ξ, h, e⟩ := ih
    refine ⟨c • ξ, by rw [map_smul, map_smul, h], ?_⟩
    rw [map_smul, ← smul_add, e, smul_zero]

/-- A cocycle transported along an equality of index opens glues to the same module. -/
private theorem glueOfCocycle_cast_iso {X : Scheme.{u}} {J : Type u} {U V : J → X.Opens}
    (h : U = V) (g : Scheme.Modules.UnitCocycle V) :
    Nonempty (Scheme.Modules.glueOfCocycle
        ((congrArg (fun W : J → X.Opens => Scheme.Modules.UnitCocycle W) h).mpr g) ≅
      Scheme.Modules.glueOfCocycle g) := by
  subst h
  exact ⟨Iso.refl _⟩

/-- Rosati coordinates do not depend on how the trace is written. -/
private theorem exists_rosatiCechCoordinates_of_trace_eq {k W I : Type u} [Field k]
    [AddCommGroup W] [Module k W] [AddCommGroup I] [Module k I]
    {C P Q : ModuleCat.{u} ℤ} {U : W →ₗ[k] W} {t t' : k} {c : C →ₗ[ℤ] P} {r l : P →ₗ[ℤ] Q}
    (T : RosatiCechCoordinates (I := I) U t c r l) (h : t = t') :
    ∃ T' : RosatiCechCoordinates (I := I) U t' c r l, T'.line = T.line := by
  subst h
  exact ⟨T, rfl⟩

private theorem onRightFactor_congr {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) {x y : X ⟶ X} (hx : x ≫ f = f) (hy : y ≫ f = f)
    (h : x = y) : onRightFactor f x hx = onRightFactor f y hy := by
  subst h
  rfl

private theorem onLeftFactor_congr {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) {x y : X ⟶ X} (hx : x ≫ f = f) (hy : y ≫ f = f)
    (h : x = y) : onLeftFactor f x hx = onLeftFactor f y hy := by
  subst h
  rfl

/-- A complex residue character of the reduced base that keeps the small ideal small. -/
private theorem exists_residue_character_of_small
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [CommRing R] [Nontrivial R] [Algebra ℂ R']
    [Algebra ℂ R] (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥) :
    ∃ ρ : R →ₐ[ℂ] ℂ, RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* ℂ) = ⊥ := by
  have hsmall' : RingHom.ker (π : R' →+* R) * IsLocalRing.maximalIdeal R' = ⊥ := hsmall
  have hker_le : RingHom.ker (π : R' →+* R) ≤ IsLocalRing.maximalIdeal R' :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (π : R' →+* R))
  let res : R' →ₐ[ℂ] IsLocalRing.ResidueField R' := IsScalarTower.toAlgHom ℂ R' _
  let ρ₀ : R' →ₐ[ℂ] ℂ :=
    ((AlgEquiv.ofBijective (Algebra.ofId ℂ (IsLocalRing.ResidueField R')) hres).symm :
      IsLocalRing.ResidueField R' →ₐ[ℂ] ℂ).comp res
  have hρ₀ : ∀ x ∈ RingHom.ker π, ρ₀ x = 0 := by
    intro x hx
    have hres0 : res x = 0 := (IsLocalRing.residue_eq_zero_iff x).2 (hker_le hx)
    simp only [ρ₀, AlgHom.comp_apply, hres0, map_zero]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker π) ρ₀ hρ₀).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom, ?_⟩
  apply le_bot_iff.mp
  calc _ ≤ RingHom.ker (π : R' →+* R) * IsLocalRing.maximalIdeal R' :=
        Ideal.mul_mono_right (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
    _ = ⊥ := hsmall'

/-- Two distinct complex roots of `X² - bX - a` when the discriminant is nonzero. -/
private theorem exists_distinct_roots_of_disc_ne_zero (a b : ℤ) (hdisc : b ^ 2 + 4 * a ≠ 0) :
    ∃ l r : ℂ, l ≠ r ∧ l + r = b ∧ l * r = -a := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((b : ℂ) ^ 2 + 4 * a) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hdisc
    have h0 : ((b ^ 2 + 4 * a : ℤ) : ℂ) = 0 := by
      push_cast
      rw [← hs]
      ring
    exact_mod_cast h0
  exact ⟨((b : ℂ) + s) / 2, ((b : ℂ) - s) / 2, fun h => hs0 (by linear_combination h), by ring,
    by linear_combination (-1 / 4 : ℂ) * hs⟩

/-- The prescribed line on the reduction of a marked lift: its presentation on the lifted
cover, chosen lifted transitions and the Unit 6 obstruction cycle, whose vanishing lifts
the line. -/
private theorem markedLift_line_obstruction
    {R' R : Type} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} [IsProper f] {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} (L₁ : MarkedSmoothLift f π) (B : LiftCover A L₁)
    (g : Scheme.Modules.UnitCocycle K.U) {L : X.Modules}
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) :
    ∃ (_ : IsClosedImmersion L₁.reduction) (_ : L₁.reduction.ker * L₁.reduction.ker = ⊥)
      (_ : ∀ a c, IsAffineOpen (B.cover.U a ⊓ B.cover.U c))
      (_ : Nonempty (Scheme.Modules.glueOfCocycle (B.lineCocycle g) ≅ L))
      (t : AbelianDeformLine.LiftedTransitions L₁.reduction B.cover (B.lineCocycle g))
      (w : (idealCech L₁.reduction B.cover).cycles 2), t.RepresentsDefect w ∧
      (((idealCech L₁.reduction B.cover).homologyπ 2).hom w = 0 →
        ∃ M : L₁.Y.Modules, Scheme.Modules.IsInvertible M ∧
          Nonempty ((Scheme.Modules.pullback L₁.reduction).obj M ≅ L)) := by
  have : IsClosedImmersion σ[π] := IsClosedImmersion.spec_of_surjective _ hπ
  have : Surjective σ[π] :=
    AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.specMap_surjective_of_squareZero_kernel
      π hπ hI
  have : IsProper L₁.g :=
    (AlgebraicGeometry.isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
      σ[π] L₁.pullback).2.2.2.2 inferInstance inferInstance
  have : L₁.Y.IsSeparated := by
    constructor
    rw [← terminal.comp_from L₁.g]
    infer_instance
  have hKB : ∀ a c, IsAffineOpen (B.cover.U a ⊓ B.cover.U c) := fun a c =>
    (B.cover.isAffineOpen a).inf (B.cover.isAffineOpen c)
  have hcl : IsClosedImmersion L₁.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      L₁.pullback.flip inferInstance
  have hI₁ := AbelianDeformRetwistInputs.markedSmoothLift_reduction_ker_mul_self hπ hI L₁
  have hglue : Nonempty (Scheme.Modules.glueOfCocycle (B.lineCocycle g) ≅ L) :=
    ⟨(glueOfCocycle_cast_iso (funext B.preimage) g).some ≪≫ hg.some⟩
  obtain ⟨⟨t⟩, ht⟩ := AbelianDeformLine.line_lift_obstruction_eq_zero_iff L₁.reduction hI₁
    B.cover hKB (B.lineCocycle g) L hglue
  obtain ⟨w, hw, hiff⟩ := ht t
  exact ⟨hcl, hI₁, hKB, hglue, t, w, hw, hiff.mp⟩

/-- The polarisation tangent equivalence on the closed fibre turns the twist generator
into the conjugate tangent action (Units 8 and 10). -/
private theorem exists_polarisation_tangent_equiv_conjugate
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f)
    (j jConj : Over.mk f ⟶ Over.mk f) (b : ℤ)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L)))
    {K : X.OrderedAffineCover} (P : AbelianDeformTwistHandoff.TwistClosedFibre ρ f j.left K)
    (hcommP : P.group.IsCommutative)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (g : Scheme.Modules.UnitCocycle K.U) (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)))
    (Ct : AbelianDeformPolarisation.TranslationCocycle P.fibre P.group g₀) :
    ∃ κ : AbelianDeformPolarisation.Lie P.fibre P.group ≃ₗ[ℂ]
        (AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1,
      κ.toLinearMap = Ct.onH ∧ ∀ v, P.U (κ v) = (b : ℂ) • κ v - κ (P.D v) := by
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
  have hInv₀ := Scheme.Modules.IsInvertible.pullback P.reduction hL
  have hAmp₀ := AbelianDeformRetwistInputs.twistClosedFibre_isAmpleBySections P L hAmp
  have hL₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj L) :=
    ⟨hg₀.some ≪≫ (Scheme.Modules.pullback P.reduction).mapIso hg.some⟩
  obtain ⟨κ, hκC⟩ := AbelianDeformPolarisation.polarisation_tangent_equiv_H1 P.fibre P.group hcommP
    _ hInv₀ hAmp₀ g₀ hL₀ Ct
  have hRos₀ := AbelianDeformRetwistInputs.rosatiCompatible_closedFibre_of_locIsoOnBase
    ρ G hcomm L hL j jConj b hconj hRosati P hadd₀
  have hint := AbelianDeformPolarisation.polarisation_tangent_intertwines_conjugate_on_cover
    P.fibre P.group hcommP _ hInv₀ g₀ hL₀ Ct _ _ not Bool.involutive_not hRos₀ true
    P.pullGenerator P.pullIdentity P.U P.U_on_refinement (b : ℂ) P.D
    (AbelianDeformRetwistInputs.twistClosedFibre_tangent_conjugate P b)
  refine ⟨κ, hκC, fun v => ?_⟩
  have hv : ∀ x, κ x = Ct.onH x := fun x => LinearMap.congr_fun hκC x
  rw [hv, hv]
  exact hint v

-- Measured need: fails at 400000 and 500000, passes at
-- 600000. Split attempts kept: the root, line-obstruction
-- and polarisation-tangent helpers above, and the class-zero step through
-- `LinearEquiv.map_add`/`map_zero`; the remaining cost is the chain of Unit 6-10 supplier
-- applications on one cover and the closing defeq of the class-zero step.
set_option maxHeartbeats 600000 in
theorem exists_matching_retwist_with_line_lift_aux
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    [CommRing R] [Nontrivial R] [Algebra ℂ R'] [Algebra ℂ R]
    (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f)
    (j jConj : Over.mk f ⟶ Over.mk f)
    (hj : letI := G.grpObjOverMk; IsMonHom j) (a b : ℤ) (hdisc : b ^ 2 + 4 * a ≠ 0)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L)))
    {K : X.OrderedAffineCover} (F : MorphismCover j.left K K)
    (T : ComparisonMaps j.left
      ((Category.assoc j.left f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) (Over.w j))) (RingHom.ker (π : R' →+* R)) F)
    (A : LiftAtlas (π : R' →+* R) f K) (e : A.Transitions) (he : e.IsCocycle)
    (L₁ : MarkedSmoothLift f (π : R' →+* R)) (hL₁ : e.Realizes L₁)
    (g : Scheme.Modules.UnitCocycle K.U) (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (hp₁ : IsProper L₁.g)
    (φ : MarkedMorphism j.left L₁ L₁) :
    let C := derivationCech (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R)) K
    ∃ (ξ : C.cycles 1) (e' : A.Transitions) (L₂ : MarkedSmoothLift f (π : R' →+* R)),
      e.ChangesBy e' ξ ∧ e'.IsCocycle ∧ e'.Realizes L₂ ∧
      (HomologicalComplex.homologyMap T.target 1).hom ((C.homologyπ 1).hom ξ) =
        (HomologicalComplex.homologyMap T.source 1).hom ((C.homologyπ 1).hom ξ) ∧
      ∃ M : L₂.Y.Modules, Scheme.Modules.IsInvertible M ∧
        Nonempty ((Scheme.Modules.pullback L₂.reduction).obj M ≅ L) := by
  intro C
  have hker_le : RingHom.ker (π : R' →+* R) ≤ IsLocalRing.maximalIdeal R' :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (π : R' →+* R))
  have hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ := by
    apply le_bot_iff.mp
    calc RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) ≤
          RingHom.ker (π : R' →+* R) * IsLocalRing.maximalIdeal R' :=
          Ideal.mul_mono_right hker_le
      _ = ⊥ := hsmall
  obtain ⟨ρ, hsmallρ⟩ := exists_residue_character_of_small π hπ hres hsmall
  have : IsLocalRing R := IsLocalRing.of_surjective' (π : R' →+* R) hπ
  have : IsArtinianRing R := hπ.isArtinianRing
  -- the abelian scheme and its separated atlas
  have : Smooth f := hA.smooth
  have : IsProper f := hA.proper
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  have hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s) := by
    intro n s
    rw [inter_eq_iInf]
    exact IsAffineOpen.iInf fun i => K.isAffineOpen (s i)
  have : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have : Surjective σ[(π : R' →+* R)] :=
    AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.specMap_surjective_of_squareZero_kernel
      (π : R' →+* R) hπ hI
  -- distinct roots of the quadratic relation
  obtain ⟨l, r, hne, htrace, hnorm⟩ := exists_distinct_roots_of_disc_ne_zero a b hdisc
  -- S2–S7: closed fibre, translation cocycle, lifted addition, lift cover, conjugate, Mumford data
  obtain ⟨P, hMon, hcommP, hadd₀⟩ :=
    AbelianDeformRetwistInputs.exists_twistClosedFibre (ρ : R →+* ℂ) f G hcomm hA j hj K
  obtain ⟨g₀, hg₀, ⟨Ct⟩⟩ := AbelianDeformRetwistInputs.exists_translationCocycle P g
  obtain ⟨G', -, hadd⟩ :=
    AbelianDeformRetwistInputs.exists_liftedGroupLaw_addMor (π : R' →+* R) hπ hsmall f G hcomm hA
      L₁ hp₁
  obtain ⟨B, hB⟩ := AbelianDeformRetwistInputs.exists_liftCover_of_realizes hπ hI A e L₁ hL₁
  obtain ⟨jLift, jConj', hjLift, hjConj'⟩ :=
    AbelianDeformRetwistInputs.exists_conjugate_reducingEndomorphism G L₁ G' hadd j φ b
  obtain ⟨Kprod, Kref, D₉, Pj, Pconj, gM, hKref, hgM⟩ :=
    AbelianDeformRetwistInputs.exists_mumfordCechData G L₁ hp₁ G' hadd B jLift jConj' L hL
  have hjConj : letI := G.grpObjOverMk
      jConj'.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j.left (Over.w j))⁻¹).left := by
    rw [Over.homMk_eta]
    exact hjConj'
  -- Unit 9 and twist coordinates on the old marked cover
  letI : Module ℂ (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap ℂ R')
  obtain ⟨Q, T₉, hnew⟩ :=
    AbelianDeformTwistHandoff.line_logDerivative_twist_coordinates π ρ hπ hsmallρ f j.left (Over.w j)
      F T P hMon hcommP A hAff e B hB g g₀ hg₀ Ct G G' hadd₀ hadd D₉ jLift jConj' hjLift b hjConj
      Pj Pconj
  -- the line on the old lift (Unit 6)
  obtain ⟨hcl₁, hI₁, hKB, hglue₁, t₁, w₁, hw₁, -⟩ :=
    markedLift_line_obstruction (π : R' →+* R) hπ hI L₁ B g hg
  let E : LineDefect L₁.reduction B.cover L := ⟨B.lineCocycle g, hglue₁, t₁, w₁, hw₁⟩
  -- the Mumford bundle on the lifted fibre square
  obtain ⟨hPcl, hIP⟩ :=
    AbelianDeformRetwistInputs.markedSmoothLift_productReduction_squareZero hπ hI L₁
  have : IsClosedImmersion (markedTwistMumfordThickening L₁ G G' hadd).productReduction := hPcl
  have : IsClosedImmersion (markedTwistMumfordThickening L₁ G G' hadd).reduction :=
    inferInstanceAs (IsClosedImmersion L₁.reduction)
  obtain ⟨⟨tM⟩, htM⟩ := AbelianDeformLine.line_lift_obstruction_eq_zero_iff
    (markedTwistMumfordThickening L₁ G G' hadd).productReduction hIP Kprod D₉.affinePairs gM
    (Polarisation.mumfordBundle f G L) hgM
  obtain ⟨wM, hwM, -⟩ := htM tM
  let EM : LineDefect (markedTwistMumfordThickening L₁ G G' hadd).productReduction Kprod
      (Polarisation.mumfordBundle f G L) := ⟨gM, hgM, tM, wM, hwM⟩
  -- the Rosati constraint (Unit 9) in the coordinates of the old cover
  have hjc : jConj.left = jConj'.original :=
    (congrArg (fun m : Over.mk f ⟶ Over.mk f => m.left) hconj).trans hjConj'.symm
  have hRosati' := hRosati
  rw [onRightFactor_congr f (Over.w j) jLift.original_over hjLift.symm,
    onLeftFactor_congr f (Over.w jConj) jConj'.original_over hjc] at hRosati'
  have hquadU : ∀ w, P.U (P.U w) = (l + r) • P.U w - (l * r) • w := by
    intro w
    rw [AbelianDeformRetwistInputs.twistClosedFibre_U_quadratic (ρ : R →+* ℂ) f G hcomm hA j hj
      a b hquad P hadd₀ w, htrace, hnorm, neg_smul, sub_neg_eq_add]
  obtain ⟨T₉', hT₉'⟩ := exists_rosatiCechCoordinates_of_trace_eq T₉ htrace.symm
  have hmem := AbelianDeformRosati.line_lift_obstruction_mem_mixedWedge P.fibre P.cover
    (markedTwistMumfordThickening L₁ G G' hadd) hI₁ hIP hKB D₉ L hL E EM hKref jLift jConj'
    hRosati' Pj Pconj P.U l r hne hquadU T₉'
  -- the polarisation on the closed fibre (Unit 8)
  obtain ⟨κ, hκC, hκb⟩ := exists_polarisation_tangent_equiv_conjugate (ρ : R →+* ℂ) G hcomm hA
    L hL hAmp j jConj b hconj hRosati P hcommP hadd₀ g hg g₀ hg₀ Ct
  have hκ : ∀ v, P.U (κ v) = (l + r) • κ v - κ (P.D v) := by
    intro v
    rw [htrace]
    exact hκb v
  -- the matching twist (Unit 10a) and its realization (Unit 2)
  obtain ⟨ξT, hξU, hξo⟩ := exists_matching_twist_killing_line_obstruction_aux P.U P.D κ l r hκ
    (T₉'.line E.obstruction) hmem
  obtain ⟨z, e', L₂, hzξ, hch, he', hL₂⟩ :=
    AbelianDeformGluing.smooth_lift_twist_by_H1 (π : R' →+* R) hπ hI f A e he (Q.twist.symm ξT)
  have htw : Q.twist (((derivationCech (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R))
      K).homologyπ 1).hom z) = ξT := by
    rw [hzξ]
    exact Q.twist.apply_symm_apply ξT
  have hcmpT := Q.target_commutes z
  have hcmpS := Q.source_commutes z
  rw [htw, hξU] at hcmpT
  rw [htw] at hcmpS
  have hmatch := Q.comparison.injective (hcmpT.trans hcmpS.symm)
  -- the line on the retwisted lift
  obtain ⟨B', hB'⟩ := AbelianDeformRetwistInputs.exists_liftCover_of_realizes hπ hI A e' L₂ hL₂
  obtain ⟨hcl₂, -, -, -, t₂, w₂, hw₂, hlift₂⟩ :=
    markedLift_line_obstruction (π : R' →+* R) hπ hI L₂ B' g hg
  obtain ⟨Fiso, δ, hpres, hlog, hcls⟩ := AbelianDeformLineTwist.line_lift_obstruction_twist
    (π : R' →+* R) hπ hI f A hAff e e' z hch B B' hB hB' g t₁ t₂ w₁ w₂ hw₁ hw₂
  obtain ⟨new, hnewJ, hnewδ⟩ := hnew z e' hch B' hB' Fiso hpres δ hlog
  have hsum := hξo
  rw [hT₉', hκC, ← htw] at hsum
  have hzero : ((idealCech L₂.reduction B'.cover).homologyπ 2).hom w₂ = 0 := by
    refine hcls.trans (new.injective ((new.map_add _ _).trans (Eq.trans ?_ new.map_zero.symm)))
    exact (congrArg₂ HAdd.hAdd (hnewJ _) hnewδ).trans hsum
  obtain ⟨M, hM, hML⟩ := hlift₂ hzero
  exact ⟨z, e', L₂, hch, he', hL₂, hmatch, M, hM, hML⟩

set_option maxHeartbeats 400000 in
theorem exists_group_generator_line_lift_of_smallExtension_aux
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    [CommRing R] [Nontrivial R] [Algebra ℂ R'] [Algebra ℂ R]
    (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f)
    (j jConj : Over.mk f ⟶ Over.mk f)
    (hj : letI := G.grpObjOverMk; IsMonHom j) (a b : ℤ) (hdisc : b ^ 2 + 4 * a ≠ 0)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L))) :
    let σ := Spec.map (CommRingCat.ofHom (π : R' →+* R))
    ∃ A : MarkedSmoothLift f (π : R' →+* R), IsProper A.g ∧
      ∃ (G' : RelativeGroupLaw R' A.g)
        (_ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
          (G.mul t P Q).1 ≫ A.reduction =
            (G'.mul (t ≫ σ)
              ⟨P.1 ≫ A.reduction, by rw [Category.assoc, A.pullback.w, ← Category.assoc, P.2]⟩
              ⟨Q.1 ≫ A.reduction, by rw [Category.assoc, A.pullback.w, ← Category.assoc, Q.2]⟩).1)
        (_ : MarkedMorphism j.left A A) (L' : A.Y.Modules),
        Scheme.Modules.IsInvertible L' ∧
          Nonempty ((Scheme.Modules.pullback A.reduction).obj L' ≅ L) := by
  intro σ
  let q : R' →+* R := π
  have hsmall' : RingHom.ker q * IsLocalRing.maximalIdeal R' = ⊥ := hsmall
  have hker_le : RingHom.ker q ≤ IsLocalRing.maximalIdeal R' :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top q)
  have hI : RingHom.ker q * RingHom.ker q = ⊥ := by
    apply le_bot_iff.mp
    calc RingHom.ker q * RingHom.ker q ≤ RingHom.ker q * IsLocalRing.maximalIdeal R' :=
          Ideal.mul_mono_right hker_le
      _ = ⊥ := hsmall'
  -- a residue character of the base, through the residue field of `R'`
  let res : R' →ₐ[ℂ] IsLocalRing.ResidueField R' := IsScalarTower.toAlgHom ℂ R' _
  let ρ₀ : R' →ₐ[ℂ] ℂ :=
    ((AlgEquiv.ofBijective (Algebra.ofId ℂ (IsLocalRing.ResidueField R')) hres).symm :
      IsLocalRing.ResidueField R' →ₐ[ℂ] ℂ).comp res
  have hρ₀ : ∀ x ∈ RingHom.ker π, ρ₀ x = 0 := by
    intro x hx
    have hres0 : res x = 0 := (IsLocalRing.residue_eq_zero_iff x).2 (hker_le hx)
    simp only [ρ₀, AlgHom.comp_apply, hres0, map_zero]
  let ρ : R →ₐ[ℂ] ℂ := (Ideal.Quotient.liftₐ (RingHom.ker π) ρ₀ hρ₀).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hsmallρ : RingHom.ker q * RingHom.ker (ρ.comp π : R' →+* ℂ) = ⊥ := by
    apply le_bot_iff.mp
    calc RingHom.ker q * RingHom.ker (ρ.comp π : R' →+* ℂ) ≤
          RingHom.ker q * IsLocalRing.maximalIdeal R' :=
          Ideal.mul_mono_right (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
      _ = ⊥ := hsmall'
  -- the abelian scheme as a commutative group object over the base
  have : Smooth f := hA.smooth
  have : IsProper f := hA.proper
  have : Smooth (Over.mk f).hom := hA.smooth
  have : IsProper (Over.mk f).hom := hA.proper
  have : GeometricallyIntegral (Over.mk f).hom := hA.geometricallyIntegral_of_commRing
  let := G.grpObjOverMk
  have : IsCommMonObj (Over.mk f) :=
    G.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr (fun t x y => hcomm t x y)
  have : IsMonHom j := hj
  -- distinct roots of the quadratic relation
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((b : ℂ) ^ 2 + 4 * a) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hdisc
    have h0 : ((b ^ 2 + 4 * a : ℤ) : ℂ) = 0 := by
      push_cast
      rw [← hs]
      ring
    exact_mod_cast h0
  have hne : ((b : ℂ) + s) / 2 ≠ ((b : ℂ) - s) / 2 := by
    intro h
    exact hs0 (by linear_combination h)
  have htrace : ((b : ℂ) + s) / 2 + ((b : ℂ) - s) / 2 = (b : ℂ) := by ring
  have hnorm : ((b : ℂ) + s) / 2 * (((b : ℂ) - s) / 2) = -(a : ℂ) := by
    linear_combination (-1 / 4 : ℂ) * hs
  -- Unit 5, and Unit 2 on a cover trivialising the line: an atlas with a descent cocycle
  obtain ⟨L₀, -⟩ :=
    AbelianDeformUnpolarized.exists_smooth_proper_lift_of_abelianScheme π ρ hπ hsmallρ (Over.mk f)
  obtain ⟨K, A, gL, ⟨e₀⟩, hgL⟩ :=
    AbelianDeformRetwistInputs.exists_liftAtlas_transitions_lineCocycle_of_squareZero q hπ hI f L hL
  obtain ⟨z₀, -, hglue, hlift⟩ := AbelianDeformGluing.smooth_lift_obstruction_eq_zero_iff q hπ hI f A e₀
  obtain ⟨e₁, L₁, he₁, hL₁⟩ := hglue.mp (hlift ⟨L₀⟩)
  -- Unit 7: a first retwist on which the generator lifts
  obtain ⟨F⟩ := AbelianDeformMorphism.nonempty_morphismCover j.left K K
  obtain ⟨-, e₂, L₂, -, he₂, hL₂, hp₂, ⟨m, z, hz, hz₀⟩, ⟨φ⟩⟩ :=
    AbelianDeformGenerator.quadratic_generator_obstruction_eq_zero_after_twist π ρ hπ hsmallρ
      (Over.mk f) j a b hquad (((b : ℂ) + s) / 2) (((b : ℂ) - s) / 2) hne htrace hnorm F A e₁ he₁
      L₁ hL₁
  -- comparison maps of the generator on the common refinement
  obtain ⟨zx, hzx, -, -⟩ := AbelianDeformGluing.smooth_lift_obstruction_eq_zero_iff q hπ hI f A e₂
  obtain ⟨T, -, -, -, -, -⟩ :=
    AbelianDeformMorphism.scheme_obstruction_natural_for_morphism q hπ hI f f j.left (Over.w j) F
      A A e₂ e₂ zx zx hzx hzx
  -- the matching retwist carrying the line, and the generator on it
  obtain ⟨ξ, e₃, L₃, hch, he₃, hL₃, hmatch, M, hM, hML⟩ :=
    exists_matching_retwist_with_line_lift_aux π hπ hres hsmall f G hcomm hA L hL hAmp j jConj hj
      a b hdisc hquad hconj hRosati F T A e₂ he₂ L₂ hL₂ gL hgL hp₂ φ
  obtain ⟨-, ⟨ψ⟩⟩ :=
    AbelianDeformGenerator.quadratic_generator_obstruction_eq_zero_of_matching_twist q hπ hI f
      j.left (Over.w j) F A he₂ he₃ L₃ hL₃ ξ hch m z hz hz₀ T hmatch
  -- properness of the retwisted lift and the lifted multiplication
  have : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
  have : Surjective σ :=
    AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.specMap_surjective_of_squareZero_kernel
      q hπ hI
  have hp₃ : IsProper L₃.g :=
    (AlgebraicGeometry.isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
      σ L₃.pullback).2.2.2.2 inferInstance inferInstance
  have hnil : IsNilpotent (RingHom.ker q) := ⟨2, by rw [pow_two, hI]; rfl⟩
  obtain ⟨G', -, -, hmul⟩ :=
    RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension R' R q hπ hnil hsmall' f G
      hcomm hA L₃.g L₃.smooth hp₃ L₃.reduction L₃.pullback
  exact ⟨L₃, hp₃, G', hmul, ψ, M, hM, hML⟩

#print axioms exists_matching_twist_killing_line_obstruction_aux
#print axioms exists_matching_retwist_with_line_lift_aux
#print axioms exists_group_generator_line_lift_of_smallExtension_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformJointLift
