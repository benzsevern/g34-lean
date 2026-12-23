module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineLiftDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
import HodgeLean.Foundations.Library.Families.AbelianDeformJointLift
import HodgeLean.Foundations.Library.Families.AbelianDeformLine
import HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedLiftProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
import HodgeLean.Foundations.Library.Families.AbelianDeformResiduePoint
import HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
import HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
import HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricGroup
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped TensorProduct CategoryTheory.MonObj
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRosati

universe u

theorem mixedWedge_id_eq_top_aux {k W I : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup I] [Module k I] :
    mixedWedge (I := I) (LinearMap.id : W →ₗ[k] W) 1 1 = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  let S := mixedWedge (I := I) (LinearMap.id : W →ₗ[k] W) 1 1
  change z ∈ S
  induction z using TensorProduct.inductionOn with
  | tmul w t =>
      let m : (⋀[k]^2 W) →ₗ[k] ((⋀[k]^2 W) ⊗[k] I) :=
        (TensorProduct.mk k (⋀[k]^2 W) I).flip t
      change w ∈ S.comap m
      have hspan : ⊤ ≤ S.comap m := by
        rw [← exteriorPower.ιMulti_span k 2 W, Submodule.span_le]
        rintro _ ⟨v, rfl⟩
        have hv : v = ![v 0, v 1] := by
          funext i
          fin_cases i <;> rfl
        change exteriorPower.ιMulti k 2 v ⊗ₜ[k] t ∈ S
        apply Submodule.subset_span
        exact ⟨v 0, v 1, t, (one_smul k _).symm, (one_smul k _).symm,
          congrArg (fun a => exteriorPower.ιMulti k 2 a ⊗ₜ[k] t) hv⟩
      exact hspan Submodule.mem_top
  | add z₁ z₂ h₁ h₂ => exact S.add_mem h₁ h₂

end HodgeLean.Foundations.Library.Families.AbelianDeformRosati

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech)
open AbelianDeformMorphism (MarkedMorphism)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformRetwistInputs (exists_liftAtlas_transitions_lineCocycle_of_squareZero
  exists_liftCover_of_realizes markedSmoothLift_reduction_ker_mul_self)
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

section

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

open AbelianDeformGluing.Support (exists_markedLift_chart_embedding appLE_eq_of_hom_eq
  isIso_appLE_of_image_eq)

-- Local copy of AbelianDeformMarkedLiftProofs.lean:212 for the chosen proper lift.
private theorem exists_realized_cocycle_of_affine_markedLift_opens_a2
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (L : MarkedSmoothLift f π)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (hAffine : ∀ i (V : L.Y.Opens), L.reduction ⁻¹ᵁ V = K.U i → IsAffineOpen V) :
    ∃ e : A.Transitions, e.IsCocycle ∧ e.Realizes L := by
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, by simpa only [pow_two, Ideal.zero_eq_bot] using hI⟩
  have hHome := (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hn L.g f L.reduction L.pullback).2.2
  let home : X ≃ₜ L.Y := hHome.homeomorph L.reduction.base
  let V := home.opensCongr
  have hV (W : X.Opens) : L.reduction ⁻¹ᵁ V W = W := V.symm_apply_apply W
  have charts (i : K.ι) := exists_markedLift_chart_embedding (A.chart i) L hπ hI
    (hV (K.U i)) (hAffine i _ (hV (K.U i)))
  choose j hj hbase hred using charts
  letI (i : K.ι) : IsOpenImmersion (j i) := hj i
  let lift (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) := (A.chart i).liftOpen ⟨W, hi⟩
  have himage (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) : j i ''ᵁ lift i W hi = V W := by
    let C := A.chart i
    have hSurj : Function.Surjective C.lift.reduction :=
      (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
        π hπ hn C.lift.g ((K.U i).ι ≫ f) C.lift.reduction C.lift.pullback).2.2.surjective
    have hcomm : j i ∘ C.lift.reduction = L.reduction ∘ (K.U i).ι := by
      funext x
      change (C.lift.reduction ≫ j i) x = ((K.U i).ι ≫ L.reduction) x
      rw [hred i]
    have hsub : (K.U i).ι ''ᵁ (C.lift.reduction ⁻¹ᵁ lift i W hi) = W := by
      rw [C.liftOpen_reduce, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    apply TopologicalSpace.Opens.ext
    change j i '' (lift i W hi : Set C.lift.Y) = (V W : Set L.Y)
    calc
      _ = j i '' (C.lift.reduction '' (C.lift.reduction ⁻¹ᵁ lift i W hi : Set (K.U i))) :=
        congrArg (fun S : Set C.lift.Y => j i '' S)
          (Set.image_preimage_eq (lift i W hi : Set C.lift.Y) hSurj).symm
      _ = L.reduction '' ((K.U i).ι '' (C.lift.reduction ⁻¹ᵁ lift i W hi : Set (K.U i))) := by
        rw [← Set.image_comp, hcomm, Set.image_comp]
      _ = L.reduction '' (W : Set X) :=
        congrArg (fun O : X.Opens => L.reduction '' (O : Set X)) hsub
      _ = _ := (congrArg (fun O : X.Opens => L.reduction '' (O : Set X)) (hV W).symm).trans
        (Set.image_preimage_eq _ hHome.surjective)
  have hle (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) : lift i W hi ≤ j i ⁻¹ᵁ V W := by
    rw [← himage i hi, (j i).preimage_image_eq]
  letI (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      IsIso ((j i).appLE (V W) (lift i W hi) (hle i hi)) :=
    isIso_appLE_of_image_eq (j i) (himage i hi) (hle i hi)
  let s (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) : Γ(L.Y, V W) ≅ A.ring i hi :=
    asIso ((j i).appLE (V W) (lift i W hi) (hle i hi))
  have s_base (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      L.g.appLE ⊤ (V W) le_top ≫ (s i W hi).hom =
        (A.chart i).lift.g.appLE ⊤ (lift i W hi) le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
      (appLE_eq_of_hom_eq (hbase i) _ _ _ _)
  have s_reduce (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      (s i W hi).hom ≫ (A.chart i).reduce hi = L.reduction.appLE (V W) W (hV W).ge := by
    let d := X.homOfLE hi ≫ (A.chart i).lift.reduction
    have hd : d ≫ j i = W.ι ≫ L.reduction := by
      rw [Category.assoc, hred i, ← Category.assoc, Scheme.homOfLE_ι]
    have hdle : ⊤ ≤ d ⁻¹ᵁ lift i W hi := by
      rw [Scheme.Hom.comp_preimage, (A.chart i).liftOpen_reduce, ← Scheme.Hom.comp_preimage,
        Scheme.homOfLE_ι, W.ι_preimage_self]
    change (j i).appLE (V W) (lift i W hi) (hle i hi) ≫
        (d.appLE (lift i W hi) ⊤ hdle ≫ W.topIso.hom) = _
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE,
      appLE_eq_of_hom_eq hd (V W) ⊤ _
        (by rw [Scheme.Hom.comp_preimage, hV W, W.ι_preimage_self]),
      ← Scheme.Hom.appLE_comp_appLE W.ι L.reduction (V W) W ⊤ (hV W).ge W.ι_preimage_self.ge,
      Category.assoc, ι_appLE_top_eq_topIso_inv, Iso.inv_hom_id, Category.comp_id]
  have s_res (i : K.ι) {T W : X.Opens} (l : T ≤ W) (hi : W ≤ K.U i) :
      (s i W hi).hom ≫ A.res i l hi =
        L.Y.presheaf.map (homOfLE (V.monotone l)).op ≫ (s i T (l.trans hi)).hom := by
    change (j i).appLE _ _ _ ≫ _ = _ ≫ (j i).appLE _ _ _
    rw [LiftAtlas.res, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  let t (i k : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k) :=
    (s k W hk).symm ≪≫ s i W hi
  have s_trans (i k : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k) :
      (s k W hk).hom ≫ (t i k W hi hk).hom = (s i W hi).hom :=
    Iso.hom_inv_id_assoc _ _
  let e : A.Transitions := {
    app := t
    overBase i k W hi hk := by
      change _ ≫ (t i k W hi hk).hom = _
      rw [← s_base k W hk, Category.assoc, s_trans, s_base]
    reduce i k W hi hk := by
      change (t i k W hi hk).hom ≫ _ = _
      rw [← cancel_epi (s k W hk).hom, ← Category.assoc, s_trans, s_reduce, s_reduce]
    restrict i k T W l hi hk := by
      change (t i k W hi hk).hom ≫ _ = _ ≫ (t i k T (l.trans hi) (l.trans hk)).hom
      rw [← cancel_epi (s k W hk).hom, ← Category.assoc, s_trans, s_res,
        ← Category.assoc, s_res, Category.assoc, s_trans] }
  refine ⟨e, ?_, ⟨j, hj, hbase, hred, ?_⟩⟩
  · intro i k m W hi hk hm
    change (t k m W hk hm).hom ≫ (t i k W hi hk).hom = (t i m W hi hm).hom
    rw [← cancel_epi (s m W hm).hom, ← Category.assoc, s_trans, s_trans, s_trans]
  · intro i k W hi hk
    refine ⟨(himage i hi).trans (himage k hk).symm, ?_⟩
    have hreal (O : L.Y.Opens) (hO : O = V W) (hki : lift k W hk ≤ j k ⁻¹ᵁ O)
        (hii : lift i W hi ≤ j i ⁻¹ᵁ O) :
        (j k).appLE O (lift k W hk) hki ≫ (t i k W hi hk).hom =
          (j i).appLE O (lift i W hi) hii := by
      subst O
      exact s_trans i k W hi hk
    exact hreal _ (himage i hi) _ _

end

private theorem exists_proper_line_cover_of_residue_point
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [CommRing R] [Nontrivial R]
    [Algebra ℂ R'] [Algebra ℂ R] (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (ρ : R →ₐ[ℂ] ℂ) (hρ : RingHom.ker (ρ.comp π : R' →+* ℂ) = IsLocalRing.maximalIdeal R')
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    (hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ (K : X.OrderedAffineCover) (A : LiftAtlas (π : R' →+* R) f K)
      (g : Scheme.Modules.UnitCocycle K.U) (e : A.Transitions)
      (N : MarkedSmoothLift f (π : R' →+* R)) (B : LiftCover A N),
      e.IsCocycle ∧ B.Realizes e ∧ IsProper N.g ∧
        Nonempty (Scheme.Modules.glueOfCocycle (B.lineCocycle g) ≅ L) := by
  let q : R' →+* R := π
  have hsmallρ : RingHom.ker q * RingHom.ker (ρ.comp π : R' →+* ℂ) = ⊥ := by
    rw [hρ]
    exact hsmall
  letI := G.grpObjOverMk
  letI : IsCommMonObj (Over.mk f) := G.isCommMonObj_grpObjOverMk hcomm
  letI : Smooth (Over.mk f).hom := hA.smooth
  letI : IsProper (Over.mk f).hom := hA.proper
  letI : GeometricallyIntegral (Over.mk f).hom := hA.geometricallyIntegral_of_ring
  letI : Smooth f := hA.smooth
  letI : IsProper f := hA.proper
  obtain ⟨N, hproper⟩ := AbelianDeformUnpolarized.exists_smooth_proper_lift_of_abelianScheme
    π ρ hπ hsmallρ (Over.mk f)
  obtain ⟨K, A, g, _, hg⟩ :=
    exists_liftAtlas_transitions_lineCocycle_of_squareZero q hπ hI f L hL
  have hσ : IsClosedImmersion (Spec.map (CommRingCat.ofHom q)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  letI : IsClosedImmersion N.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      N.pullback.flip hσ
  obtain ⟨e, he, hN⟩ := exists_realized_cocycle_of_affine_markedLift_opens_a2 A N hπ hI
    (fun i V hV => (SquareZeroThickeningAffine.isAffineOpen_iff_preimage_of_squareZero
      N.reduction (AbelianDeformGluing.Support.markedLift_reduction_sq_zero N hπ hI) V).mpr
      (hV.symm ▸ K.isAffineOpen i))
  obtain ⟨B, hB⟩ := exists_liftCover_of_realizes hπ hI A e N hN
  refine ⟨K, A, g, e, N, B, he, hB, hproper, ?_⟩
  -- The lifted cover pulls back to the same ordered family under `N.reduction`.
  have transport (U : K.ι → X.Opens) (hU : U = K.U) :
      Nonempty (Scheme.Modules.glueOfCocycle
        ((congrArg (fun V : K.ι → X.Opens => Scheme.Modules.UnitCocycle V) hU).mpr g) ≅ L) := by
    subst U
    exact hg
  exact transport _ (funext B.preimage)

private theorem exists_line_obstruction_on_marked_cover
    {R' R : Type} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {N : MarkedSmoothLift f π} [IsProper N.g]
    (B : LiftCover A N) (g : Scheme.Modules.UnitCocycle K.U)
    (L : X.Modules) (hg : Nonempty (Scheme.Modules.glueOfCocycle (B.lineCocycle g) ≅ L)) :
    ∃ (t : LiftedTransitions N.reduction B.cover (B.lineCocycle g))
      (z : (idealCech N.reduction B.cover).cycles 2), t.RepresentsDefect z ∧
      (((idealCech N.reduction B.cover).homologyπ 2).hom z = 0 ↔
        ∃ L' : N.Y.Modules, Scheme.Modules.IsInvertible L' ∧
          Nonempty ((Scheme.Modules.pullback N.reduction).obj L' ≅ L)) := by
  have hσ : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  letI : IsClosedImmersion N.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      N.pullback.flip hσ
  have hAff (a b : K.ι) : IsAffineOpen (B.cover.U a ⊓ B.cover.U b) :=
    Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated N.g (B.affine a) (B.affine b)
  obtain ⟨⟨t⟩, hcriterion⟩ := line_lift_obstruction_eq_zero_iff N.reduction
    (markedSmoothLift_reduction_ker_mul_self hπ hI N) B.cover hAff (B.lineCocycle g) L hg
  obtain ⟨z, hz, hline⟩ := hcriterion t
  exact ⟨t, z, hz, hline⟩

#print axioms exists_realized_cocycle_of_affine_markedLift_opens_a2
#print axioms exists_proper_line_cover_of_residue_point
#print axioms exists_line_obstruction_on_marked_cover

theorem exists_line_lift_of_smallExtension_aux
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    [CommRing R] [Nontrivial R] [Algebra ℂ R'] [Algebra ℂ R]
    (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f) :
    ∃ A : MarkedSmoothLift f (π : R' →+* R), IsProper A.g ∧
      ∃ L' : A.Y.Modules, Scheme.Modules.IsInvertible L' ∧
        Nonempty ((Scheme.Modules.pullback A.reduction).obj L' ≅ L) := by
  obtain ⟨ρ, hρ⟩ := AbelianDeformResiduePoint.exists_residuePoint_of_small π hπ hres
  have hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ := by
    rw [← pow_two]
    exact WeilModuliSmallLiftSymmetric.ker_sq_of_small (π : R' →+* R) hsmall
  obtain ⟨K, A, g, e, N, B, he, hB, hproper, hg⟩ :=
    exists_proper_line_cover_of_residue_point π hπ ρ hρ hsmall hI f G hcomm hA L hL
  letI : IsProper N.g := hproper
  obtain ⟨t, z, hz, hline⟩ := exists_line_obstruction_on_marked_cover hπ hI B g L hg
  by_cases ho : ((idealCech N.reduction B.cover).homologyπ 2).hom z = 0
  · exact ⟨N, hproper, hline.mp ho⟩
  · let q : R' →+* R := π
    let σ := Spec.map (CommRingCat.ofHom q)
    have hsmallρ : RingHom.ker q * RingHom.ker (ρ.comp π : R' →+* ℂ) = ⊥ := by
      change RingHom.ker q * RingHom.ker ((ρ : R →+* ℂ).comp q) = ⊥
      rw [hρ]
      exact hsmall
    letI : Smooth f := hA.smooth
    letI : IsProper f := hA.proper
    letI : GeometricallyIntegral f := hA.geometricallyIntegral_of_ring
    letI := G.grpObjOverMk
    let j : Over.mk f ⟶ Over.mk f := 𝟙 _
    have hj : IsMonHom j := inferInstanceAs (IsMonHom (𝟙 (Over.mk f)))
    obtain ⟨P, hMon, hcomm₀, hadd₀⟩ :=
      AbelianDeformRetwistInputs.exists_twistClosedFibre (ρ : R →+* ℂ) f G hcomm hA j hj K
    obtain ⟨g₀, hg₀, ⟨C⟩⟩ := AbelianDeformRetwistInputs.exists_translationCocycle P g
    obtain ⟨G', _, hadd⟩ :=
      AbelianDeformRetwistInputs.exists_liftedGroupLaw_addMor q hπ hsmall f G hcomm hA N hproper
    let φ : MarkedMorphism j.left N N :=
      ⟨𝟙 N.Y, Category.id_comp _, by simp [j]⟩
    obtain ⟨jLift, jConj, hjLift, hjConj⟩ :=
      AbelianDeformRetwistInputs.exists_conjugate_reducingEndomorphism G N G' hadd j φ 2
    obtain ⟨Kprod, Kref, D₉, Pj, Pconj, _, _, _⟩ :=
      AbelianDeformRetwistInputs.exists_mumfordCechData G N hproper G' hadd B jLift jConj L hL
    obtain ⟨F⟩ := AbelianDeformMorphism.nonempty_morphismCover j.left K K
    obtain ⟨w, hw, _, _⟩ := AbelianDeformGluing.smooth_lift_obstruction_eq_zero_iff q hπ hI f A e
    obtain ⟨T, _, _, _, _, _⟩ :=
      AbelianDeformMorphism.scheme_obstruction_natural_for_morphism q hπ hI
        f f j.left (Over.w j) F A A e e w w hw hw
    have hAff {n : ℕ} (s : Fin (n + 1) → K.ι) : IsAffineOpen (inter K.U s) := by
      have : X.IsSeparated := by
        constructor
        rw [← terminal.comp_from f]
        infer_instance
      rw [inter_eq_iInf]
      exact IsAffineOpen.iInf fun a => K.isAffineOpen (s a)
    letI : Smooth P.fibre.hom :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) P.square inferInstance
    letI : IsProper P.fibre.hom :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) P.square inferInstance
    letI : GeometricallyIntegral P.fibre.hom :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @GeometricallyIntegral) P.square inferInstance
    have transport (U : K.ι → X.Opens) (hU : U = K.U) :
        Nonempty (Scheme.Modules.glueOfCocycle
          ((congrArg (fun V : K.ι → X.Opens => Scheme.Modules.UnitCocycle V) hU).mpr g) ≅ L) ↔
        Nonempty (Scheme.Modules.glueOfCocycle g ≅ L) := by
      subst U
      rfl
    have hgL := (transport _ (funext B.preimage)).mp hg
    obtain ⟨κ, hκ⟩ := AbelianDeformPolarisation.polarisation_tangent_equiv_H1 P.fibre P.group
      hcomm₀ ((Scheme.Modules.pullback P.reduction).obj L)
      (Scheme.Modules.IsInvertible.pullback P.reduction hL)
      (AbelianDeformRetwistInputs.twistClosedFibre_isAmpleBySections P L hAmp) g₀
      (by obtain ⟨d₀⟩ := hg₀; obtain ⟨d⟩ := hgL
          exact ⟨d₀ ≪≫ (Scheme.Modules.pullback P.reduction).mapIso d⟩) C
    letI : Module ℂ (RingHom.ker q) := Module.compHom _ (algebraMap ℂ R')
    obtain ⟨Q, T₉, hlog⟩ :=
      AbelianDeformTwistHandoff.line_logDerivative_twist_coordinates π ρ hπ hsmallρ f
        j.left (Over.w j) F T P hMon hcomm₀ A (fun s => hAff s) e B hB g g₀ hg₀ C
        G G' hadd₀ hadd D₉ jLift jConj hjLift 2 hjConj Pj Pconj
    let o := T₉.line (((idealCech N.reduction B.cover).homologyπ 2).hom z)
    obtain ⟨ξ, _, hcancel⟩ :=
      AbelianDeformJointLift.exists_matching_twist_killing_line_obstruction
        LinearMap.id LinearMap.id κ 1 1
        (fun v => by
          change κ v = (1 + 1 : ℂ) • κ v - κ v
          rw [add_smul, one_smul, add_sub_cancel_right])
        o (by rw [AbelianDeformRosati.mixedWedge_id_eq_top_aux]; exact Submodule.mem_top)
    obtain ⟨u, e', N', hu, hchange, _, hN'⟩ :=
      AbelianDeformGluing.smooth_lift_twist_by_H1 q hπ hI f A e he (Q.twist.symm ξ)
    haveI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
    haveI : Surjective σ :=
      AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.specMap_surjective_of_squareZero_kernel
        q hπ hI
    have hproper' : IsProper N'.g :=
      (isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective σ
        N'.pullback).2.2.2.2 inferInstance inferInstance
    letI : IsProper N'.g := hproper'
    obtain ⟨B', hB'⟩ := exists_liftCover_of_realizes hπ hI A e' N' hN'
    have hg' : Nonempty (Scheme.Modules.glueOfCocycle (B'.lineCocycle g) ≅ L) :=
      (transport _ (funext B'.preimage)).mpr hgL
    obtain ⟨t', z', hz', hline'⟩ := exists_line_obstruction_on_marked_cover hπ hI B' g L hg'
    obtain ⟨J, δ, hJ, hδ, ht'⟩ :=
      AbelianDeformLineTwist.line_lift_obstruction_twist q hπ hI f A (fun s => hAff s)
        e e' u hchange B B' hB hB' g t t' z z' hz hz'
    obtain ⟨new, hnew, hnewδ⟩ := hlog u e' hchange B' hB' J hJ δ hδ
    refine ⟨N', hproper', hline'.mp ?_⟩
    apply new.injective
    refine Eq.trans ?_ new.map_zero.symm
    have hξ : Q.twist (((
        derivationCech (f ≫ σ) (RingHom.ker q) K).homologyπ 1).hom u) = ξ :=
      (congrArg (fun x => Q.twist x) hu).trans (Q.twist.apply_symm_apply ξ)
    calc
      new _ = new (_ + _) := congrArg (fun x => new x) ht'
      _ = new _ + new _ := new.map_add _ _
      _ = o + AbelianDeformJointLift.wedgeTwist C.onH
          (Q.twist (((derivationCech (f ≫ σ) (RingHom.ker q) K).homologyπ 1).hom u)) :=
        congrArg₂ (· + ·) (hnew _) hnewδ
      _ = o + AbelianDeformJointLift.wedgeTwist κ.toLinearMap ξ :=
        congrArg₂ (fun m x => o + AbelianDeformJointLift.wedgeTwist m x) hκ.symm hξ
      _ = 0 := hcancel

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
