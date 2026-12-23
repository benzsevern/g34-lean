module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyKunnethSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechNaturalitySteps
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! Body for the Rosati Čech coordinates on the marked twist. The `alternating`
coordinate `x ∧ y ↦ x ⊗ y - y ⊗ x` is built here from Mathlib's alternatization.
The line, product and refinement coordinates come from the ideal Čech comparison of
piece 17a in `rosatiCechCoordinates_markedTwist_idealFields_step`; their three commuting
identities are the private pieces `rosatiCoordinates_coproduct_piece` (through
`coproduct_naturality_step` and `mixedComponent_reducedAddition`),
`rosatiCoordinates_right_piece` and `rosatiCoordinates_left_piece` (the left piece through
`conjugate_onH_one` and the degree-one pullback operators of
`AbelianDeformGeneratorUnit7Coherent`). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLine (idealCech idealPresheaf IdealCechPullback)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism
  RosatiCechCoordinates onLeftFactor onRightFactor)
open AbelianDeformCohomology (alternatingTensor structureCech structureSections CechKunneth
  CechPullback abelian_Cech_kunneth cechPullbackOfCharts cechPullback_onH_comp
  exists_orderedAffineCover_subordinate orderedAffineCover_chart_at
  structureCech_affineRefinement_bijective structureCech_kunneth_pullback_tmul)
open AbelianDeformIdealCechSteps (idealCech_homology_equiv_closedFibre_tensor)
open AbelianDeformGeneratorUnit7Coherent (IsPullbackOperator exists_isPullbackOperator
  isPullbackOperator_id)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- The map `x ∧ y ↦ x ⊗ y - y ⊗ x` from the exterior square to the tensor square,
as the alternatization of `x ↦ (y ↦ x ⊗ y)`. -/
private noncomputable def wedgeTensorMap (W : Type u) [AddCommGroup W] [Module k W] :
    (⋀[k]^2 W) →ₗ[k] W ⊗[k] W :=
  exteriorPower.alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin
    { toFun := fun x =>
        AlternatingMap.ofSubsingleton k W (W ⊗[k] W) (0 : Fin 1) (TensorProduct.mk k W W x)
      map_add' := fun x y => by
        ext v
        simp only [AlternatingMap.ofSubsingleton_apply_apply, add_apply,
          TensorProduct.mk_apply, TensorProduct.add_tmul]
      map_smul' := fun c x => by
        ext v
        simp only [AlternatingMap.ofSubsingleton_apply_apply, smul_apply,
          TensorProduct.mk_apply, TensorProduct.smul_tmul', RingHom.id_apply] })

private theorem wedgeTensorMap_ιMulti {W : Type u} [AddCommGroup W] [Module k W] (x y : W) :
    wedgeTensorMap W (exteriorPower.ιMulti k 2 ![x, y]) = alternatingTensor (k := k) x y := by
  rw [wedgeTensorMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [alternatingTensor, Fin.removeNth, sub_eq_add_neg]

/-- Piece 17a's representative property of a closed-fibre comparison `Θ` in degree `n`: a
cycle whose components are lifts of a closed-fibre cycle times `a` goes to the class of
that cycle tensored with `a`. -/
private def RepresentsClosedFibre (π : R' →ₐ[k] R) {X Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of R')) (i : X ⟶ Y)
    (X₀ : Over (Spec (CommRingCat.of k))) (φ : X₀.left ⟶ X)
    (K : Y.OrderedAffineCover) (K₀ : X₀.left.OrderedAffineCover) (e : K₀.ι ≃ K.ι)
    (hpre : ∀ a, K₀.U a = (φ ≫ i) ⁻¹ᵁ K.U (e a)) (n : ℕ) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ((idealCech i K).homology n ≃ₗ[ℤ]
      (structureCech X₀ K₀).homology n ⊗[k] RingHom.ker (π : R' →+* R)) → Prop :=
  letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  fun Θ => ∀ (z : (structureCech X₀ K₀).cycles n) (w : (idealCech i K).cycles n)
    (a : RingHom.ker (π : R' →+* R))
    (y : ∀ s : Fin (n + 1) → K₀.ι, Γ(Y, inter K.U (e ∘ s))),
    (∀ s, ((φ ≫ i).appLE (inter K.U (e ∘ s)) (inter K₀.U s) (by
        rw [funext hpre,
          AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
        exact le_rfl)).hom (y s) =
      (cechπ K₀.U (structureSections X₀) n s).hom
        (((structureCech X₀ K₀).iCycles n).hom z)) →
    (∀ s, ((cechπ K.U (idealPresheaf i) n (e ∘ s)).hom
        (((idealCech i K).iCycles n).hom w)).val =
      letI := sectionAlg g (inter K.U (e ∘ s))
      y s * algebraMap R' Γ(Y, inter K.U (e ∘ s)) (a : R')) →
    Θ (((idealCech i K).homologyπ n).hom w) =
      ((structureCech X₀ K₀).homologyπ n).hom z ⊗ₜ[k] a

/-- The `(1, 1)` Künneth component of degree-two cohomology of the self-product. -/
private noncomputable def mixedComponent {A : Over (Spec (CommRingCat.of k))}
    {K₀ : A.left.OrderedAffineCover} {Q : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K₀ Q) :
    (structureCech (A ⊗ A) Q).homology 2 →ₗ[k]
      (structureCech A K₀).homology 1 ⊗[k] (structureCech A K₀).homology 1 :=
  DirectSum.component k {p : ℕ × ℕ // p.1 + p.2 = 2}
      (fun ij => (structureCech A K₀).homology ij.val.1 ⊗[k]
        (structureCech A K₀).homology ij.val.2) ⟨(1, 1), rfl⟩ ∘ₗ
    (D.equiv 2).symm.toLinearMap

/-- The closed fibre of the product thickening, as a map into the product of the reduction. -/
private abbrev productFibreMap {ρ : R →+* k} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    {j : X ⟶ X} {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j K) :
    (P.fibre ⊗ P.fibre).left ⟶ pullback f f :=
  pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction σ[ρ]
    P.square.w.symm P.square.w.symm

omit [Algebra k R'] [Algebra k R] in
private theorem lineCover_preimage {ρ : R →+* k} {π : R' →+* R} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) {A : LiftAtlas π f K} {L : MarkedSmoothLift f π}
    (B : LiftCover A L) (a : P.cover.ι) :
    P.cover.U a = (P.reduction ≫ L.reduction) ⁻¹ᵁ B.cover.U (P.index a) := by
  rw [P.preimage a, Scheme.Hom.comp_preimage]
  exact congrArg (P.reduction ⁻¹ᵁ ·) (B.preimage (P.index a)).symm

omit [Algebra k R'] [Algebra k R] in
private theorem fibreChart_le {ρ : R →+* k} {π : R' →+* R} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) {A : LiftAtlas π f K} {L : MarkedSmoothLift f π}
    (B : LiftCover A L) {Z T : Scheme.{u}} (q : Z ⟶ T) (m : T ⟶ L.Y) (m₀ : Z ⟶ P.fibre.left)
    (hm : q ≫ m = m₀ ≫ P.reduction ≫ L.reduction) {V : T.Opens} (c : K.ι)
    (hV : V ≤ m ⁻¹ᵁ B.U c) : q ⁻¹ᵁ V ≤ m₀ ⁻¹ᵁ P.cover.U (P.index.symm c) := by
  rw [P.preimage, Equiv.apply_symm_apply, ← B.preimage c]
  refine (q.preimage_mono hV).trans (le_of_eq ?_)
  change (q ≫ m) ⁻¹ᵁ B.U c = (m₀ ≫ P.reduction ≫ L.reduction) ⁻¹ᵁ B.U c
  rw [hm]

private theorem inter_isAffineOpen {S₀ : Type u} [CommRing S₀] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of S₀)) [IsSeparated g] (K : Y.OrderedAffineCover)
    {m : ℕ} (s : Fin (m + 1) → K.ι) : IsAffineOpen (inter K.U s) := by
  have : Y.IsSeparated := by
    constructor
    rw [← terminal.comp_from g]
    infer_instance
  rw [inter_eq_iInf]
  exact IsAffineOpen.iInf fun a => K.isAffineOpen (s a)

private theorem markedLift_isSeparated (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (L : MarkedSmoothLift f (π : R' →+* R)) : IsSeparated L.g := by
  have hle : RingHom.ker (π : R' →+* R) ≤ RingHom.ker (ρ.comp π : R' →+* k) := fun x hx => by
    simp_all [RingHom.mem_ker]
  have hsq : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono_right hle).trans hsmall.le)
  have : IsClosedImmersion σ[(π : R' →+* R)] :=
    IsClosedImmersion.spec_of_surjective _ fun y => hπ y
  have : Surjective σ[(π : R' →+* R)] :=
    AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.specMap_surjective_of_squareZero_kernel
      _ hπ hsq
  exact (isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
    σ[(π : R' →+* R)] L.pullback).2.2.1 inferInstance

/-- The `(1, 1)` component of a pure tensor of factor pullbacks in the degree-two Künneth sum
is the tensor of the degree-one pullbacks applied to the `(1, 1)` component. -/
private theorem component_lof_onH_tmul {A : Over (Spec (CommRingCat.of k))}
    {K L : A.left.OrderedAffineCover} {φ ψ : A ⟶ A}
    (Fφ : CechPullback φ K L) (Fψ : CechPullback ψ K L)
    (ij : {p : ℕ × ℕ // p.1 + p.2 = 2})
    (x : (structureCech A K).homology ij.val.1) (y : (structureCech A K).homology ij.val.2) :
    DirectSum.component k {p : ℕ × ℕ // p.1 + p.2 = 2}
        (fun ij => (structureCech A L).homology ij.val.1 ⊗[k]
          (structureCech A L).homology ij.val.2) ⟨(1, 1), rfl⟩
        (DirectSum.lof k {p : ℕ × ℕ // p.1 + p.2 = 2}
          (fun ij => (structureCech A L).homology ij.val.1 ⊗[k]
            (structureCech A L).homology ij.val.2) ij
          (Fφ.onH ij.val.1 x ⊗ₜ[k] Fψ.onH ij.val.2 y)) =
      TensorProduct.map (Fφ.onH 1) (Fψ.onH 1)
        (DirectSum.component k {p : ℕ × ℕ // p.1 + p.2 = 2}
          (fun ij => (structureCech A K).homology ij.val.1 ⊗[k]
            (structureCech A K).homology ij.val.2) ⟨(1, 1), rfl⟩
          (DirectSum.lof k {p : ℕ × ℕ // p.1 + p.2 = 2}
            (fun ij => (structureCech A K).homology ij.val.1 ⊗[k]
              (structureCech A K).homology ij.val.2) ij (x ⊗ₜ[k] y))) := by
  by_cases h : ij = ⟨(1, 1), rfl⟩
  · subst h
    rw [DirectSum.component.lof_self, DirectSum.component.lof_self, TensorProduct.map_tmul]
  · rw [DirectSum.component.of, DirectSum.component.of, dite_eq_right h, dite_eq_right h, map_zero]

/-- A self-map `u` of the self-product covering `φ` and `ψ` acts on the `(1, 1)` Künneth
component by the tensor of the degree-one factor pullbacks. -/
private theorem mixedComponent_onH_tmul {A : Over (Spec (CommRingCat.of k))}
    {K L : A.left.OrderedAffineCover} {Q Q' : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K Q) (E : CechKunneth A L Q') {φ ψ : A ⟶ A} {u : A ⊗ A ⟶ A ⊗ A}
    (hu₁ : u ≫ CartesianMonoidalCategory.fst A A = CartesianMonoidalCategory.fst A A ≫ φ)
    (hu₂ : u ≫ CartesianMonoidalCategory.snd A A = CartesianMonoidalCategory.snd A A ≫ ψ)
    (Fφ : CechPullback φ K L) (Fψ : CechPullback ψ K L) (F : CechPullback u Q Q')
    (y : (structureCech (A ⊗ A) Q).homology 2) :
    mixedComponent E (F.onH 2 y) =
      TensorProduct.map (Fφ.onH 1) (Fψ.onH 1) (mixedComponent D y) := by
  obtain ⟨w, rfl⟩ := (D.equiv 2).surjective y
  have hlin : mixedComponent E ∘ₗ F.onH 2 ∘ₗ (D.equiv 2).toLinearMap =
      TensorProduct.map (Fφ.onH 1) (Fψ.onH 1) ∘ₗ mixedComponent D ∘ₗ
        (D.equiv 2).toLinearMap := by
    apply DirectSum.linearMap_ext
    intro ij
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [structureCech_kunneth_pullback_tmul A D E hu₁ hu₂ Fφ Fψ F]
    simp only [mixedComponent, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact component_lof_onH_tmul Fφ Fψ ij a b
  exact LinearMap.congr_fun hlin w

/-- A self-map `u` of the self-product covering `φ` and `ψ`, whose degree-one factor
pullbacks are `Tφ` and `Tψ` after the refinement `pI`, acts on the `(1, 1)` Künneth
component by `Tφ ⊗ Tψ`. -/
private theorem mixedComponent_onH {A : Over (Spec (CommRingCat.of k))} [IsSeparated A.hom]
    {K Kr : A.left.OrderedAffineCover} {Q Q' : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K Q) (E : CechKunneth A K Q') {φ ψ : A ⟶ A} {u : A ⊗ A ⟶ A ⊗ A}
    (hu₁ : u ≫ CartesianMonoidalCategory.fst A A = CartesianMonoidalCategory.fst A A ≫ φ)
    (hu₂ : u ≫ CartesianMonoidalCategory.snd A A = CartesianMonoidalCategory.snd A A ≫ ψ)
    (pI : CechPullback (𝟙 A) K Kr) (Fφ : CechPullback φ K Kr) (Fψ : CechPullback ψ K Kr)
    (Tφ Tψ : (structureCech A K).homology 1 →ₗ[k] (structureCech A K).homology 1)
    (hTφ : ∀ w, pI.onH 1 (Tφ w) = Fφ.onH 1 w) (hTψ : ∀ w, pI.onH 1 (Tψ w) = Fψ.onH 1 w)
    (F₀ : CechPullback u Q Q') (y : (structureCech (A ⊗ A) Q).homology 2) :
    mixedComponent E (F₀.onH 2 y) = TensorProduct.map Tφ Tψ (mixedComponent D y) := by
  obtain ⟨M, hM⟩ := exists_orderedAffineCover_subordinate Q'
    (fun p : Q'.ι × Kr.ι × Kr.ι => Q'.U p.1 ⊓
      (CartesianMonoidalCategory.fst A A).left ⁻¹ᵁ Kr.U p.2.1 ⊓
      (CartesianMonoidalCategory.snd A A).left ⁻¹ᵁ Kr.U p.2.2) (by
      intro x
      obtain ⟨a, ha⟩ := orderedAffineCover_chart_at Q' x
      obtain ⟨b, hb⟩ :=
        orderedAffineCover_chart_at Kr ((CartesianMonoidalCategory.fst A A).left x)
      obtain ⟨c, hc⟩ :=
        orderedAffineCover_chart_at Kr ((CartesianMonoidalCategory.snd A A).left x)
      exact ⟨(a, b, c), TopologicalSpace.Opens.mem_inf.mpr
        ⟨TopologicalSpace.Opens.mem_inf.mpr ⟨ha, hb⟩, hc⟩⟩)
  choose ch hch using hM
  let R : CechPullback (𝟙 (A ⊗ A)) Q' M := cechPullbackOfCharts (𝟙 (A ⊗ A)) Q' M
    (fun m => (ch m).1) fun m => (hch m).trans (inf_le_left.trans inf_le_left)
  let T : CechPullback u Q M := cechPullbackOfCharts u Q M (fun m => F₀.chart (ch m).1)
    fun m => ((hch m).trans (inf_le_left.trans inf_le_left)).trans (F₀.mapsTo _)
  obtain ⟨E'⟩ := abelian_Cech_kunneth A Kr M
    (fun m => ⟨(ch m).2.1, (hch m).trans (inf_le_left.trans inf_le_right)⟩)
    (fun m => ⟨(ch m).2.2, (hch m).trans inf_le_right⟩)
  have hR := mixedComponent_onH_tmul E E' (u := 𝟙 (A ⊗ A)) (by simp) (by simp) pI pI R
  have hT := mixedComponent_onH_tmul D E' hu₁ hu₂ Fφ Fψ T
  have hbij := structureCech_affineRefinement_bijective A pI 1 one_pos
  apply TensorProduct.map_injective_of_flat_flat (pI.onH 1) (pI.onH 1) hbij.1 hbij.1
  rw [← hR, ← cechPullback_onH_comp F₀ R T (Category.id_comp u).symm, hT,
    ← LinearMap.comp_apply (TensorProduct.map (pI.onH 1) (pI.onH 1)), ← TensorProduct.map_comp,
    show pI.onH 1 ∘ₗ Tφ = Fφ.onH 1 from LinearMap.ext hTφ,
    show pI.onH 1 ∘ₗ Tψ = Fψ.onH 1 from LinearMap.ext hTψ]

/-- One instance of the naturality of piece 17a for the coproduct piece: an ideal Čech pullback
`F` along `h` from the lift's cover to the product cover, matched on the closed fibre by `h₀`,
acts through a closed-fibre pullback along `h₀`. -/
private theorem coproduct_naturality_step (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (j : X ⟶ X) {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod : (pullback L.g L.g).OrderedAffineCover}
    (K₀prod : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eprod : K₀prod.ι ≃ Kprod.ι)
    (hK₀prod : ∀ a, K₀prod.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kprod.U (eprod a))
    {h : pullback L.g L.g ⟶ L.Y} (hg : h ≫ L.g = pullback.fst L.g L.g ≫ L.g)
    (F : IdealCechPullback L.reduction (markedTwistMumfordThickening L G G' hadd).productReduction
      h B.cover Kprod)
    (h₀ : P.fibre ⊗ P.fibre ⟶ P.fibre)
    (hh₀ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫ h =
      h₀.left ≫ P.reduction ≫ L.reduction) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θl : (idealCech L.reduction B.cover).homology 2 ≃ₗ[ℤ]
        (structureCech P.fibre P.cover).homology 2 ⊗[k] RingHom.ker (π : R' →+* R))
      (Θp : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kprod).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀prod).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R)),
      RepresentsClosedFibre π L.g L.reduction P.fibre P.reduction B.cover P.cover P.index
        (lineCover_preimage P B) 2 Θl →
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kprod K₀prod eprod hK₀prod 2 Θp →
      ∃ F₀ : CechPullback h₀ P.cover K₀prod,
        ∀ x, Θp (F.onH 2 x) = TensorProduct.map (F₀.onH 2) LinearMap.id (Θl x) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θl Θp hΘl hΘp
  have : IsSeparated L.g := markedLift_isSeparated π ρ hπ hsmall f L
  have : Smooth L.g := L.smooth
  let F₀ : CechPullback h₀ P.cover K₀prod := cechPullbackOfCharts h₀ P.cover K₀prod
    (fun a => P.index.symm (F.chart (eprod a))) fun a => by
      rw [hK₀prod a]
      exact fibreChart_le P B _ _ _ hh₀ _ (F.mapsTo (eprod a))
  exact ⟨F₀, AbelianDeformIdealCechSteps.idealCech_homology_equiv_closedFibre_tensor_naturality
    π ρ hsmall f L.g L.reduction L.pullback P.fibre P.reduction P.square B.cover
    (fun s => inter_isAffineOpen L.g B.cover s) P.cover P.index (lineCover_preimage P B)
    (pullback.fst L.g L.g ≫ L.g) (markedTwistMumfordThickening L G G' hadd).productReduction
    (P.fibre ⊗ P.fibre) (productFibreMap P) Kprod K₀prod eprod hK₀prod hg F
    (hh₀.symm.trans (Category.assoc _ _ _)) F₀ (fun a => P.index.apply_symm_apply _) 2
    Θl Θp hΘl hΘp⟩

/-- The exterior-square identification of degree two, read on the `(1, 1)` Künneth component:
for any pullback `m` along the group law, the reduced addition pullback of a degree-two class is
the alternating map applied to its wedge (`abelian_H2_eq_exteriorSquare_H1`). -/
private theorem mixedComponent_reducedAddition [CharZero k]
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A] [Smooth A.hom]
    [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {Q : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K Q) (m : CechPullback μ[A] K Q)
    (alternating : (⋀[k]^2 ((structureCech A K).homology 1)) →ₗ[k]
      (structureCech A K).homology 1 ⊗[k] (structureCech A K).homology 1)
    (halt : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
      alternatingTensor (k := k) x y) :
    ∃ e : (⋀[k]^2 ((structureCech A K).homology 1)) ≃ₗ[k] (structureCech A K).homology 2,
      ∀ w, mixedComponent D (m.onH 2 w - D.first.onH 2 w - D.second.onH 2 w) =
        alternating (e.symm w) := by
  obtain ⟨Kd, hKd⟩ := exists_orderedAffineCover_subordinate K
    (fun p : K.ι × K.ι => K.U p.1 ⊓ (AbelianDeformCohomology.double A).left ⁻¹ᵁ K.U p.2) (by
      intro x
      obtain ⟨a₁, ha₁⟩ := orderedAffineCover_chart_at K x
      obtain ⟨a₂, ha₂⟩ :=
        orderedAffineCover_chart_at K ((AbelianDeformCohomology.double A).left x)
      exact ⟨(a₁, a₂), TopologicalSpace.Opens.mem_inf.mpr ⟨ha₁, ha₂⟩⟩)
  choose ch hch using hKd
  obtain ⟨e, he, -⟩ := AbelianDeformCohomology.abelian_H2_eq_exteriorSquare_H1 A K Q Kd D m
    (cechPullbackOfCharts (AbelianDeformCohomology.double A) K Kd (fun i => (ch i).2)
      fun i => (hch i).trans inf_le_right)
    (cechPullbackOfCharts (𝟙 A) K Kd (fun i => (ch i).1) fun i => (hch i).trans inf_le_left)
  have hlin : mixedComponent D ∘ₗ (m.onH 2 - D.first.onH 2 - D.second.onH 2) ∘ₗ
      e.toLinearMap = alternating := by
    apply exteriorPower.linearMap_ext
    ext v
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearEquiv.coe_coe]
    rw [hv, (he (v 0) (v 1)).2, halt]
    simp only [mixedComponent, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, DirectSum.component.lof_self]
  refine ⟨e, fun w => ?_⟩
  have h := LinearMap.congr_fun hlin (e.symm w)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h
  exact h

-- Three applications of `coproduct_naturality_step` and the exterior-square identity elaborate
-- in one declaration; with both split out as helpers it still measured above the default
set_option maxHeartbeats 400000 in
/-- Piece of `rosatiCechCoordinates_markedTwist_idealFields_step`: the coproduct identity. For
comparisons with piece 17a's representative property on the lift's cover and on the product cover,
and Künneth data of the closed fibre on the product cover, an identification of the exterior square
with degree two makes the reduced coproduct the alternating map on the `(1, 1)` component. Fill
route: the naturality of piece 17a for `D₉.addition`, `D₉.firstProjection`, `D₉.secondProjection`
with the closed-fibre pullbacks along `μ` and the two projections, then
`abelian_H2_eq_exteriorSquare_H1` on wedges. -/
private theorem rosatiCoordinates_coproduct_piece
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (K₀prod : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eprod : K₀prod.ι ≃ Kprod.ι)
    (hK₀prod : ∀ a, K₀prod.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kprod.U (eprod a))
    (D : CechKunneth P.fibre P.cover K₀prod)
    (alternating : (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) →ₗ[k]
      (structureCech P.fibre P.cover).homology 1 ⊗[k] (structureCech P.fibre P.cover).homology 1)
    (halt : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
      alternatingTensor (k := k) x y) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θl : (idealCech L.reduction B.cover).homology 2 ≃ₗ[ℤ]
        (structureCech P.fibre P.cover).homology 2 ⊗[k] RingHom.ker (π : R' →+* R))
      (Θp : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kprod).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀prod).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R)),
      RepresentsClosedFibre π L.g L.reduction P.fibre P.reduction B.cover P.cover P.index
        (lineCover_preimage P B) 2 Θl →
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kprod K₀prod eprod hK₀prod 2 Θp →
      ∃ eH2 : (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) ≃ₗ[k]
          (structureCech P.fibre P.cover).homology 2,
        ∀ z, TensorProduct.map (mixedComponent D) LinearMap.id (Θp (D₉.reducedCoproduct z)) =
          TensorProduct.map alternating LinearMap.id
            (TensorProduct.congr eH2.symm (LinearEquiv.refl k _) (Θl z)) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θl Θp hΘl hΘp
  -- The group structure of `P.fibre` is kept opaque after reading off its multiplication.
  obtain ⟨_, _, hμ⟩ : ∃ (_ : GrpObj P.fibre) (_ : IsCommMonObj P.fibre),
      (μ[P.fibre]).left = Polarisation.addMor P.fibre.hom P.group := by
    let _ : GrpObj P.fibre := P.group.grpObjOverMk
    exact ⟨inferInstance,
      P.group.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y => hcomm t x y,
      congrArg Subtype.val P.group.grpObjOverMk_mul_eq⟩
  have : Smooth P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @Smooth) P.square inferInstance
  have : IsProper P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) P.square inferInstance
  have : GeometricallyIntegral P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) P.square inferInstance
  have hmμ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      Polarisation.addMor L.g G' = (μ[P.fibre]).left ≫ P.reduction ≫ L.reduction := by
    rw [hμ, Category.assoc]
    have e₁ := congrArg (productFibreMap P ≫ ·) hadd
    have e₂ := congrArg (· ≫ L.reduction) hadd₀
    simp only [Category.assoc] at e₁ e₂
    exact e₁.trans e₂
  have hm₁ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.fst L.g L.g =
      (CartesianMonoidalCategory.fst P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.fst L.g L.g = pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  have hm₂ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.snd L.g L.g =
      (CartesianMonoidalCategory.snd P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.snd L.g L.g = pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  -- The three closed-fibre pullbacks come opaque out of `coproduct_naturality_step`, so that
  -- rewriting with them never unfolds the group law of `P.fibre`.
  obtain ⟨Fμ, hnatμ⟩ := coproduct_naturality_step π ρ hπ hsmall f j P A B G G' hadd K₀prod
    eprod hK₀prod (Polarisation.addMor_over L.g G') D₉.addition μ[P.fibre] hmμ Θl Θp hΘl hΘp
  obtain ⟨Ffst, hnat₁⟩ := coproduct_naturality_step π ρ hπ hsmall f j P A B G G' hadd K₀prod
    eprod hK₀prod rfl D₉.firstProjection (CartesianMonoidalCategory.fst P.fibre P.fibre) hm₁
    Θl Θp hΘl hΘp
  obtain ⟨Fsnd, hnat₂⟩ := coproduct_naturality_step π ρ hπ hsmall f j P A B G G' hadd K₀prod
    eprod hK₀prod (pullback.condition (f := L.g) (g := L.g)).symm D₉.secondProjection
    (CartesianMonoidalCategory.snd P.fibre P.fibre) hm₂ Θl Θp hΘl hΘp
  rw [AbelianDeformCohomology.structureCech_pullback_chartIndependent Ffst D.first 2] at hnat₁
  rw [AbelianDeformCohomology.structureCech_pullback_chartIndependent Fsnd D.second 2] at hnat₂
  obtain ⟨eH2, hmix⟩ := mixedComponent_reducedAddition D Fμ alternating halt
  refine ⟨eH2, fun z => ?_⟩
  simp only [MumfordCechData.reducedCoproduct, LinearMap.sub_apply, map_sub, hnatμ, hnat₁,
    hnat₂]
  generalize Θl z = t
  induction t using TensorProduct.inductionOn with
  | tmul w a =>
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.id_apply, ← hmix w, map_sub, TensorProduct.sub_tmul]
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]
    abel

/-- Piece of `rosatiCechCoordinates_markedTwist_idealFields_step`: the right identity.
The pullback `Pj` by the lifted endomorphism on the right factor acts on the `(1, 1)`
component by `P.U` on the second factor. Fill route: the naturality of piece
17a for `Pj` with the closed-fibre pullback along `𝟙 × generator`, then
`structureCech_kunneth_pullback_tmul` and `P.U_on_refinement`. -/
private theorem rosatiCoordinates_right_piece
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (j : X ⟶ X) {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (L : MarkedSmoothLift f (π : R' →+* R))
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (jLift : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (K₀prod : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eprod : K₀prod.ι ≃ Kprod.ι)
    (hK₀prod : ∀ a, K₀prod.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kprod.U (eprod a))
    (K₀ref : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eref : K₀ref.ι ≃ Kref.ι)
    (hK₀ref : ∀ a, K₀ref.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kref.U (eref a))
    (D : CechKunneth P.fibre P.cover K₀prod) (E : CechKunneth P.fibre P.cover K₀ref) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θp : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kprod).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀prod).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R))
      (Θr : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kref).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀ref).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R)),
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kprod K₀prod eprod hK₀prod 2 Θp →
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kref K₀ref eref hK₀ref 2 Θr →
      ∀ z, TensorProduct.map (mixedComponent E) LinearMap.id (Θr (Pj.onH 2 z)) =
        TensorProduct.map (TensorProduct.map LinearMap.id P.U) LinearMap.id
          (TensorProduct.map (mixedComponent D) LinearMap.id (Θp z)) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θp Θr hΘp hΘr z
  have : IsSeparated L.g := markedLift_isSeparated π ρ hπ hsmall f L
  have : Smooth L.g := L.smooth
  have : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have hiprod : IsPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g) σ[(π : R' →+* R)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback L.g L.g σ[(π : R' →+* R)] f f
      L.reduction L.reduction L.pullback L.pullback
  have hφprod : IsPullback (productFibreMap P) (P.fibre ⊗ P.fibre).hom
      (pullback.fst f f ≫ f) σ[(ρ : R →+* k)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback f f σ[(ρ : R →+* k)]
      P.fibre.hom P.fibre.hom P.reduction P.reduction P.square P.square
  have hm₁ : productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.fst L.g L.g =
      (CartesianMonoidalCategory.fst P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.fst L.g L.g = pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  have hm₂ : productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.snd L.g L.g =
      (CartesianMonoidalCategory.snd P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.snd L.g L.g = pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  let h₀ : P.fibre ⊗ P.fibre ⟶ P.fibre ⊗ P.fibre := P.fibre ◁ P.generator
  have hu₁ : h₀ ≫ CartesianMonoidalCategory.fst P.fibre P.fibre =
      CartesianMonoidalCategory.fst P.fibre P.fibre ≫ 𝟙 P.fibre := by
    rw [Category.comp_id]
    exact CartesianMonoidalCategory.whiskerLeft_fst _ _
  have hu₂ : h₀ ≫ CartesianMonoidalCategory.snd P.fibre P.fibre =
      CartesianMonoidalCategory.snd P.fibre P.fibre ≫ P.generator :=
    CartesianMonoidalCategory.whiskerLeft_snd _ _
  have hright : onRightFactor L.g jLift.lifted jLift.lifted_over ≫ pullback.fst L.g L.g =
      pullback.fst L.g L.g := pullback.lift_fst _ _ _
  have hright₂ : onRightFactor L.g jLift.lifted jLift.lifted_over ≫ pullback.snd L.g L.g =
      pullback.snd L.g L.g ≫ jLift.lifted := pullback.lift_snd _ _ _
  have hred : L.reduction ≫ jLift.lifted = j ≫ L.reduction := by
    rw [← hjLift]
    exact jLift.reduces
  have hh₀ : h₀.left ≫ productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction =
      productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
        onRightFactor L.g jLift.lifted jLift.lifted_over := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hright]
      rw [hm₁, ← Category.assoc h₀.left, ← Over.comp_left, hu₁, Category.comp_id]
    · simp only [Category.assoc, hright₂]
      rw [hm₂, reassoc_of% hm₂, hred, ← reassoc_of% P.reduces, ← Category.assoc h₀.left,
        ← Over.comp_left, hu₂, Over.comp_left, Category.assoc]
  let F₀ : CechPullback h₀ K₀prod K₀ref := cechPullbackOfCharts h₀ K₀prod K₀ref
    (fun a => eprod.symm (Pj.chart (eref a))) fun a => by
      rw [hK₀ref a, hK₀prod, Equiv.apply_symm_apply]
      have hle := (productFibreMap P ≫
        (markedTwistMumfordThickening L G G' hadd).productReduction).preimage_mono
          (Pj.mapsTo (eref a))
      rw [← Scheme.Hom.comp_preimage, Category.assoc, ← hh₀] at hle
      exact hle
  have hg : onRightFactor L.g jLift.lifted jLift.lifted_over ≫ pullback.fst L.g L.g ≫ L.g =
      pullback.fst L.g L.g ≫ L.g := by
    rw [← Category.assoc, hright]
  have hnat := AbelianDeformIdealCechSteps.idealCech_homology_equiv_closedFibre_tensor_naturality
    π ρ hsmall (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g)
    (markedTwistMumfordThickening L G G' hadd).productReduction hiprod (P.fibre ⊗ P.fibre)
    (productFibreMap P) hφprod Kprod
    (fun s => inter_isAffineOpen (pullback.fst L.g L.g ≫ L.g) Kprod s) K₀prod eprod hK₀prod
    (pullback.fst L.g L.g ≫ L.g) (markedTwistMumfordThickening L G G' hadd).productReduction
    (P.fibre ⊗ P.fibre) (productFibreMap P) Kref K₀ref eref hK₀ref hg Pj hh₀ F₀
    (fun a => eprod.apply_symm_apply _) 2 Θp Θr hΘp hΘr z
  rw [hnat]
  generalize Θp z = t
  induction t using TensorProduct.inductionOn with
  | tmul y a =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [mixedComponent_onH D E hu₁ hu₂ P.pullIdentity P.pullIdentity P.pullGenerator
      LinearMap.id P.U (fun _ => rfl) P.U_on_refinement F₀ y]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra k R] in
/-- Post-composition with a cartesian reduction carries the closed-fibre group law to the
group law over the base: if `g` lifts `j`, then `(𝟙 ^ b * g⁻¹) ≫ red = red ≫ (𝟙 ^ b * j⁻¹)`. -/
private theorem reduction_zpow_mul_inv {ρ : R →+* k} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    {red : Y ⟶ X} (sq : IsPullback red p f σ[ρ]) (G₀ : RelativeGroupLaw k p)
    (G : RelativeGroupLaw R f)
    (hadd₀ : pullback.map p p f f red red σ[ρ] sq.w.symm sq.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor p G₀ ≫ red)
    {j : X ⟶ X} (hj : j ≫ f = f) (g : Over.mk p ⟶ Over.mk p) (hg : g.left ≫ red = red ≫ j)
    (b : ℤ) :
    (letI := G₀.grpObjOverMk; ((𝟙 (Over.mk p)) ^ b * g⁻¹).left) ≫ red =
      red ≫ (letI := G.grpObjOverMk; ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left) := by
  have key : ∀ {S : Type u} [CommRing S] {Z : Scheme.{u}} {q : Z ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S q) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
      (x y : NeronModelInfra.SchemeHomOver t q),
      (L.mul t x y).1 = pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ Polarisation.addMor q L := by
    intro S _ Z q L T t x y
    have hψ : pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ (pullback.fst q q ≫ q) = t := by
      rw [pullback.lift_fst_assoc]
      exact x.2
    have hnat := L.mul_natural (pullback.fst q q ≫ q) t
      (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
      ⟨pullback.fst q q, rfl⟩ ⟨pullback.snd q q, pullback.condition.symm⟩
    have h₁ : schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
        (⟨pullback.fst q q, rfl⟩ : NeronModelInfra.SchemeHomOver (pullback.fst q q ≫ q) q) = x :=
      Subtype.ext (pullback.lift_fst _ _ _)
    have h₂ : schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
        (⟨pullback.snd q q, pullback.condition.symm⟩ :
          NeronModelInfra.SchemeHomOver (pullback.fst q q ≫ q) q) = y :=
      Subtype.ext (pullback.lift_snd _ _ _)
    rw [h₁, h₂] at hnat
    exact (congrArg Subtype.val hnat).symm
  have hlm : ∀ {W : Scheme.{u}} (a b : W ⟶ Y) (w : a ≫ p = b ≫ p),
      pullback.lift a b w ≫ pullback.map p p f f red red σ[ρ] sq.w.symm sq.w.symm =
        pullback.lift (a ≫ red) (b ≫ red)
          (by rw [Category.assoc, Category.assoc, sq.w, reassoc_of% w]) := by
    intro W a b w
    apply pullback.hom_ext <;> simp [pullback.map]
  let := G₀.grpObjOverMk
  let := G.grpObjOverMk
  let r : Over.mk (p ≫ σ[ρ]) ⟶ Over.mk f := Over.homMk red sq.w
  let Ψ : (Over.mk f ⟶ Over.mk f) →* (Over.mk (p ≫ σ[ρ]) ⟶ Over.mk f) :=
    MonoidHom.mk' (fun h => r ≫ h) fun h h' => MonObj.comp_mul r h h'
  let Φ : (Over.mk p ⟶ Over.mk p) →* (Over.mk (p ≫ σ[ρ]) ⟶ Over.mk f) :=
    MonoidHom.mk' (fun h => Over.homMk (h.left ≫ red) (by
      have hw := Over.w h
      simp only [Over.mk_hom] at hw ⊢
      rw [Category.assoc, sq.w, reassoc_of% hw])) fun h h' => by
      apply (overHomEquivSchemeHomOver (Over.mk (p ≫ σ[ρ])) f).injective
      rw [G.overHomEquivSchemeHomOver_mul]
      apply Subtype.ext
      rw [key]
      have hmul : (h * h').left =
          pullback.lift (f := p) (g := p) h.left h'.left ((Over.w h).trans (Over.w h').symm) ≫
            Polarisation.addMor p G₀ :=
        (congrArg Subtype.val (G₀.overHomEquivSchemeHomOver_mul (Over.mk p) h h')).trans
          (key G₀ _ _ _)
      change (h * h').left ≫ red = _
      rw [hmul, Category.assoc, ← hadd₀, ← Category.assoc]
      exact congrArg (· ≫ Polarisation.addMor f G)
        (hlm h.left h'.left ((Over.w h).trans (Over.w h').symm))
  have h₁ : Φ (𝟙 (Over.mk p)) = Ψ (𝟙 (Over.mk f)) :=
    Over.OverMorphism.ext (by simp [Φ, Ψ, r])
  have h₂ : Φ g = Ψ (Over.homMk j hj) := Over.OverMorphism.ext (by simp [Φ, Ψ, r, hg])
  have hΦΨ : Φ ((𝟙 (Over.mk p)) ^ b * g⁻¹) =
      Ψ ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹) := by
    rw [map_mul, map_mul, map_zpow, map_zpow, map_inv, map_inv, h₁, h₂]
  exact congrArg (fun φ => φ.left) hΦΨ

/-- The endomorphism `1` of a commutative group pulls back by zero in degree one. -/
private theorem isPullbackOperator_one [CharZero k] {A : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [IsCommMonObj A] [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (K : A.left.OrderedAffineCover) : IsPullbackOperator K (1 : A ⟶ A) 0 := by
  obtain ⟨T, hT⟩ := exists_isPullbackOperator K (1 : A ⟶ A)
  have h₂ := hT.mul hT
  rw [one_mul] at h₂
  have h₀ : T = 0 := add_left_cancel ((hT.unique h₂).symm.trans (add_zero T).symm)
  exact h₀ ▸ hT

/-- The pointwise inverse pulls back by the negative operator in degree one. -/
private theorem isPullbackOperator_inv [CharZero k] {A : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [IsCommMonObj A] [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {g : A ⟶ A}
    {T : (structureCech A K).homology 1 →ₗ[k] (structureCech A K).homology 1}
    (hg : IsPullbackOperator K g T) : IsPullbackOperator K g⁻¹ (-T) := by
  obtain ⟨T', hT'⟩ := exists_isPullbackOperator K g⁻¹
  have h₂ := hT'.mul hg
  rw [inv_mul_cancel] at h₂
  have h₀ : T' = -T := eq_neg_of_add_eq_zero_left (h₂.unique (isPullbackOperator_one K))
  exact h₀ ▸ hT'

/-- Integer powers for the pointwise group law pull back by integer multiples in degree one. -/
private theorem isPullbackOperator_zpow [CharZero k] {A : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [IsCommMonObj A] [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {g : A ⟶ A}
    {T : (structureCech A K).homology 1 →ₗ[k] (structureCech A K).homology 1}
    (hg : IsPullbackOperator K g T) (n : ℤ) : IsPullbackOperator K (g ^ n) ((n : k) • T) := by
  refine Int.induction_on n ?_ (fun i ih => ?_) fun i ih => ?_
  · rw [zpow_zero, Int.cast_zero, zero_smul]
    exact isPullbackOperator_one K
  · rw [zpow_add_one, Int.cast_add, Int.cast_one, add_smul, one_smul]
    exact ih.mul hg
  · rw [zpow_sub_one, Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg]
    exact ih.mul (isPullbackOperator_inv hg)

omit [Algebra k R] in
/-- Helper of `rosatiCoordinates_left_piece`: a closed-fibre lift `c` of `[b] − j`
acts on degree-one cohomology by `b − P.U`, after any refinement. Fill route:
`c = 𝟙 ^ b * P.generator⁻¹` in `P.group` (uniqueness of the lift through `P.square`, with
`hadd₀` making the reduction a group homomorphism on points), then additivity of degree-one
pullbacks (`abelian_Cech_degreeOne_pullbacks`, `cechPullback_onH_comp`), vanishing of the
pullback along a constant map (`structureCech_homology_subsingleton_of_card_le`) and
`P.U_on_refinement`. -/
private theorem conjugate_onH_one [CharZero k] {ρ : R →+* k} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f] [IsProper f] [GeometricallyIntegral f]
    {j : X ⟶ X} (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (hcomm : P.group.IsCommutative)
    (G : RelativeGroupLaw R f)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (b : ℤ) (original : X ⟶ X)
    (horig : letI := G.grpObjOverMk
      original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (c : P.fibre ⟶ P.fibre) (hc : c.left ≫ P.reduction = P.reduction ≫ original)
    {Kr : P.fibre.left.OrderedAffineCover} (pI : CechPullback (𝟙 P.fibre) P.cover Kr)
    (Fc : CechPullback c P.cover Kr) (w : (structureCech P.fibre P.cover).homology 1) :
    pI.onH 1 (((b : k) • LinearMap.id - P.U :
      (structureCech P.fibre P.cover).homology 1 →ₗ[k]
        (structureCech P.fibre P.cover).homology 1) w) = Fc.onH 1 w := by
  let : GrpObj (Over.mk P.fibre.hom) := P.group.grpObjOverMk
  have : IsCommMonObj (Over.mk P.fibre.hom) :=
    P.group.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y => hcomm t x y
  have : Smooth (Over.mk P.fibre.hom).hom :=
    MorphismProperty.of_isPullback (P := @Smooth) P.square inferInstance
  have : IsProper (Over.mk P.fibre.hom).hom :=
    MorphismProperty.of_isPullback (P := @IsProper) P.square inferInstance
  have : GeometricallyIntegral (Over.mk P.fibre.hom).hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) P.square inferInstance
  subst horig
  let gen : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom := P.generator
  have hceq : (c : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom) =
      (𝟙 (Over.mk P.fibre.hom)) ^ b * gen⁻¹ := by
    apply Over.OverMorphism.ext
    apply P.square.hom_ext
    · exact hc.trans
        (reduction_zpow_mul_inv P.square P.group G hadd₀ hj gen P.reduces b).symm
    · exact (Over.w c).trans (Over.w _).symm
  have hU : IsPullbackOperator (X := Over.mk P.fibre.hom) P.cover gen P.U := by
    obtain ⟨T, hT⟩ := exists_isPullbackOperator (X := Over.mk P.fibre.hom) P.cover gen
    have hTU : T = P.U := LinearMap.ext fun x =>
      (structureCech_affineRefinement_bijective (Over.mk P.fibre.hom) P.pullIdentity 1
        one_pos).1 ((hT _ P.pullGenerator P.pullIdentity x).symm.trans
          (P.U_on_refinement x).symm)
    exact hTU ▸ hT
  have hfin : IsPullbackOperator (X := Over.mk P.fibre.hom) P.cover c
      ((b : k) • LinearMap.id - P.U) := by
    rw [hceq, sub_eq_add_neg]
    exact (isPullbackOperator_zpow
      (isPullbackOperator_id (X := Over.mk P.fibre.hom) P.cover) b).mul
        (isPullbackOperator_inv hU)
  exact (hfin Kr Fc pI w).symm

/-- Piece of `rosatiCechCoordinates_markedTwist_idealFields_step`: the left identity.
The pullback `Pconj` by the lifted `[b] - j` on the left factor acts on the `(1, 1)`
component by `b - P.U` on the first factor. Fill route: the naturality of
piece 17a for `Pconj` with the closed-fibre pullback along `([b] − generator) × 𝟙`, then
`structureCech_kunneth_pullback_tmul`, `abelian_Cech_degreeOne_pullbacks` and
`cechPullback_onH_comp` in degree one. -/
private theorem rosatiCoordinates_left_piece
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (L : MarkedSmoothLift f (π : R' →+* R))
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd)) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref)
    (K₀prod : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eprod : K₀prod.ι ≃ Kprod.ι)
    (hK₀prod : ∀ a, K₀prod.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kprod.U (eprod a))
    (K₀ref : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eref : K₀ref.ι ≃ Kref.ι)
    (hK₀ref : ∀ a, K₀ref.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kref.U (eref a))
    (D : CechKunneth P.fibre P.cover K₀prod) (E : CechKunneth P.fibre P.cover K₀ref) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θp : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kprod).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀prod).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R))
      (Θr : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kref).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀ref).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R)),
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kprod K₀prod eprod hK₀prod 2 Θp →
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kref K₀ref eref hK₀ref 2 Θr →
      ∀ z, TensorProduct.map (mixedComponent E) LinearMap.id (Θr (Pconj.onH 2 z)) =
        TensorProduct.map (TensorProduct.map ((b : k) • LinearMap.id - P.U) LinearMap.id)
          LinearMap.id (TensorProduct.map (mixedComponent D) LinearMap.id (Θp z)) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θp Θr hΘp hΘr z
  have : IsSeparated L.g := markedLift_isSeparated π ρ hπ hsmall f L
  have : Smooth L.g := L.smooth
  have : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have hiprod : IsPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g) σ[(π : R' →+* R)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback L.g L.g σ[(π : R' →+* R)] f f
      L.reduction L.reduction L.pullback L.pullback
  have hφprod : IsPullback (productFibreMap P) (P.fibre ⊗ P.fibre).hom
      (pullback.fst f f ≫ f) σ[(ρ : R →+* k)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback f f σ[(ρ : R →+* k)]
      P.fibre.hom P.fibre.hom P.reduction P.reduction P.square P.square
  have hm₁ : productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.fst L.g L.g =
      (CartesianMonoidalCategory.fst P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.fst L.g L.g = pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  have hm₂ : productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.snd L.g L.g =
      (CartesianMonoidalCategory.snd P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
      pullback.snd L.g L.g = pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  obtain ⟨c, hc⟩ : ∃ c : P.fibre ⟶ P.fibre,
      c.left ≫ P.reduction = P.reduction ≫ jConj.original :=
    ⟨Over.homMk (P.square.lift (P.reduction ≫ jConj.original) P.fibre.hom (by
        rw [Category.assoc, jConj.original_over]
        exact P.square.w)) (P.square.lift_snd _ _ _), P.square.lift_fst _ _ _⟩
  let h₀ : P.fibre ⊗ P.fibre ⟶ P.fibre ⊗ P.fibre := c ▷ P.fibre
  have hu₁ : h₀ ≫ CartesianMonoidalCategory.fst P.fibre P.fibre =
      CartesianMonoidalCategory.fst P.fibre P.fibre ≫ c :=
    CartesianMonoidalCategory.whiskerRight_fst _ _
  have hu₂ : h₀ ≫ CartesianMonoidalCategory.snd P.fibre P.fibre =
      CartesianMonoidalCategory.snd P.fibre P.fibre ≫ 𝟙 P.fibre := by
    rw [Category.comp_id]
    exact CartesianMonoidalCategory.whiskerRight_snd _ _
  have hleft : onLeftFactor L.g jConj.lifted jConj.lifted_over ≫ pullback.fst L.g L.g =
      pullback.fst L.g L.g ≫ jConj.lifted := pullback.lift_fst _ _ _
  have hleft₂ : onLeftFactor L.g jConj.lifted jConj.lifted_over ≫ pullback.snd L.g L.g =
      pullback.snd L.g L.g := pullback.lift_snd _ _ _
  have hred : L.reduction ≫ jConj.lifted = jConj.original ≫ L.reduction := jConj.reduces
  have hh₀ : h₀.left ≫ productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction =
      productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction ≫
        onLeftFactor L.g jConj.lifted jConj.lifted_over := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hleft]
      rw [hm₁, reassoc_of% hm₁, hred, ← reassoc_of% hc, ← Category.assoc h₀.left,
        ← Over.comp_left, hu₁, Over.comp_left, Category.assoc]
    · simp only [Category.assoc, hleft₂]
      rw [hm₂, ← Category.assoc h₀.left, ← Over.comp_left, hu₂, Category.comp_id]
  let F₀ : CechPullback h₀ K₀prod K₀ref := cechPullbackOfCharts h₀ K₀prod K₀ref
    (fun a => eprod.symm (Pconj.chart (eref a))) fun a => by
      rw [hK₀ref a, hK₀prod, Equiv.apply_symm_apply]
      have hle := (productFibreMap P ≫
        (markedTwistMumfordThickening L G G' hadd).productReduction).preimage_mono
          (Pconj.mapsTo (eref a))
      rw [← Scheme.Hom.comp_preimage, Category.assoc, ← hh₀] at hle
      exact hle
  have hg : onLeftFactor L.g jConj.lifted jConj.lifted_over ≫ pullback.fst L.g L.g ≫ L.g =
      pullback.fst L.g L.g ≫ L.g := by
    rw [← Category.assoc, hleft, Category.assoc, jConj.lifted_over]
  have hnat := AbelianDeformIdealCechSteps.idealCech_homology_equiv_closedFibre_tensor_naturality
    π ρ hsmall (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g)
    (markedTwistMumfordThickening L G G' hadd).productReduction hiprod (P.fibre ⊗ P.fibre)
    (productFibreMap P) hφprod Kprod
    (fun s => inter_isAffineOpen (pullback.fst L.g L.g ≫ L.g) Kprod s) K₀prod eprod hK₀prod
    (pullback.fst L.g L.g ≫ L.g) (markedTwistMumfordThickening L G G' hadd).productReduction
    (P.fibre ⊗ P.fibre) (productFibreMap P) Kref K₀ref eref hK₀ref hg Pconj hh₀ F₀
    (fun a => eprod.apply_symm_apply _) 2 Θp Θr hΘp hΘr z
  obtain ⟨Kr, hKr⟩ := exists_orderedAffineCover_subordinate P.cover
    (fun p : P.cover.ι × P.cover.ι => P.cover.U p.1 ⊓ c.left ⁻¹ᵁ P.cover.U p.2) (by
      intro x
      obtain ⟨a₁, ha₁⟩ := orderedAffineCover_chart_at P.cover x
      obtain ⟨a₂, ha₂⟩ := orderedAffineCover_chart_at P.cover (c.left x)
      exact ⟨(a₁, a₂), TopologicalSpace.Opens.mem_inf.mpr ⟨ha₁, ha₂⟩⟩)
  choose ch hch using hKr
  let pI : CechPullback (𝟙 P.fibre) P.cover Kr := cechPullbackOfCharts (𝟙 P.fibre) P.cover Kr
    (fun m => (ch m).1) fun m => (hch m).trans inf_le_left
  let Fc : CechPullback c P.cover Kr := cechPullbackOfCharts c P.cover Kr
    (fun m => (ch m).2) fun m => (hch m).trans inf_le_right
  have hTφ := conjugate_onH_one hj P hcomm G hadd₀ b jConj.original hjConj c hc pI Fc
  rw [hnat]
  generalize Θp z = t
  induction t using TensorProduct.inductionOn with
  | tmul y a =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [mixedComponent_onH D E hu₁ hu₂ pI Fc pI ((b : k) • LinearMap.id - P.U) LinearMap.id
      hTφ (fun _ => rfl) F₀ y]
  | add x y hx hy => simp only [map_add, hx, hy]

-- The setup elaborates three instances of piece 17a's statement and the three pieces in one
-- declaration; 
set_option maxHeartbeats 400000 in
/-- The six coordinates of `RosatiCechCoordinates` other than `alternating`. The ideal
Čech comparison of piece 17a
(`AbelianDeformIdealCechSteps.idealCech_homology_equiv_closedFibre_tensor`) in degree two
gives `line` on `L.reduction` with `B.cover`, followed by the inverse of the exterior-square
identification of the coproduct piece, and `product`, `refinement` on `S.productReduction`
with `Kprod`, `Kref` and the preimage covers of the closed fibre `P.fibre ⊗ P.fibre`,
followed by the `(1, 1)` Künneth component. The three commuting identities are the private
pieces `rosatiCoordinates_coproduct_piece`, `rosatiCoordinates_right_piece` and
`rosatiCoordinates_left_piece`. -/
private theorem rosatiCechCoordinates_markedTwist_idealFields_step
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref)
    (alternating : (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) →ₗ[k]
      (structureCech P.fibre P.cover).homology 1 ⊗[k] (structureCech P.fibre P.cover).homology 1)
    (halt : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
      alternatingTensor (k := k) x y) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    let M := idealCech L.reduction B.cover
    let S := markedTwistMumfordThickening L G G' hadd
    let W := (structureCech P.fibre P.cover).homology 1
    let I := RingHom.ker (π : R' →+* R)
    ∃ (line : M.homology 2 ≃ₗ[ℤ] (⋀[k]^2 W) ⊗[k] I)
      (product : (idealCech S.productReduction Kprod).homology 2 →ₗ[ℤ] (W ⊗[k] W) ⊗[k] I)
      (refinement : (idealCech S.productReduction Kref).homology 2 →ₗ[ℤ] (W ⊗[k] W) ⊗[k] I),
      (∀ z, product (D₉.reducedCoproduct z) =
        TensorProduct.map alternating LinearMap.id (line z)) ∧
      (∀ z, refinement (Pj.onH 2 z) =
        TensorProduct.map (TensorProduct.map LinearMap.id P.U) LinearMap.id (product z)) ∧
      (∀ z, refinement (Pconj.onH 2 z) =
        TensorProduct.map (TensorProduct.map ((b : k) • LinearMap.id - P.U) LinearMap.id)
          LinearMap.id (product z)) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro M S W I
  have : IsSeparated L.g := markedLift_isSeparated π ρ hπ hsmall f L
  have : Smooth L.g := L.smooth
  have : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have hiprod : IsPullback S.productReduction (pullback.fst f f ≫ f)
      (pullback.fst L.g L.g ≫ L.g) σ[(π : R' →+* R)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback L.g L.g σ[(π : R' →+* R)] f f
      L.reduction L.reduction L.pullback L.pullback
  have hφprod : IsPullback (productFibreMap P) (P.fibre ⊗ P.fibre).hom
      (pullback.fst f f ≫ f) σ[(ρ : R →+* k)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback f f σ[(ρ : R →+* k)]
      P.fibre.hom P.fibre.hom P.reduction P.reduction P.square P.square
  have : IsClosedImmersion σ[(π : R' →+* R)] :=
    IsClosedImmersion.spec_of_surjective _ fun y => hπ y
  have : IsClosedImmersion σ[(ρ : R →+* k)] :=
    IsClosedImmersion.spec_of_surjective _ fun c => ⟨algebraMap k R c, by simp⟩
  have : IsClosedImmersion S.productReduction :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hiprod.flip inferInstance
  have : IsClosedImmersion (productFibreMap P) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hφprod.flip inferInstance
  let q := productFibreMap P ≫ S.productReduction
  let K₀prod := Kprod.affinePullback q
  let K₀ref := Kref.affinePullback q
  have hm₁ : q ≫ pullback.fst L.g L.g =
      (CartesianMonoidalCategory.fst P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ S.productReduction) ≫ pullback.fst L.g L.g =
      pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap, S]
  have hm₂ : q ≫ pullback.snd L.g L.g =
      (CartesianMonoidalCategory.snd P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ S.productReduction) ≫ pullback.snd L.g L.g =
      pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap, S]
  have hright : onRightFactor L.g jLift.lifted jLift.lifted_over ≫ pullback.fst L.g L.g =
      pullback.fst L.g L.g := pullback.lift_fst _ _ _
  have hleft : onLeftFactor L.g jConj.lifted jConj.lifted_over ≫ pullback.snd L.g L.g =
      pullback.snd L.g L.g := pullback.lift_snd _ _ _
  obtain ⟨D⟩ := abelian_Cech_kunneth P.fibre P.cover K₀prod
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₁ _ (D₉.firstProjection.mapsTo a)⟩)
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₂ _ (D₉.secondProjection.mapsTo a)⟩)
  have hrefFst (a : Kref.ι) : Kref.U a ≤ pullback.fst L.g L.g ⁻¹ᵁ
      B.U (D₉.firstProjection.chart (Pj.chart a)) := by
    refine (Pj.mapsTo a).trans ?_
    have h := (onRightFactor L.g jLift.lifted jLift.lifted_over).preimage_mono
      (D₉.firstProjection.mapsTo (Pj.chart a))
    rw [← Scheme.Hom.comp_preimage, hright] at h
    exact h
  have hrefSnd (a : Kref.ι) : Kref.U a ≤ pullback.snd L.g L.g ⁻¹ᵁ
      B.U (D₉.secondProjection.chart (Pconj.chart a)) := by
    refine (Pconj.mapsTo a).trans ?_
    have h := (onLeftFactor L.g jConj.lifted jConj.lifted_over).preimage_mono
      (D₉.secondProjection.mapsTo (Pconj.chart a))
    rw [← Scheme.Hom.comp_preimage, hleft] at h
    exact h
  obtain ⟨E⟩ := abelian_Cech_kunneth P.fibre P.cover K₀ref
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₁ _ (hrefFst a)⟩)
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₂ _ (hrefSnd a)⟩)
  obtain ⟨Θl, hΘl, -⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall f L.g
    L.reduction L.pullback P.fibre P.reduction P.square B.cover
    (fun s => inter_isAffineOpen L.g B.cover s) P.cover P.index (lineCover_preimage P B) 2
  obtain ⟨Θp, hΘp, -⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall
    (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g) S.productReduction hiprod
    (P.fibre ⊗ P.fibre) (productFibreMap P) hφprod Kprod
    (fun s => inter_isAffineOpen (pullback.fst L.g L.g ≫ L.g) Kprod s) K₀prod (Equiv.refl _)
    (fun _ => rfl) 2
  obtain ⟨Θr, hΘr, -⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall
    (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g) S.productReduction hiprod
    (P.fibre ⊗ P.fibre) (productFibreMap P) hφprod Kref
    (fun s => inter_isAffineOpen (pullback.fst L.g L.g ≫ L.g) Kref s) K₀ref (Equiv.refl _)
    (fun _ => rfl) 2
  obtain ⟨eH2, hcop⟩ := rosatiCoordinates_coproduct_piece π ρ hπ hsmall f j P hcomm A B G G'
    hadd₀ hadd D₉ K₀prod (Equiv.refl _) (fun _ => rfl) D alternating halt Θl Θp hΘl hΘp
  refine ⟨Θl.trans ((TensorProduct.congr eH2.symm (LinearEquiv.refl k _)).restrictScalars ℤ),
    ((TensorProduct.map (mixedComponent D) LinearMap.id).restrictScalars ℤ).comp
      Θp.toLinearMap,
    ((TensorProduct.map (mixedComponent E) LinearMap.id).restrictScalars ℤ).comp
      Θr.toLinearMap, fun z => hcop z, fun z => ?_, fun z => ?_⟩
  · exact rosatiCoordinates_right_piece π ρ hπ hsmall f j P L G G' hadd jLift hjLift Pj
      K₀prod (Equiv.refl _) (fun _ => rfl) K₀ref (Equiv.refl _) (fun _ => rfl) D E Θp Θr
      hΘp hΘr z
  · exact rosatiCoordinates_left_piece π ρ hπ hsmall f j hj P hcomm L G G' hadd₀ hadd jConj
      b hjConj Pconj K₀prod (Equiv.refl _) (fun _ => rfl) K₀ref (Equiv.refl _) (fun _ => rfl)
      D E Θp Θr hΘp hΘr z

theorem exists_rosatiCechCoordinates_markedTwist_aux
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    let M := idealCech L.reduction B.cover
    let S := markedTwistMumfordThickening L G G' hadd
    Nonempty (RosatiCechCoordinates (I := RingHom.ker (π : R' →+* R))
      (C := M.homology 2) (P := (idealCech S.productReduction Kprod).homology 2)
      (Q := (idealCech S.productReduction Kref).homology 2)
      P.U (b : k) D₉.reducedCoproduct (Pj.onH 2) (Pconj.onH 2)) := by
  let : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  obtain ⟨line, product, refinement, hcop, hright, hleft⟩ :=
    rosatiCechCoordinates_markedTwist_idealFields_step π ρ hπ hsmall f j hj P hcomm A B G G'
      hadd₀ hadd D₉ jLift jConj hjLift b hjConj Pj Pconj (wedgeTensorMap _)
      wedgeTensorMap_ιMulti
  exact ⟨⟨line, product, refinement, wedgeTensorMap _, wedgeTensorMap_ιMulti, hcop, hright,
    hleft⟩⟩

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
