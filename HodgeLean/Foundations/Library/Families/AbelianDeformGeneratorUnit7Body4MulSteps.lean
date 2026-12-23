module

import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Foundations.Library.BundleThom.SubcomplexChainIntersectionPullbackHelpers
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorChartChange
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Body4MulCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Homology
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7HomologyProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalization
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationStepsProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Sum.Order

/-! Private steps for the multiplication body of Unit 7, body 4
(`invariant_degreeOne_defect_coord_mul_aux`): the overlap and product helpers, the shared
product cover, the product chart lift, the coordinate multiplication on one chart, and the
transport of the coefficient sum to the requested closed-fibre cover. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.CategoryTheory.CechComplex (inter interLift interMap lift_comp_π)
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct
attribute [local instance 1100] Preorder.smallCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open AbelianDeformCohomology (CechPullback cechPullbackOfCharts structureCech structureSections
  structureCech_affineRefinement_bijective)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

attribute [local instance] chartChangeModuleProducts


section ProductOverlap

-- Both section pullbacks have the same reduction. Record their signed difference
-- in the square-zero part, with scalars acting through the closed fibre.
private def overlapDifferenceHom {C B D N : Type u} [CommRing C] [CommRing B] [CommRing D]
    [AddCommGroup N] [Module D N] [Module Dᵐᵒᵖ N] [IsCentralScalar D N]
    (q : CommRingCat.of C ⟶ CommRingCat.of B) (r : B →+* D)
    (c : RingHom.ker q.hom →+ N)
    (hc : ∀ (t : C) (v : RingHom.ker q.hom), c (t • v) = r (q.hom t) • c v) :
    (CommRingCat.pullbackCone q q).pt →+* TrivSqZeroExt D N := by
  let P := CommRingCat.pullbackCone q q
  let first := P.fst.hom
  let second := P.snd.hom
  have hq (x : P.pt) : q.hom (first x) = q.hom (second x) :=
    ConcreteCategory.congr_hom P.condition x
  let diff : P.pt →+ RingHom.ker q.hom :=
    { toFun := fun x => ⟨first x - second x, RingHom.mem_ker.mpr (by rw [map_sub, hq, sub_self])⟩
      map_zero' := by
        apply Subtype.ext
        change first 0 - second 0 = 0
        rw [map_zero, map_zero, sub_zero]
      map_add' := fun x y => Subtype.ext (by
        change first (x + y) - second (x + y) = (first x - second x) + (first y - second y)
        rw [map_add, map_add]
        ring) }
  have hdiff (x y : P.pt) : diff (x * y) = first x • diff y + second y • diff x := by
    apply Subtype.ext
    change first (x * y) - second (x * y) =
      first x * (first y - second y) + second y * (first x - second x)
    rw [map_mul, map_mul]
    ring
  have hOne : diff 1 = 0 := Subtype.ext (by
    change first 1 - second 1 = 0
    rw [map_one, map_one, sub_self])
  let base := r.comp (q.hom.comp first)
  refine
    { toFun := fun x => (base x, c (diff x))
      map_one' := TrivSqZeroExt.ext (map_one base) (by
        change c (diff 1) = 0
        rw [hOne, map_zero])
      map_zero' := TrivSqZeroExt.ext (map_zero base) (map_zero (c.comp diff))
      map_add' := fun x y => TrivSqZeroExt.ext (map_add base x y) (map_add (c.comp diff) x y)
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul base x y) ?_ }
  change c (diff (x * y)) = r (q.hom (first x)) • c (diff y) +
    MulOpposite.op (r (q.hom (first y))) • c (diff x)
  rw [hdiff, map_add, hc, hc, ← hq, IsCentralScalar.op_smul_eq_smul]

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {K : X.OrderedAffineCover}
variable {A : LiftAtlas π f K} {e : A.Transitions} {L : MarkedSmoothLift f π}

open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesGlue

private theorem overlapSquareZeroHom {k : Type u} [Field k] [Algebra k R']
    (ρ : R' →ₐ[k] k) {Y : Scheme.{u}} (p₀ : Y ⟶ Spec (.of k)) (φ : Y ⟶ X)
    (hφ : IsPullback φ p₀ (f ≫ σ[π]) σ[ρ.toRingHom])
    (hsmall : RingHom.ker π * RingHom.ker ρ.toRingHom = ⊥)
    {U W : X.Opens} (C : ChartLift f π U) {hW : W ≤ U} (hAff : IsAffineOpen W)
    (I : IdealSections C hW) :
    let D : Type u := Γ(Y, φ ⁻¹ᵁ W)
    letI := Scheme.TwoAffineOpenCover.algebraOfHom p₀ (φ ⁻¹ᵁ W)
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ σ[π]) W
    let M := D ⊗[k] RingHom.ker π
    letI : Module D M := inferInstanceAs
      (Module Γ(Y, φ ⁻¹ᵁ W) (Γ(Y, φ ⁻¹ᵁ W) ⊗[k] RingHom.ker π))
    letI opModule : Module Dᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite D).symm.toRingHom
    letI : SMul Dᵐᵒᵖ M := opModule.toDistribMulAction.toMulAction.toSMul
    letI : IsCentralScalar D M := ⟨fun _ _ => rfl⟩
    let q := C.reduce hW
    let P := CommRingCat.pullbackCone q q
    ∃ χ : P.pt →+* TrivSqZeroExt D M,
      (∀ x, (χ x).fst = (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom (q.hom (P.fst.hom x))) ∧
      ∀ x v, P.fst.hom x - P.snd.hom x = I.coeff v →
        (χ x).snd = fibreCoefficient ρ (RingHom.ker π) p₀ (f ≫ σ[π]) φ hsmall hφ hAff v := by
  intro D M q P
  letI := Scheme.TwoAffineOpenCover.algebraOfHom p₀ (φ ⁻¹ᵁ W)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ σ[π]) W
  letI := Scheme.TwoAffineOpenCover.algebraOfHom C.lift.g (C.liftOpen ⟨W, hW⟩)
  letI : Module D M := inferInstanceAs
    (Module Γ(Y, φ ⁻¹ᵁ W) (Γ(Y, φ ⁻¹ᵁ W) ⊗[k] RingHom.ker π))
  letI opModule : Module Dᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite D).symm.toRingHom
  letI : SMul Dᵐᵒᵖ M := opModule.toDistribMulAction.toMulAction.toSMul
  letI : IsCentralScalar D M := ⟨fun _ _ => rfl⟩
  let r := (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom
  let cf := fibreCoefficient ρ (RingHom.ker π) p₀ (f ≫ σ[π]) φ hsmall hφ hAff
  let ic := I.coeff.codRestrict ((RingHom.ker q.hom).restrictScalars R') fun v => by
    change I.coeff v ∈ (RingHom.ker q.hom : Set _)
    rw [← I.range_eq_ker]
    exact ⟨v, rfl⟩
  have hic : Function.Bijective ic := ⟨
    fun _ _ h => I.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      have hx' : x ∈ (RingHom.ker q.hom : Set _) := hx
      rw [← I.range_eq_ker] at hx'
      obtain ⟨v, hv⟩ := hx'
      exact ⟨v, Subtype.ext hv⟩⟩
  let eq := LinearEquiv.ofBijective ic hic
  let c : RingHom.ker q.hom →+ M := cf.toAddMonoidHom.comp eq.symm.toAddEquiv.toAddMonoidHom
  have hCoeff (v : Γ(X, W) ⊗[R'] RingHom.ker π) : c (eq v) = cf v := by
    change cf (eq.symm (eq v)) = cf v
    rw [LinearEquiv.symm_apply_apply]
  have hc (t : Γ(C.lift.Y, C.liftOpen ⟨W, hW⟩)) (v : RingHom.ker q.hom) :
      c (t • v) = r (q.hom t) • c v := by
    obtain ⟨w, rfl⟩ := eq.surjective v
    have h : (eq (q.hom t • w) : RingHom.ker q.hom) = t • (eq w : RingHom.ker q.hom) :=
      Subtype.ext (coeff_mul_lift I t w)
    calc
      c (t • (eq w : RingHom.ker q.hom)) = c (eq (q.hom t • w)) := congrArg c h.symm
      _ = cf (q.hom t • w) := hCoeff _
      _ = r (q.hom t) • cf w := coefficient_smul (RingHom.ker π) p₀ (f ≫ σ[π]) φ cf
        (fibreCoefficient_tmul ρ (RingHom.ker π) p₀ (f ≫ σ[π]) φ hsmall hφ hAff) _ _
      _ = r (q.hom t) • c (eq w) := congrArg (r (q.hom t) • ·) (hCoeff w).symm
  refine ⟨overlapDifferenceHom q r c hc, fun _ => rfl, fun x v hx => ?_⟩
  have hm : P.fst.hom x - P.snd.hom x ∈ RingHom.ker q.hom := by
    rw [hx]
    exact (ic v).property
  change c ⟨P.fst.hom x - P.snd.hom x, hm⟩ = cf v
  exact (congrArg c (Subtype.ext hx : (⟨_, hm⟩ : RingHom.ker q.hom) = eq v)).trans (hCoeff v)

private theorem liftedOverlap_isPushout
    {U W : X.Opens} (C : ChartLift f π U) {hW : W ≤ U}
    (hAff : IsAffineOpen W) (hLiftAff : IsAffineOpen (C.liftOpen ⟨W, hW⟩))
    (I : IdealSections C hW) :
    let q := C.reduce hW
    let P := CommRingCat.pullbackCone q q
    IsPushout (reduceOpen C hW) (reduceOpen C hW)
      (hLiftAff.isoSpec.hom ≫ Spec.map P.fst) (hLiftAff.isoSpec.hom ≫ Spec.map P.snd) := by
  intro q P
  have hPushout := isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent
    (IsPullback.of_isLimit (CommRingCat.pullbackConeIsLimit q q)) I.surj (by
      intro x hx
      obtain ⟨n, hn⟩ := reductionKer_nilpotent I
      have hxpow := Ideal.pow_mem_pow hx n
      rw [hn] at hxpow
      exact ⟨n, Ideal.mem_bot.mp hxpow⟩)
  have hRed : reduceOpen C hW ≫ hLiftAff.isoSpec.hom = hAff.isoSpec.hom ≫ Spec.map q := by
    change reduceOpen C hW ≫ (C.liftOpen ⟨W, hW⟩).toSpecΓ = W.toSpecΓ ≫ Spec.map (C.reduce hW)
    rw [← openApp_reduceOpen]
    simp only [Scheme.Opens.toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality_assoc,
      openApp, Spec.map_comp]
    rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hRed' : Spec.map q ≫ hLiftAff.isoSpec.inv = hAff.isoSpec.inv ≫ reduceOpen C hW := by
    apply (cancel_mono hLiftAff.isoSpec.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hRed,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine hPushout.of_iso hAff.isoSpec.symm hLiftAff.isoSpec.symm hLiftAff.isoSpec.symm
    (Iso.refl _) hRed' hRed' ?_ ?_
  · change Spec.map P.fst ≫ 𝟙 _ = hLiftAff.isoSpec.inv ≫ hLiftAff.isoSpec.hom ≫ Spec.map P.fst
    rw [Category.comp_id, Iso.inv_hom_id_assoc]
  · change Spec.map P.snd ≫ 𝟙 _ = hLiftAff.isoSpec.inv ≫ hLiftAff.isoSpec.hom ≫ Spec.map P.snd
    rw [Category.comp_id, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 400000 in
private theorem localMaps_overlap_pullbacks
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (ιL : ∀ i, (A.chart i).lift.Y ⟶ L.Y)
    (hOpen : ∀ i, IsOpenImmersion (ιL i))
    (hMarked : ∀ i, (A.chart i).lift.reduction ≫ ιL i = (K.U i).ι ≫ L.reduction)
    (transition : ∀ (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j),
      let U := (A.chart i).liftOpen ⟨W, hi⟩
      let V := (A.chart j).liftOpen ⟨W, hj⟩
      ∃ δ : (U : Scheme.{u}) ≅ (V : Scheme.{u}),
        δ.hom ≫ V.ι ≫ ιL j = U.ι ≫ ιL i ∧ openApp δ.hom = (e.app i j W hi hj).hom)
    {n : X ⟶ X} (F : MorphismCover n K K)
    (α : ∀ i, ((A.chart (F.source.index i)).liftOpen ⟨F.cover.U i, F.source.le_open i⟩ :
        Scheme.{u}) ⟶ ((A.chart (F.target i)).liftOpen ⟨K.U (F.target i), le_rfl⟩ : Scheme.{u}))
    (hbase : ∀ i, α i ≫ ((A.chart (F.target i)).liftOpen ⟨K.U (F.target i), le_rfl⟩).ι ≫
        (A.chart (F.target i)).lift.g =
      ((A.chart (F.source.index i)).liftOpen ⟨F.cover.U i, F.source.le_open i⟩).ι ≫
        (A.chart (F.source.index i)).lift.g)
    (hred : ∀ i, reduceOpen (A.chart (F.source.index i)) (F.source.le_open i) ≫ α i =
      mapBetweenOpens n (F.le_preimage i) ≫ reduceOpen (A.chart (F.target i)) le_rfl)
    (b : (CM[f; π; n; F]).X 1)
    (hb : (localMapsOfLiftedChartMaps hπ hI F A A α hbase hred).RepresentsDefect e e b)
    (s : Fin 2 → F.cover.ι) (P : AffinePair n (inter F.opens s)) :
    let hi (i : Fin 2) := (chartPair s P i).le_source
    let ki (i : Fin 2) := (chartPair s P i).le_target
    let wi (i : Fin 2) := (hi i).trans (F.source.le_open (s i))
    let AX (i : Fin 2) := A.chart (F.source.index (s i))
    let BY (i : Fin 2) := A.chart (F.target (s i))
    let S (i : Fin 2) := (AX i).liftOpen ⟨P.source, wi i⟩
    let T (i : Fin 2) := (BY i).liftOpen ⟨P.target, ki i⟩
    let r (i : Fin 2) : (S i : Scheme.{u}) ⟶
        ((AX i).liftOpen ⟨F.cover.U (s i), F.source.le_open (s i)⟩ : Scheme.{u}) :=
      (AX i).lift.Y.homOfLE ((AX i).liftOpen.monotone
        (show (⟨P.source, wi i⟩ : {V : X.Opens // V ≤ K.U (F.source.index (s i))}) ≤
          ⟨F.cover.U (s i), F.source.le_open (s i)⟩ from hi i))
    let τ (i : Fin 2) := ((BY i).liftOpen ⟨K.U (F.target (s i)), le_rfl⟩).ι ≫ ιL (F.target (s i))
    let D := (cechπ F.opens (derivationsAlongPresheaf
      (p := f ≫ σ[π]) (q := f ≫ σ[π]) n (RingHom.ker π)) 1 s).hom b
    ∃ (δ : (S 0 : Scheme.{u}) ⟶ (S 1 : Scheme.{u}))
      (β₀ β₁ : (S 0 : Scheme.{u}) ⟶ (T 1 : Scheme.{u})),
      δ ≫ (S 1).ι ≫ ιL (F.source.index (s 1)) = (S 0).ι ≫ ιL (F.source.index (s 0)) ∧
      β₀ ≫ (T 1).ι ≫ ιL (F.target (s 1)) = r 0 ≫ α (s 0) ≫ τ 0 ∧
      β₁ ≫ (T 1).ι ≫ ιL (F.target (s 1)) = δ ≫ r 1 ≫ α (s 1) ≫ τ 1 ∧
      reduceOpen (AX 0) (wi 0) ≫ β₀ = reduceOpen (AX 0) (wi 0) ≫ β₁ ∧
      reduceOpen (AX 0) (wi 0) ≫ β₀ =
        mapBetweenOpens n P.le_preimage ≫ reduceOpen (BY 1) (ki 1) ∧
      ∀ x, (openApp β₀).hom x - (openApp β₁).hom x =
        (A.idealSections (F.source.index (s 0)) P.source (wi 0) P.affine_source).coeff
          ((D.val P).val (((BY 1).reduce (ki 1)).hom x)) := by
  intro hi ki wi AX BY S T r τ D
  let restricted : ∀ i : Fin 2, (S i : Scheme.{u}) ⟶ (T i : Scheme.{u}) := fun i =>
    restrictLiftedChartMap (α := α (s i)) (hS := hi i) (hT := ki i) P.le_preimage (hred (s i))
      (reduceOpen_surjective hπ hI (AX i) (wi i))
  have hRestricted (i : Fin 2) : restricted i ≫ (T i).ι ≫ ιL (F.target (s i)) =
      r i ≫ α (s i) ≫ τ i := by
    have h := restrictLiftedChartMap_ι (α (s i)) (hi i) (ki i) P.le_preimage (hred (s i))
      (reduceOpen_surjective hπ hI (AX i) (wi i))
    change restricted i ≫ (T i).ι = r i ≫ α (s i) ≫
      ((BY i).liftOpen ⟨K.U (F.target (s i)), le_rfl⟩).ι at h
    simpa only [τ, Category.assoc] using congrArg (· ≫ ιL (F.target (s i))) h
  obtain ⟨δ, hδ, hδapp⟩ := transition (F.source.index (s 0)) (F.source.index (s 1)) P.source
    (wi 0) (wi 1)
  obtain ⟨ε, hε, hεapp⟩ := transition (F.target (s 0)) (F.target (s 1)) P.target (ki 0) (ki 1)
  haveI (i : K.ι) : IsOpenImmersion (ιL i) := hOpen i
  have reducesTransition {i j : K.ι} {V : X.Opens} {hi : V ≤ K.U i} {hj : V ≤ K.U j}
      (tr : ((A.chart i).liftOpen ⟨V, hi⟩ : Scheme.{u}) ⟶
        ((A.chart j).liftOpen ⟨V, hj⟩ : Scheme.{u}))
      (htr : tr ≫ ((A.chart j).liftOpen ⟨V, hj⟩).ι ≫ ιL j =
        ((A.chart i).liftOpen ⟨V, hi⟩).ι ≫ ιL i) :
      reduceOpen (A.chart i) hi ≫ tr = reduceOpen (A.chart j) hj := by
    apply (cancel_mono (((A.chart j).liftOpen ⟨V, hj⟩).ι ≫ ιL j)).mp
    rw [Category.assoc, htr, reduceOpen_realization_comp _ _ (hMarked i),
      reduceOpen_realization_comp _ _ (hMarked j)]
  have hRestrictedRed (i : Fin 2) : reduceOpen (AX i) (wi i) ≫ restricted i =
      mapBetweenOpens n P.le_preimage ≫ reduceOpen (BY i) (ki i) :=
    restrictLiftedChartMap_reduce (α (s i)) (hi i) (ki i) P.le_preimage (hred (s i))
      (reduceOpen_surjective hπ hI (AX i) (wi i))
  have hεred := reducesTransition (i := F.target (s 0)) (j := F.target (s 1)) ε.hom hε
  have hδred := reducesTransition (i := F.source.index (s 0)) (j := F.source.index (s 1)) δ.hom hδ
  have h₀ : reduceOpen (AX 0) (wi 0) ≫ (restricted 0 ≫ ε.hom) =
      mapBetweenOpens n P.le_preimage ≫ reduceOpen (BY 1) (ki 1) := by
    rw [← Category.assoc, hRestrictedRed, Category.assoc, hεred]
  refine ⟨δ.hom, restricted 0 ≫ ε.hom, δ.hom ≫ restricted 1, hδ, ?_, ?_, ?_, h₀, ?_⟩
  · rw [Category.assoc, hε, hRestricted]
  · rw [Category.assoc, hRestricted]
  · rw [h₀, ← Category.assoc (reduceOpen (AX 0) (wi 0)) δ.hom, hδred, hRestrictedRed]
  · intro x
    rw [← openApp_comp, ← openApp_comp, hεapp, hδapp]
    exact hb s P x

end ProductOverlap

private theorem overlap_pair_agreement {V U₀ U₁ T Y : Scheme.{u}}
    (red : V ⟶ U₀) (e₀ : U₀ ⟶ Y) (e₁ : U₁ ⟶ Y) [Mono e₁]
    (f₀ : U₀ ⟶ Y) (f₁ : U₁ ⟶ Y) (eT : T ⟶ Y)
    {result : (U₀ ⟶ U₁) → (U₀ ⟶ T) → (U₀ ⟶ T) → Prop}
    (h : ∃ (δ : U₀ ⟶ U₁) (β₀ β₁ : U₀ ⟶ T),
      δ ≫ e₁ = e₀ ∧ β₀ ≫ eT = f₀ ∧ β₁ ≫ eT = δ ≫ f₁ ∧
      red ≫ β₀ = red ≫ β₁ ∧ result δ β₀ β₁)
    (δ : U₀ ⟶ U₁) (hδ : δ ≫ e₁ = e₀) :
    red ≫ f₀ = red ≫ δ ≫ f₁ := by
  obtain ⟨d, β₀, β₁, hd, h₀, h₁, hr, _⟩ := h
  have heq : d = δ := (cancel_mono e₁).mp (hd.trans hδ.symm)
  rw [← h₀, ← heq, ← h₁, ← Category.assoc, hr, Category.assoc]

private theorem descend_overlap_product {R' : Type u} [CommRing R']
    {V U D Y : Scheme.{u}} {red : V ⟶ U} {ι₀ ι₁ : U ⟶ D} (h : IsPushout red red ι₀ ι₁)
    {g : Y ⟶ Spec (.of R')} (G : GoodReductionJacobian.RelativeGroupLaw R' g)
    {t₀ t₁ : U ⟶ Spec (.of R')}
    (p₀ q₀ : NeronModelInfra.SchemeHomOver t₀ g) (p₁ q₁ : NeronModelInfra.SchemeHomOver t₁ g)
    (hp : red ≫ p₀.1 = red ≫ p₁.1) (hq : red ≫ q₀.1 = red ≫ q₁.1) :
    ∃ (v : D ⟶ Spec (.of R')) (p q : NeronModelInfra.SchemeHomOver v g),
      ι₀ ≫ p.1 = p₀.1 ∧ ι₁ ≫ p.1 = p₁.1 ∧ ι₀ ≫ q.1 = q₀.1 ∧ ι₁ ≫ q.1 = q₁.1 ∧
      ι₀ ≫ (G.mul v p q).1 = (G.mul t₀ p₀ q₀).1 ∧
      ι₁ ≫ (G.mul v p q).1 = (G.mul t₁ p₁ q₁).1 := by
  let pj := h.desc p₀.1 p₁.1 hp
  let pl := h.desc q₀.1 q₁.1 hq
  let v := pj ≫ g
  have hv₀ : ι₀ ≫ v = t₀ := by rw [← Category.assoc, h.inl_desc, p₀.2]
  have hv₁ : ι₁ ≫ v = t₁ := by rw [← Category.assoc, h.inr_desc, p₁.2]
  have hl : pl ≫ g = v := h.hom_ext
    (by rw [← Category.assoc, h.inl_desc, q₀.2, hv₀])
    (by rw [← Category.assoc, h.inr_desc, q₁.2, hv₁])
  let p : NeronModelInfra.SchemeHomOver v g := ⟨pj, rfl⟩
  let q : NeronModelInfra.SchemeHomOver v g := ⟨pl, hl⟩
  refine ⟨v, p, q, h.inl_desc _ _ hp, h.inr_desc _ _ hp,
    h.inl_desc _ _ hq, h.inr_desc _ _ hq, ?_, ?_⟩
  · have ep : GoodReductionJacobian.schemeHomOverComp ι₀ hv₀ p = p₀ :=
      Subtype.ext (h.inl_desc _ _ hp)
    have eq : GoodReductionJacobian.schemeHomOverComp ι₀ hv₀ q = q₀ :=
      Subtype.ext (h.inl_desc _ _ hq)
    have hm := G.mul_natural v t₀ ι₀ hv₀ p q
    rw [ep, eq] at hm
    exact congrArg Subtype.val hm
  · have ep : GoodReductionJacobian.schemeHomOverComp ι₁ hv₁ p = p₁ :=
      Subtype.ext (h.inr_desc _ _ hp)
    have eq : GoodReductionJacobian.schemeHomOverComp ι₁ hv₁ q = q₁ :=
      Subtype.ext (h.inr_desc _ _ hq)
    have hm := G.mul_natural v t₁ ι₁ hv₁ p q
    rw [ep, eq] at hm
    exact congrArg Subtype.val hm

private theorem descend_chart_overlap_product {R' : Type u} [CommRing R']
    {V U₀ U₁ D S₀ S₁ Tj Tl Y : Scheme.{u}}
    {red : V ⟶ U₀} {ι₀ ι₁ : U₀ ⟶ D} (hD : IsPushout red red ι₀ ι₁)
    {g : Y ⟶ Spec (.of R')} (G : GoodReductionJacobian.RelativeGroupLaw R' g)
    (δ : U₀ ⟶ U₁) (e₀ : U₀ ⟶ Y) (e₁ : U₁ ⟶ Y) [Mono e₁] (hδ : δ ≫ e₁ = e₀)
    (r₀ : U₀ ⟶ S₀) (r₁ : U₁ ⟶ S₁) (t₀ : S₀ ⟶ Spec (.of R')) (t₁ : S₁ ⟶ Spec (.of R'))
    (p₀ q₀ : NeronModelInfra.SchemeHomOver t₀ g) (p₁ q₁ : NeronModelInfra.SchemeHomOver t₁ g)
    (c₀ : S₀ ⟶ Y) (c₁ : S₁ ⟶ Y)
    (hc₀ : c₀ = (G.mul t₀ p₀ q₀).1) (hc₁ : c₁ = (G.mul t₁ p₁ q₁).1)
    (ej : Tj ⟶ Y) (el : Tl ⟶ Y)
    {resultJ : (U₀ ⟶ U₁) → (U₀ ⟶ Tj) → (U₀ ⟶ Tj) → Prop}
    {resultL : (U₀ ⟶ U₁) → (U₀ ⟶ Tl) → (U₀ ⟶ Tl) → Prop}
    (hj : ∃ (δ' : U₀ ⟶ U₁) (β₀ β₁ : U₀ ⟶ Tj),
      δ' ≫ e₁ = e₀ ∧ β₀ ≫ ej = r₀ ≫ p₀.1 ∧ β₁ ≫ ej = δ' ≫ r₁ ≫ p₁.1 ∧
      red ≫ β₀ = red ≫ β₁ ∧ resultJ δ' β₀ β₁)
    (hl : ∃ (δ' : U₀ ⟶ U₁) (β₀ β₁ : U₀ ⟶ Tl),
      δ' ≫ e₁ = e₀ ∧ β₀ ≫ el = r₀ ≫ q₀.1 ∧ β₁ ≫ el = δ' ≫ r₁ ≫ q₁.1 ∧
      red ≫ β₀ = red ≫ β₁ ∧ resultL δ' β₀ β₁) :
    ∃ (v : D ⟶ Spec (.of R')) (pD qD rD : NeronModelInfra.SchemeHomOver v g),
      ι₀ ≫ pD.1 = r₀ ≫ p₀.1 ∧ ι₁ ≫ pD.1 = δ ≫ r₁ ≫ p₁.1 ∧
      ι₀ ≫ qD.1 = r₀ ≫ q₀.1 ∧ ι₁ ≫ qD.1 = δ ≫ r₁ ≫ q₁.1 ∧
      ι₀ ≫ rD.1 = r₀ ≫ c₀ ∧ ι₁ ≫ rD.1 = δ ≫ r₁ ≫ c₁ ∧
      rD.1 = (G.mul v pD qD).1 := by
  let t₀' : U₀ ⟶ Spec (.of R') := r₀ ≫ t₀
  let t₁' : U₀ ⟶ Spec (.of R') := (δ ≫ r₁) ≫ t₁
  let p₀' : NeronModelInfra.SchemeHomOver t₀' g := GoodReductionJacobian.schemeHomOverComp r₀ rfl p₀
  let q₀' : NeronModelInfra.SchemeHomOver t₀' g := GoodReductionJacobian.schemeHomOverComp r₀ rfl q₀
  let p₁' : NeronModelInfra.SchemeHomOver t₁' g :=
    GoodReductionJacobian.schemeHomOverComp (δ ≫ r₁) rfl p₁
  let q₁' : NeronModelInfra.SchemeHomOver t₁' g :=
    GoodReductionJacobian.schemeHomOverComp (δ ≫ r₁) rfl q₁
  have hp₁ : p₁'.1 = δ ≫ r₁ ≫ p₁.1 := Category.assoc δ r₁ p₁.1
  have hq₁ : q₁'.1 = δ ≫ r₁ ≫ q₁.1 := Category.assoc δ r₁ q₁.1
  have hp : red ≫ p₀'.1 = red ≫ p₁'.1 :=
    (overlap_pair_agreement red e₀ e₁ (r₀ ≫ p₀.1) (r₁ ≫ p₁.1) ej hj δ hδ).trans
      (congrArg (red ≫ ·) hp₁.symm)
  have hq : red ≫ q₀'.1 = red ≫ q₁'.1 :=
    (overlap_pair_agreement red e₀ e₁ (r₀ ≫ q₀.1) (r₁ ≫ q₁.1) el hl δ hδ).trans
      (congrArg (red ≫ ·) hq₁.symm)
  obtain ⟨v, pD, qD, ep₀, ep₁, eq₀, eq₁, er₀, er₁⟩ :=
    descend_overlap_product (V := V) (U := U₀) (D := D) (Y := Y)
      (red := red) (ι₀ := ι₀) (ι₁ := ι₁) (by exact hD) (g := g) G
      (t₀ := t₀') (t₁ := t₁') p₀' q₀' p₁' q₁' (by exact hp) (by exact hq)
  have hmul₀ : (G.mul t₀' p₀' q₀').1 = r₀ ≫ c₀ :=
    (congrArg Subtype.val (G.mul_natural t₀ t₀' r₀ rfl p₀ q₀)).symm.trans
      (congrArg (r₀ ≫ ·) hc₀.symm)
  have hmul₁ : (G.mul t₁' p₁' q₁').1 = δ ≫ r₁ ≫ c₁ :=
    (congrArg Subtype.val (G.mul_natural t₁ t₁' (δ ≫ r₁) rfl p₁ q₁)).symm.trans
      ((congrArg ((δ ≫ r₁) ≫ ·) hc₁.symm).trans (Category.assoc δ r₁ c₁))
  exact ⟨v, pD, qD, G.mul v pD qD, ep₀, ep₁.trans hp₁, eq₀, eq₁.trans hq₁,
    er₀.trans hmul₀, er₁.trans hmul₁, rfl⟩

private theorem relativeProduct_reduce {R' R : Type u} [CommRing R'] [CommRing R]
    {π : R' →+* R} {X Y V U : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {g : Y ⟶ Spec (.of R')} {reduction : X ⟶ Y}
    (hSquare : reduction ≫ g = f ≫ σ[π])
    (G : GoodReductionJacobian.RelativeGroupLaw R f)
    (G' : GoodReductionJacobian.RelativeGroupLaw R' g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (.of R))
      (P Q : NeronModelInfra.SchemeHomOver t f),
      (G.mul t P Q).1 ≫ reduction =
        (G'.mul (t ≫ σ[π])
          ⟨P.1 ≫ reduction, by rw [Category.assoc, hSquare, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ reduction, by rw [Category.assoc, hSquare, ← Category.assoc, Q.2]⟩).1)
    {t : V ⟶ Spec (.of R)} {t' : U ⟶ Spec (.of R')} (r : V ⟶ U)
    (hr : r ≫ t' = t ≫ σ[π])
    (p q : NeronModelInfra.SchemeHomOver t' g) (P Q : NeronModelInfra.SchemeHomOver t f)
    (hp : r ≫ p.1 = P.1 ≫ reduction) (hq : r ≫ q.1 = Q.1 ≫ reduction) :
    r ≫ (G'.mul t' p q).1 = (G.mul t P Q).1 ≫ reduction := by
  have h := G'.mul_natural t' (t ≫ σ[π]) r hr p q
  have ep : GoodReductionJacobian.schemeHomOverComp r hr p =
      ⟨P.1 ≫ reduction, by rw [Category.assoc, hSquare, ← Category.assoc, P.2]⟩ :=
    Subtype.ext hp
  have eq : GoodReductionJacobian.schemeHomOverComp r hr q =
      ⟨Q.1 ≫ reduction, by rw [Category.assoc, hSquare, ← Category.assoc, Q.2]⟩ :=
    Subtype.ext hq
  rw [ep, eq] at h
  exact (congrArg Subtype.val h).trans (hG' t P Q).symm

open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs
open AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesGlue
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

private theorem projected_cochain_add_of_chart_coordinates
    {k S : Type u} [CommRing k] [CommRing S]
    (E : ModuleCat.{u} k ⥤ ModuleCat.{u} S)
    {C D V : ModuleCat.{u} k} (p : C ⟶ D) (r : D ⟶ V) [IsIso r]
    {A : Type u} [AddCommGroup A] (coordinates : E.obj V ≃+ A)
    (x y z : E.obj C) (a b c : A)
    (hx : coordinates ((E.map (p ≫ r)).hom x) = a)
    (hy : coordinates ((E.map (p ≫ r)).hom y) = b)
    (hz : coordinates ((E.map (p ≫ r)).hom z) = c)
    (hAdd : c = a + b) : (E.map p).hom z = (E.map p).hom (x + y) := by
  have heq : (E.map (p ≫ r)).hom z = (E.map (p ≫ r)).hom (x + y) := by
    apply coordinates.injective
    rw [map_add, map_add, hx, hy, hz]
    exact hAdd
  have hMap := E.map_comp p r
  apply (ModuleCat.mono_iff_injective (E.map r)).mp inferInstance
  exact (ConcreteCategory.congr_hom hMap z).symm.trans
    (heq.trans (ConcreteCategory.congr_hom hMap (x + y)))

private theorem exists_product_morphism_refinement {X : Scheme.{u}} (K : X.OrderedAffineCover)
    (j l n : X ⟶ X) :
    ∃ (Jc : X.OrderedAffineCover) (_ : Refinement Jc K) (tj tl tn : Jc.ι → K.ι),
      (∀ i, Jc.U i ≤ j ⁻¹ᵁ K.U (tj i)) ∧
      (∀ i, Jc.U i ≤ l ⁻¹ᵁ K.U (tl i)) ∧
      (∀ i, Jc.U i ≤ n ⁻¹ᵁ K.U (tn i)) := by
  obtain ⟨J⟩ := nonempty_morphismCover j K K
  obtain ⟨J'⟩ := nonempty_morphismCover l J.cover K
  obtain ⟨J''⟩ := nonempty_morphismCover n J'.cover K
  let s' := J''.source.index
  let s := J'.source.index ∘ s'
  have hs' (i : J''.cover.ι) : J''.cover.U i ≤ J'.cover.U (s' i) := J''.source.le_open i
  have hs (i : J''.cover.ι) : J''.cover.U i ≤ J.cover.U (s i) :=
    (hs' i).trans (J'.source.le_open (s' i))
  let source : Refinement J''.cover K :=
    ⟨J.source.index ∘ s, fun i => (hs i).trans (J.source.le_open (s i))⟩
  exact ⟨J''.cover, source, J.target ∘ s, J'.target ∘ s', J''.target,
    (fun i => (hs i).trans (J.le_preimage (s i))),
    (fun i => (hs' i).trans (J'.le_preimage (s' i))), J''.le_preimage⟩

private theorem exists_multiplication_defect_cycle
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (X : Over (Spec (CommRingCat.of R))) {K : X.left.OrderedAffineCover}
    (A : LiftAtlas π X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (n : X ⟶ X) (F : MorphismCover n.left K K) (input : LocalMaps n.left F A A) :
    ∃ (m : LocalMaps n.left F A A) (z : (CM[X.hom; π; n.left; F]).cycles 1),
      m.RepresentsDefect e e (((CM[X.hom; π; n.left; F]).iCycles 1).hom z) ∧
      input.RepresentsDefect e e (((CM[X.hom; π; n.left; F]).iCycles 1).hom z) := by
  have hBase : n.left ≫ (X.hom ≫ σ[π]) = X.hom ≫ σ[π] := by
    rw [← Category.assoc, Over.w]
  obtain ⟨z, hz⟩ := exists_discrepancyCycle hBase input e e he he
  exact ⟨input, z, hz, hz⟩

private theorem coordinate_add_of_homology_cochain_add
    {S : Type u} [CommRing S] {Mj Ml Mm N : CochainComplex (ModuleCat.{u} S) ℕ}
    (qj : Mj ⟶ N) (ql : Ml ⟶ N) (qm : Mm ⟶ N)
    (zj : Mj.cycles 1) (zl : Ml.cycles 1) (zm : Mm.cycles 1)
    {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (eH : N.homology 1 ≃+ B) (a b c : A)
    (hj : e a = eH ((HomologicalComplex.homologyMap qj 1).hom ((Mj.homologyπ 1).hom zj)))
    (hl : e b = eH ((HomologicalComplex.homologyMap ql 1).hom ((Ml.homologyπ 1).hom zl)))
    (hm : e c = eH ((HomologicalComplex.homologyMap qm 1).hom ((Mm.homologyπ 1).hom zm)))
    (hCochains : (qm.f 1).hom ((Mm.iCycles 1).hom zm) =
      (qj.f 1).hom ((Mj.iCycles 1).hom zj) + (ql.f 1).hom ((Ml.iCycles 1).hom zl)) :
    c = a + b := by
  let yj := (HomologicalComplex.cyclesMap qj 1).hom zj
  let yl := (HomologicalComplex.cyclesMap ql 1).hom zl
  let ym := (HomologicalComplex.cyclesMap qm 1).hom zm
  have hCycles : ym = yj + yl := by
    apply (ModuleCat.mono_iff_injective (N.iCycles 1)).mp inferInstance
    rw [map_add]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i qm 1) zm).trans
      (hCochains.trans (congrArg₂ (· + ·)
        (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i qj 1) zj).symm
        (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ql 1) zl).symm))
  have hπ (M : CochainComplex (ModuleCat.{u} S) ℕ) (q : M ⟶ N) (w : M.cycles 1) :
      (HomologicalComplex.homologyMap q 1).hom ((M.homologyπ 1).hom w) =
        (N.homologyπ 1).hom ((HomologicalComplex.cyclesMap q 1).hom w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality q 1) w
  have hHom : (HomologicalComplex.homologyMap qm 1).hom ((Mm.homologyπ 1).hom zm) =
      (HomologicalComplex.homologyMap qj 1).hom ((Mj.homologyπ 1).hom zj) +
        (HomologicalComplex.homologyMap ql 1).hom ((Ml.homologyπ 1).hom zl) :=
    (hπ Mm qm zm).trans ((congrArg (N.homologyπ 1).hom hCycles).trans
      ((map_add (N.homologyπ 1).hom yj yl).trans
        (congrArg₂ (· + ·) (hπ Mj qj zj).symm (hπ Ml ql zl).symm)))
  apply e.injective
  rw [map_add, hm, hj, hl]
  exact (congrArg eH hHom).trans (map_add eH _ _)

private theorem invariant_coordinate_add_of_common_refinement
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [IsSeparated (BC[ρ].obj X).hom]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (j l : X ⟶ X) (F : MorphismCover j.left K K) (F' : MorphismCover l.left K K)
    (F'' : MorphismCover (j * l).left K K)
    (J K₀ D : (BC[ρ].obj X).left.OrderedAffineCover)
    (R₁ : CechPullback (𝟙 (BC[ρ].obj X)) J D)
    (R₂ : CechPullback (𝟙 (BC[ρ].obj X)) K₀ D)
    (x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1)
    (x' : (CM[X.hom; (π : R' →+* R); l.left; F']).homology 1)
    (x'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).homology 1)
    (hEqJ : coord.equiv (j * l) F'' J x'' = coord.equiv j F J x + coord.equiv l F' J x') :
    coord.equiv (j * l) F'' K₀ x'' = coord.equiv j F K₀ x + coord.equiv l F' K₀ x' := by
  let X₀ := BC[ρ].obj X
  let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
    (Functor.grpObjObj (F := BC[ρ]) (G := X))
  let V := AbelianDeformPolarisation.Lie X₀ G₀
  let I₀ := RingHom.ker (π : R' →+* R)
  let u := TensorProduct.map (TensorProduct.map (R₁.onH 1) (LinearMap.id : V →ₗ[k] V))
    (LinearMap.id : I₀ →ₗ[k] I₀)
  let v := TensorProduct.map (TensorProduct.map (R₂.onH 1) (LinearMap.id : V →ₗ[k] V))
    (LinearMap.id : I₀ →ₗ[k] I₀)
  have hx : v (coord.equiv j F K₀ x) = u (coord.equiv j F J x) :=
    (coord.refine_coherent j F R₂ x).symm.trans (coord.refine_coherent j F R₁ x)
  have hy : v (coord.equiv l F' K₀ x') = u (coord.equiv l F' J x') :=
    (coord.refine_coherent l F' R₂ x').symm.trans (coord.refine_coherent l F' R₁ x')
  have hz : v (coord.equiv (j * l) F'' K₀ x'') = u (coord.equiv (j * l) F'' J x'') :=
    (coord.refine_coherent (j * l) F'' R₂ x'').symm.trans
      (coord.refine_coherent (j * l) F'' R₁ x'')
  let e₂ := LinearEquiv.ofBijective (R₂.onH 1)
    (structureCech_affineRefinement_bijective X₀ R₂ 1 Nat.one_pos)
  have hv : Function.Injective v :=
    (TensorProduct.congr (TensorProduct.congr e₂ (LinearEquiv.refl k V))
      (LinearEquiv.refl k I₀)).injective
  apply hv
  calc
    v (coord.equiv (j * l) F'' K₀ x'') = u (coord.equiv (j * l) F'' J x'') := hz
    _ = u (coord.equiv j F J x) + u (coord.equiv l F' J x') :=
      (congrArg u hEqJ).trans (map_add u _ _)
    _ = v (coord.equiv j F K₀ x) + v (coord.equiv l F' K₀ x') :=
      congrArg₂ (· + ·) hx.symm hy.symm
    _ = v (coord.equiv j F K₀ x + coord.equiv l F' K₀ x') := (map_add v _ _).symm

private theorem multiplicationTuplePair_preimage_source
    {Y X : Scheme.{u}} [X.IsSeparated] {K : X.OrderedAffineCover} {m : X ⟶ X}
    (φ : Y ⟶ X) (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (t : Fin 2 → F.cover.ι) :
    φ ⁻¹ᵁ (multiplicationTuplePair F t).source =
      inter (preimageOrderedAffineCover φ hAffine F.cover).U t :=
  (congrArg (fun U : X.Opens => φ ⁻¹ᵁ U) (multiplicationTuplePair_source F t)).trans
    (preimage_inter_opens_fst φ F (n := 1) t)


open AbelianDeformUnpolarized (AugmentationDerivationCoordinates)
open AbelianDeformUnpolarized.AbelianDeformTwistNormalization
  (exists_coefficients_iso_lie_rTensor_tangentPoint)
open AbelianDeformUnpolarized.AbelianDeformTwistNormalization.AbelianDeformTwistNormalizationStepsProofs
  (top_le_tangentPoint_preimage)

section MulSteps

/-! The multiplication assembly, cut into one-step statements. The three morphisms `j`, `l`
and `j * l` share the source cover `Jc`, so each step names `sharedMorphismCover` with its explicit
type instead of a local structure literal. -/

/-- The Lie identification of the coefficients of given augmentation coordinates, without a
finite type hypothesis on the group: the coordinates already carry the finiteness. This is
`exists_lie_coefficients_equiv` for the binders of `product_coordinate_add_of_cochains`. -/
private theorem exists_lie_coefficients_equiv_of_coordinates
    {k S : Type u} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k))))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    let L := AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X
    ∃ eL : (AbelianDeformPolarisation.Lie X₀.X L ⊗[k] I) ≃ₗ[k] coordinates.coefficients,
      ∀ (v : AbelianDeformPolarisation.Lie X₀.X L) (i : I) (x : Γ(X₀.X.left, U)),
        ∃ hx : ⊤ ≤ (AbelianDeformPolarisation.tangentPoint X₀.X L v).1 ⁻¹ᵁ U,
          coordinates.evaluate x (eL (v ⊗ₜ i)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
              (((AbelianDeformPolarisation.tangentPoint X₀.X L v).1.appLE U ⊤ hx).hom x)).snd •
                i := by
  let _ := sectionAlg X₀.X.hom U
  intro L
  have hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk X₀.X.hom) :=
    L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y =>
      @GoodReductionJacobian.relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj k _ _ X₀.X.hom
        X₀.grp X₀.comm _ t x y
  have hunit' : ∀ (A : Type u) [CommRing A] [Algebra k A],
      letI := commGroupOfPoints (affineOver k A)
        (@CommGrp.mk _ _ _ _ (Over.mk X₀.X.hom) L.grpObjOverMk hcomm)
      affineOverMap ((Algebra.ofId k A).comp ε) ≫
        affineOpenOver (@CommGrp.mk _ _ _ _ (Over.mk X₀.X.hom) L.grpObjOverMk hcomm).X hU = 1 := by
    intro A _ _
    have h := hunit A
    change _ = CartesianMonoidalCategory.toUnit _ ≫ L.grpObjOverMk.one
    rw [groupLaw_grpObjOverMk_one X₀.X]
    exact h
  obtain ⟨c, -, hc⟩ :=
    exists_coefficients_iso_lie_rTensor_tangentPoint (I := I) X₀.X L hcomm (𝟙 X₀.X) LinearMap.id
      (fun v => by rw [LinearMap.id_apply, Over.id_left, Category.comp_id]) hU ε hunit'
      coordinates
  refine ⟨c.toLinearEquiv.symm, fun v i x => ?_⟩
  have htop := top_le_tangentPoint_preimage X₀.X L hcomm hU ε hunit' v
  exact ⟨htop, (hc v i (c.toLinearEquiv.symm (v ⊗ₜ i))).1
    (c.toLinearEquiv.apply_symm_apply (v ⊗ₜ i)) htop x⟩

/-- The morphism cover of `n` on a fixed source refinement `Jc` of `K` with the chosen
target charts. All three covers of the multiplication step are of this form. -/
private abbrev sharedMorphismCover {X : Scheme.{u}} {K : X.OrderedAffineCover} (n : X ⟶ X)
    (Jc : X.OrderedAffineCover) (source : Refinement Jc K) (target : Jc.ι → K.ι)
    (hn : ∀ i, Jc.U i ≤ n ⁻¹ᵁ K.U (target i)) : MorphismCover n K K :=
  ⟨Jc, source, target, hn⟩

set_option maxHeartbeats 400000 in
/-- On one source chart, the product of the two lifted points factors through the target
chart of `j * l` with the lifted chart-map equations. -/
private theorem exists_product_chart_lift
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] {K : X.left.OrderedAffineCover}
    (A : LiftAtlas π X.hom K) (L : MarkedSmoothLift X.hom π)
    (G' : GoodReductionJacobian.RelativeGroupLaw R' L.g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        ((@GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›).mul
            t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[π])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1)
    (j l : X ⟶ X) {W : X.left.Opens} {s t : K.ι} (hW : W ≤ K.U s)
    (hn : W ≤ (j * l).left ⁻¹ᵁ K.U t)
    (ιL : (A.chart t).lift.Y ⟶ L.Y) [IsOpenImmersion ιL]
    (hBase : ιL ≫ L.g = (A.chart t).lift.g)
    (hRed : (A.chart t).lift.reduction ≫ ιL = (K.U t).ι ≫ L.reduction)
    (p q : NeronModelInfra.SchemeHomOver
      (((A.chart s).liftOpen ⟨W, hW⟩).ι ≫ (A.chart s).lift.g) L.g)
    (hp : reduceOpen (A.chart s) hW ≫ p.1 = (W.ι ≫ j.left) ≫ L.reduction)
    (hq : reduceOpen (A.chart s) hW ≫ q.1 = (W.ι ≫ l.left) ≫ L.reduction) :
    ∃ c : ((A.chart s).liftOpen ⟨W, hW⟩ : Scheme.{u}) ⟶
        ((A.chart t).liftOpen ⟨K.U t, le_rfl⟩ : Scheme.{u}),
      c ≫ ((A.chart t).liftOpen ⟨K.U t, le_rfl⟩).ι ≫ (A.chart t).lift.g =
          ((A.chart s).liftOpen ⟨W, hW⟩).ι ≫ (A.chart s).lift.g ∧
        reduceOpen (A.chart s) hW ≫ c =
          mapBetweenOpens (j * l).left hn ≫ reduceOpen (A.chart t) le_rfl ∧
        c ≫ ((A.chart t).liftOpen ⟨K.U t, le_rfl⟩).ι ≫ ιL = (G'.mul _ p q).1 := by
  let t₀ := W.ι ≫ X.hom
  let r := reduceOpen (A.chart s) hW
  have hrg : r ≫ ((A.chart s).liftOpen ⟨W, hW⟩).ι ≫ (A.chart s).lift.g = t₀ ≫ σ[π] := by
    change reduceOpen (A.chart s) hW ≫
      ((A.chart s).liftOpen ⟨W, hW⟩).ι ≫ (A.chart s).lift.g = (W.ι ≫ X.hom) ≫ σ[π]
    rw [← Category.assoc, reduceOpen_ι, Category.assoc, (A.chart s).lift.pullback.w,
      Category.assoc, Scheme.homOfLE_ι_assoc, Category.assoc]
  let P : NeronModelInfra.SchemeHomOver t₀ X.hom :=
    ⟨W.ι ≫ j.left, by rw [Category.assoc, Over.w]⟩
  let Q : NeronModelInfra.SchemeHomOver t₀ X.hom :=
    ⟨W.ι ≫ l.left, by rw [Category.assoc, Over.w]⟩
  let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›
  have hmul : W.ι ≫ (j * l).left = (G.mul t₀ P Q).1 := by
    have h := congrArg Subtype.val (G.mul_natural X.hom t₀ W.ι rfl
      ⟨j.left, Over.w j⟩ ⟨l.left, Over.w l⟩)
    exact h
  let intoLift : ((A.chart t).liftOpen ⟨K.U t, le_rfl⟩ : Scheme.{u}) ⟶ L.Y :=
    ((A.chart t).liftOpen ⟨K.U t, le_rfl⟩).ι ≫ ιL
  haveI : IsOpenImmersion intoLift := by
    dsimp only [intoLift]
    infer_instance
  have intoBase : intoLift ≫ L.g =
      ((A.chart t).liftOpen ⟨K.U t, le_rfl⟩).ι ≫ (A.chart t).lift.g := by
    change (((A.chart t).liftOpen ⟨K.U t, le_rfl⟩).ι ≫ ιL) ≫ L.g = _
    rw [Category.assoc, hBase]
  have intoRed : reduceOpen (A.chart t) le_rfl ≫ intoLift = (K.U t).ι ≫ L.reduction :=
    reduceOpen_realization_comp (A.chart t) ιL hRed le_rfl
  let c₀ := (G'.mul _ p q).1
  have hmulRed : r ≫ c₀ = (W.ι ≫ (j * l).left) ≫ L.reduction :=
    (relativeProduct_reduce L.pullback.w G G' hG' r hrg p q P Q hp hq).trans
      (congrArg (· ≫ L.reduction) hmul.symm)
  let f := mapBetweenOpens (j * l).left hn
  have hred : r ≫ c₀ = (f ≫ reduceOpen (A.chart t) le_rfl) ≫ intoLift := by
    refine hmulRed.trans ?_
    symm
    calc
      (f ≫ reduceOpen (A.chart t) le_rfl) ≫ intoLift = f ≫ ((K.U t).ι ≫ L.reduction) :=
        (Category.assoc _ _ _).trans (congrArg (f ≫ ·) intoRed)
      _ = (W.ι ≫ (j * l).left) ≫ L.reduction :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ L.reduction) (mapBetweenOpens_ι (j * l).left hn))
  have hRange := range_subset_of_surjective_square
    (reduceOpen_surjective hπ hI (A.chart s) hW) hred
  let c := IsOpenImmersion.lift intoLift c₀ hRange
  have hc : c ≫ intoLift = c₀ := IsOpenImmersion.lift_fac _ _ hRange
  refine ⟨c, ?_, ?_, hc⟩
  · rw [← intoBase, ← Category.assoc, hc]
    exact (G'.mul _ p q).2
  · rw [← cancel_mono intoLift, Category.assoc, hc]
    exact hred

set_option maxHeartbeats 400000 in
/-- One morphism on one overlap of source charts. A map `fD` from the square-zero overlap
to the lift, whose two restrictions are the lifted chart maps of `n`, gives a point `pt` of
the closed fibre over the trivial square-zero extension of the overlap ring. Its translate
to the unit chart is the derivation `dn`, and `dn` has the coordinates of the closed-fibre
Čech projection of the defect cochain `z`. -/
private theorem morphism_overlap_point_coordinates
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [X.left.IsSeparated]
    {K : X.left.OrderedAffineCover}
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions)
    (L : MarkedSmoothLift X.hom (π : R' →+* R))
    (ιL : ∀ i, (A.chart i).lift.Y ⟶ L.Y) (hOpen : ∀ i, IsOpenImmersion (ιL i))
    (hRed : ∀ i, (A.chart i).lift.reduction ≫ ιL i = (K.U i).ι ≫ L.reduction)
    (transition : ∀ (i t : K.ι) (V : X.left.Opens) (hi : V ≤ K.U i) (ht : V ≤ K.U t),
      let U' := (A.chart i).liftOpen ⟨V, hi⟩
      let V' := (A.chart t).liftOpen ⟨V, ht⟩
      ∃ δ : (U' : Scheme.{u}) ≅ (V' : Scheme.{u}),
        δ.hom ≫ V'.ι ≫ ιL t = U'.ι ≫ ιL i ∧ openApp δ.hom = (e.app i t V hi ht).hom)
    (n : X ⟶ X) (F : MorphismCover n.left K K)
    (α : ∀ i, ((A.chart (F.source.index i)).liftOpen ⟨F.cover.U i, F.source.le_open i⟩ :
        Scheme.{u}) ⟶ ((A.chart (F.target i)).liftOpen ⟨K.U (F.target i), le_rfl⟩ : Scheme.{u}))
    (hbase : ∀ i, α i ≫ ((A.chart (F.target i)).liftOpen ⟨K.U (F.target i), le_rfl⟩).ι ≫
        (A.chart (F.target i)).lift.g =
      ((A.chart (F.source.index i)).liftOpen ⟨F.cover.U i, F.source.le_open i⟩).ι ≫
        (A.chart (F.source.index i)).lift.g)
    (hred : ∀ i, reduceOpen (A.chart (F.source.index i)) (F.source.le_open i) ≫ α i =
      mapBetweenOpens n.left (F.le_preimage i) ≫ reduceOpen (A.chart (F.target i)) le_rfl)
    (z : (CM[X.hom; (π : R' →+* R); n.left; F]).X 1)
    (hz : (localMapsOfLiftedChartMaps hπ hI F A A α hbase hred).RepresentsDefect e e z)
    (t : Fin 2 → F.cover.ι) (V Z : X.left.Opens)
    (hVs : V ≤ (inter F.opens t).1) (hZt : Z ≤ (inter F.opens t).2)
    (hV : IsAffineOpen V) (hZ : IsAffineOpen Z) (hVZ : V ≤ n.left ⁻¹ᵁ Z)
    (hU : ∀ i, V ≤ F.cover.U (t i)) (hW : ∀ i, V ≤ K.U (F.source.index (t i))) :
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hUa : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hUa = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (eAlong : AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ
        n.left)
      (heAlong : IsAlongTensorCoordinates residue I₀ G₀ pBase φ n.left
        ((BC[ρ]).map n) hUa ε hunit coordinates eAlong)
      (hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥),
    let E := coefficientFunctor (residue : R' →+* k) coordinates.coefficients
    let J₀ := preimageOrderedAffineCover φ hAffine F.cover
    let Q := morphismCechIso (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ hAffine
      n.left F eAlong heAlong.natural
    ∀ (hS : φ ⁻¹ᵁ V ≤ inter J₀.U t),
    let B := A.chart (F.source.index (t 0))
    let O (i : Fin 2) := (A.chart (F.source.index (t i))).liftOpen ⟨V, hW i⟩
    let r₀ (i : Fin 2) : (O i : Scheme.{u}) ⟶
        ((A.chart (F.source.index (t i))).liftOpen
          ⟨F.cover.U (t i), F.source.le_open (t i)⟩ : Scheme.{u}) :=
      (A.chart (F.source.index (t i))).lift.Y.homOfLE
        ((A.chart (F.source.index (t i))).liftOpen.monotone
          (show (⟨V, hW i⟩ : {W : X.left.Opens // W ≤ K.U (F.source.index (t i))}) ≤
            ⟨F.cover.U (t i), F.source.le_open (t i)⟩ from hU i))
    let C := CommRingCat.pullbackCone (B.reduce (hW 0)) (B.reduce (hW 0))
    let hO := AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero B (hW 0) hπ hI hV
    let ι₀ := hO.isoSpec.hom ≫ Spec.map C.fst
    let ι₁ := hO.isoSpec.hom ≫ Spec.map C.snd
    let A₀ := Γ(X₀.left, φ ⁻¹ᵁ V)
    letI := sectionAlg X₀.hom (φ ⁻¹ᵁ V)
    letI := sectionAlg pBase V
    let M₀ := A₀ ⊗[k] I₀
    letI : Module A₀ M₀ := inferInstanceAs
      (Module Γ(X₀.left, φ ⁻¹ᵁ V) (Γ(X₀.left, φ ⁻¹ᵁ V) ⊗[k] I₀))
    letI opModule : Module A₀ᵐᵒᵖ M₀ := Module.compHom M₀ (RingEquiv.toOpposite A₀).symm.toRingHom
    letI : SMul A₀ᵐᵒᵖ M₀ := opModule.toDistribMulAction.toMulAction.toSMul
    letI : IsCentralScalar A₀ M₀ := ⟨fun _ _ => rfl⟩
    letI : IsScalarTower k A₀ᵐᵒᵖ M₀ := ⟨fun r a x => by
      change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
      exact smul_assoc r (MulOpposite.unop a) x⟩
    let Sred := affineOver k A₀
    let Ssq := affineOver k (TrivSqZeroExt A₀ M₀)
    letI := commGroupOfPoints Sred G₀
    letI := commGroupOfPoints Ssq G₀
    let εA := (Algebra.ofId k A₀).comp ε
    letI : Algebra Γ(X₀.left, U) A₀ := εA.toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.left, U) A₀ := IsScalarTower.of_algHom εA
    letI unitChartModule : Module Γ(X₀.left, U) M₀ := Module.compHom M₀ εA.toRingHom
    letI : SMul Γ(X₀.left, U) M₀ := unitChartModule.toDistribMulAction.toMulAction.toSMul
    letI : IsScalarTower Γ(X₀.left, U) A₀ M₀ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower k Γ(X₀.left, U) M₀ := IsScalarTower.to₁₂₄ k Γ(X₀.left, U) A₀ M₀
    let src : Sred ⟶ X₀ := affineOpenOver X₀ (hAffine V hV) ≫ (BC[ρ]).map n
    let rOver := affineOverMap (TrivSqZeroExt.inlAlgHom k A₀ M₀)
    let unit := unitDerivationLiftsEquiv (M := M₀) G₀ (affineOpenOver X₀ hUa) (hunit A₀)
    let res := (structureSections X₀).map (homOfLE hS).op
    ∀ (δ : (O 0 : Scheme.{u}) ⟶ (O 1 : Scheme.{u})),
      δ ≫ (O 1).ι ≫ ιL (F.source.index (t 1)) = (O 0).ι ≫ ιL (F.source.index (t 0)) →
    ∀ (χ : C.pt →+* TrivSqZeroExt A₀ M₀),
      (∀ x, (χ x).fst =
        (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom ((B.reduce (hW 0)).hom (C.fst.hom x))) →
      (∀ x v, C.fst.hom x - C.snd.hom x =
          (A.idealSections (F.source.index (t 0)) V (hW 0) hV).coeff v →
        (χ x).snd = fibreCoefficient residue I₀ X₀.hom pBase φ hsmall hφ hV v) →
    ∀ (fD : Spec C.pt ⟶ L.Y),
      ι₀ ≫ fD = r₀ 0 ≫ α (t 0) ≫
        ((A.chart (F.target (t 0))).liftOpen ⟨K.U (F.target (t 0)), le_rfl⟩).ι ≫
          ιL (F.target (t 0)) →
      ι₁ ≫ fD = δ ≫ r₀ 1 ≫ α (t 1) ≫
        ((A.chart (F.target (t 1))).liftOpen ⟨K.U (F.target (t 1)), le_rfl⟩).ι ≫
          ιL (F.target (t 1)) →
      ∃ (pt : Ssq ⟶ X₀) (dn : Derivation k Γ(X₀.left, U) M₀),
        Spec.map (CommRingCat.ofHom χ) ≫ fD = pt.left ≫ φ ≫ L.reduction ∧
        (rOver ≫ src)⁻¹ * pt = (unit dn).val ∧
        coordinates.equiv A₀
          ((E.map (cechπ J₀.U (structureSections X₀) 1 t ≫ res)).hom ((Q.hom.f 1).hom z)) = dn := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ pBase I₀ residue _ hAffine U hUa
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates eAlong heAlong hφ hsmall E J₀ Q hS B O r₀ C hO ι₀ ι₁ A₀
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ V)
  letI := sectionAlg pBase V
  intro M₀
  letI : Module A₀ M₀ := inferInstanceAs
    (Module Γ(X₀.left, φ ⁻¹ᵁ V) (Γ(X₀.left, φ ⁻¹ᵁ V) ⊗[k] I₀))
  letI opModule : Module A₀ᵐᵒᵖ M₀ := Module.compHom M₀ (RingEquiv.toOpposite A₀).symm.toRingHom
  letI : SMul A₀ᵐᵒᵖ M₀ := opModule.toDistribMulAction.toMulAction.toSMul
  letI : IsCentralScalar A₀ M₀ := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k A₀ᵐᵒᵖ M₀ := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  intro Sred Ssq
  letI := commGroupOfPoints Sred G₀
  letI := commGroupOfPoints Ssq G₀
  intro εA
  letI : Algebra Γ(X₀.left, U) A₀ := εA.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, U) A₀ := IsScalarTower.of_algHom εA
  letI unitChartModule : Module Γ(X₀.left, U) M₀ := Module.compHom M₀ εA.toRingHom
  letI : SMul Γ(X₀.left, U) M₀ := unitChartModule.toDistribMulAction.toMulAction.toSMul
  letI : IsScalarTower Γ(X₀.left, U) A₀ M₀ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k Γ(X₀.left, U) M₀ := IsScalarTower.to₁₂₄ k Γ(X₀.left, U) A₀ M₀
  intro src rOver unit res δ hδ χ hfst hsnd fD hf₀ hf₁
  let P : AffinePair n.left (inter F.opens t) := ⟨V, Z, hVs, hZt, hV, hZ, hVZ⟩
  have hBaseMap : n.left ≫ pBase = pBase := by
    dsimp only [pBase]
    rw [← Category.assoc, Over.w]
  have hFibreMap : ((BC[ρ]).map n).left ≫ φ = φ ≫ n.left := by
    let f := σ[(ρ : R →+* k)]
    have h : (φ ≫ n.left) ≫ X.hom = pullback.snd X.hom f ≫ f :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) n.w).trans pullback.condition)
    exact pullback.lift_fst (φ ≫ n.left) (pullback.snd X.hom f) h
  have hn₀ : φ ⁻¹ᵁ V ≤ ((BC[ρ]).map n).left ⁻¹ᵁ (φ ⁻¹ᵁ Z) := by
    have hComp : (φ ≫ n.left) ⁻¹ᵁ Z = (((BC[ρ]).map n).left ≫ φ) ⁻¹ᵁ Z :=
      congrArg (fun f : X₀.left ⟶ X.left => f ⁻¹ᵁ Z) hFibreMap.symm
    have hEq : φ ⁻¹ᵁ (n.left ⁻¹ᵁ Z) = ((BC[ρ]).map n).left ⁻¹ᵁ (φ ⁻¹ᵁ Z) :=
      (Scheme.Hom.comp_preimage φ n.left Z).symm.trans
        (hComp.trans (Scheme.Hom.comp_preimage ((BC[ρ]).map n).left φ Z))
    exact (φ.preimage_mono hVZ).trans hEq.le
  have ht₀ : IsAffineOpen (φ ⁻¹ᵁ Z) := hAffine Z hZ
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ Z)
  let pull := pullSections ((BC[ρ]).map n).left ((BC[ρ]).map n).w hn₀
  letI : Algebra Γ(X₀.left, φ ⁻¹ᵁ Z) A₀ := pull.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, φ ⁻¹ᵁ Z) A₀ := IsScalarTower.of_algHom pull
  haveI (i : K.ι) : IsOpenImmersion (ιL i) := hOpen i
  have hOverlap := localMaps_overlap_pullbacks hπ hI ιL hOpen hRed (e := e) transition F α
    hbase hred z hz t P
  obtain ⟨δn, β₀, β₁, hδn, hβ₀, hβ₁, hβ, hβred, hDiff⟩ := hOverlap
  have hδeq : δn = δ :=
    (cancel_mono ((O 1).ι ≫ ιL (F.source.index (t 1)))).mp (hδn.trans hδ.symm)
  subst δn
  have hT : Z ≤ K.U (F.target (t 1)) := (chartPair (F := F) t P 1).le_target
  let BT := A.chart (F.target (t 1))
  have hTB := AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero BT hT hπ hI hZ
  let JI := A.idealSections (F.source.index (t 0)) V (hW 0) hV
  have hD : IsPushout (reduceOpen B (hW 0)) (reduceOpen B (hW 0)) ι₀ ι₁ :=
    liftedOverlap_isPushout B hV hO JI
  let iZ : (BT.liftOpen ⟨Z, hT⟩ : Scheme.{u}) ⟶ L.Y :=
    (BT.liftOpen ⟨Z, hT⟩).ι ≫ ιL (F.target (t 1))
  have hZred : reduceOpen BT hT ≫ iZ = Z.ι ≫ L.reduction :=
    reduceOpen_realization_comp BT (ιL (F.target (t 1))) (hRed (F.target (t 1))) hT
  have hPoint := overlap_chart_point residue hφ hsmall B BT (hW 0) hT hO hTB
    hV hZ ht₀ JI n.left hBaseMap ((BC[ρ]).map n) hFibreMap
    hVZ hn₀ (((cechπ F.opens (derivationsAlongPresheaf (p := pBase) (q := pBase) n.left I₀)
      1 t).hom z).val P) β₀ β₁ hβ hβred hDiff
    iZ L.reduction hZred χ hfst hsnd hD fD (hf₀.trans hβ₀.symm) (hf₁.trans hβ₁.symm)
  obtain ⟨d₀, hd₀, hpt⟩ := hPoint
  let target := affineOpenOver X₀ ht₀
  let pt := (affineChartDerivationLift (A := A₀) (M := M₀) target d₀).val
  let dn := translatedAffineChartCoordinates (A := A₀) (M := M₀)
    G₀ (affineOpenOver X₀ hUa) ε (hunit A₀) target d₀
  have hsrc : affineOverMap (IsScalarTower.toAlgHom k Γ(X₀.left, φ ⁻¹ᵁ Z) A₀) ≫ target = src :=
    (affineOpenOver_comp ((BC[ρ]).map n) (hAffine V hV) ht₀ hn₀).symm
  refine ⟨pt, dn, hpt, ?_, ?_⟩
  · have hw := normalize_affine_chart_derivation G₀ (affineOpenOver X₀ hUa) ε (hunit A₀) target d₀
    rw [← hsrc]
    exact hw
  · let cF := fibreCoefficient residue I₀ X₀.hom pBase φ hsmall hφ hV
    exact multiplication_cochain_chart residue I₀ G₀ pBase φ hAffine hUa ε hunit coordinates n.left
      ((BC[ρ]).map n) F eAlong heAlong t P hS ht₀ hn₀ cF.toAddMonoidHom
      (fibreCoefficient_tmul residue I₀ X₀.hom pBase φ hsmall hφ hV) z d₀ hd₀

/-- A point of the closed fibre which reduces the relative product of two lifted points is
the product of the two reduced points. -/
private theorem closedFibre_point_eq_mul_of_lift
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (L : MarkedSmoothLift X.hom (π : R' →+* R))
    (G' : GoodReductionJacobian.RelativeGroupLaw R' L.g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        ((@GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›).mul
            t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1)
    (Y : Over (Spec (CommRingCat.of k))) {D : Scheme.{u}} (f : Y.left ⟶ D)
    {v : D ⟶ Spec (CommRingCat.of R')} (pD qD rD : NeronModelInfra.SchemeHomOver v L.g)
    (hmul : rD.1 = (G'.mul v pD qD).1) :
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    letI := commGroupOfPoints Y G₀
    ∀ (pS qS rS : Y ⟶ X₀),
      f ≫ pD.1 = pS.left ≫ φ ≫ L.reduction →
      f ≫ qD.1 = qS.left ≫ φ ≫ L.reduction →
      f ≫ rD.1 = rS.left ≫ φ ≫ L.reduction → rS = pS * qS := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀
  letI := commGroupOfPoints Y G₀
  intro pS qS rS hpD hqD hrD
  let φSpec := σ[(ρ : R →+* k)]
  let tBase := Y.hom ≫ φSpec
  let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›
  have hφspec : φ ≫ X.hom = X₀.hom ≫ φSpec := pullback.condition
  have hPoint (a : Y ⟶ X₀) : (a.left ≫ φ) ≫ X.hom = tBase := by
    rw [Category.assoc, hφspec, ← Category.assoc, Over.w]
  let point (a : Y ⟶ X₀) : NeronModelInfra.SchemeHomOver tBase X.hom := ⟨a.left ≫ φ, hPoint a⟩
  have hBase : f ≫ v = tBase ≫ σ[(π : R' →+* R)] := by
    calc
      f ≫ v = (f ≫ pD.1) ≫ L.g := by rw [Category.assoc, pD.2]
      _ = (pS.left ≫ φ ≫ L.reduction) ≫ L.g := congrArg (· ≫ L.g) hpD
      _ = (pS.left ≫ φ) ≫ X.hom ≫ σ[(π : R' →+* R)] := by
        simp only [Category.assoc, L.pullback.w]
      _ = tBase ≫ σ[(π : R' →+* R)] :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ[(π : R' →+* R)]) (hPoint pS))
  have hproduct := relativeProduct_reduce L.pullback.w G G' hG' f hBase pD qD
    (point pS) (point qS) (hpD.trans (Category.assoc _ _ _).symm)
    (hqD.trans (Category.assoc _ _ _).symm)
  haveI : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  haveI : IsClosedImmersion L.reduction :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) L.pullback.flip inferInstance
  have hFst : rS.left ≫ φ = (pS * qS).left ≫ φ := by
    apply (cancel_mono L.reduction).mp
    calc
      (rS.left ≫ φ) ≫ L.reduction = f ≫ rD.1 := (Category.assoc _ _ _).trans hrD.symm
      _ = f ≫ (G'.mul v pD qD).1 := congrArg (f ≫ ·) hmul
      _ = (G.mul tBase (point pS) (point qS)).1 ≫ L.reduction := hproduct
      _ = ((pS * qS).left ≫ φ) ≫ L.reduction :=
        congrArg (· ≫ L.reduction) (pullback_point_mul_fst φSpec X pS qS).symm
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact hFst
  · exact (Over.w rS).trans (Over.w (pS * qS)).symm

/-- If a lifted point and its reduction are the products of two lifted points and their
reductions, then its normalized derivation is the sum of the two normalized derivations. -/
private theorem normalized_derivation_eq_add_of_point_mul
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1)
    (p₀ q₀ m₀ : affineOver k A ⟶ G.X)
    (p q m : affineOver k (TrivSqZeroExt A M) ⟶ G.X)
    (dp dq dm : Derivation k B M) :
    letI := commGroupOfPoints (affineOver k A) G
    letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
    let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
    let unit := unitDerivationLiftsEquiv (M := M) G j hj
    (r ≫ p₀)⁻¹ * p = (unit dp).val →
    (r ≫ q₀)⁻¹ * q = (unit dq).val →
    (r ≫ m₀)⁻¹ * m = (unit dm).val →
    m₀ = p₀ * q₀ → m = p * q → dm = dp + dq := by
  letI := commGroupOfPoints (affineOver k A) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  intro r unit hp hq hm hm₀ hmul
  subst hm₀ hmul
  apply unit.injective
  apply Subtype.ext
  exact hm.symm.trans (normalized_overlap_product_coordinates G j hj p₀ q₀ p q dp dq hp hq)

set_option maxHeartbeats 400000 in
/-- Coordinate multiplication on one chart: for every pair `s` of members of the shared
cover, the closed-fibre Čech projection of the product cochain is the sum of the
projections of the two factor cochains. -/
private theorem product_cochain_chart_component
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [X.left.IsSeparated]
    {K : X.left.OrderedAffineCover}
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions)
    (L : MarkedSmoothLift X.hom (π : R' →+* R))
    (G' : GoodReductionJacobian.RelativeGroupLaw R' L.g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        ((@GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›).mul
            t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1)
    (ιL : ∀ i, (A.chart i).lift.Y ⟶ L.Y) (hOpen : ∀ i, IsOpenImmersion (ιL i))
    (hRed : ∀ i, (A.chart i).lift.reduction ≫ ιL i = (K.U i).ι ≫ L.reduction)
    (transition : ∀ (i t : K.ι) (V : X.left.Opens) (hi : V ≤ K.U i) (ht : V ≤ K.U t),
      let U' := (A.chart i).liftOpen ⟨V, hi⟩
      let V' := (A.chart t).liftOpen ⟨V, ht⟩
      ∃ δ : (U' : Scheme.{u}) ≅ (V' : Scheme.{u}),
        δ.hom ≫ V'.ι ≫ ιL t = U'.ι ≫ ιL i ∧ openApp δ.hom = (e.app i t V hi ht).hom)
    (j l : X ⟶ X) (Jc : X.left.OrderedAffineCover) (source : Refinement Jc K)
    (tj tl tn : Jc.ι → K.ι)
    (hj : ∀ i, Jc.U i ≤ j.left ⁻¹ᵁ K.U (tj i))
    (hl : ∀ i, Jc.U i ≤ l.left ⁻¹ᵁ K.U (tl i))
    (hn : ∀ i, Jc.U i ≤ (j * l).left ⁻¹ᵁ K.U (tn i)) :
    let F := sharedMorphismCover j.left Jc source tj hj
    let F' := sharedMorphismCover l.left Jc source tl hl
    let F'' := sharedMorphismCover (j * l).left Jc source tn hn
    let S (i : Jc.ι) := (A.chart (source.index i)).liftOpen ⟨Jc.U i, source.le_open i⟩
    let T (t : K.ι) := (A.chart t).liftOpen ⟨K.U t, le_rfl⟩
    let g (i : Jc.ι) := (S i).ι ≫ (A.chart (source.index i)).lift.g
    let r (i : Jc.ι) := reduceOpen (A.chart (source.index i)) (source.le_open i)
    ∀ (a : ∀ i, (S i : Scheme.{u}) ⟶ (T (tj i) : Scheme.{u}))
      (ha : ∀ i, a i ≫ (T (tj i)).ι ≫ (A.chart (tj i)).lift.g = g i)
      (har : ∀ i, r i ≫ a i = mapBetweenOpens j.left (hj i) ≫ reduceOpen (A.chart (tj i)) le_rfl)
      (b : ∀ i, (S i : Scheme.{u}) ⟶ (T (tl i) : Scheme.{u}))
      (hb : ∀ i, b i ≫ (T (tl i)).ι ≫ (A.chart (tl i)).lift.g = g i)
      (hbr : ∀ i, r i ≫ b i = mapBetweenOpens l.left (hl i) ≫ reduceOpen (A.chart (tl i)) le_rfl)
      (c : ∀ i, (S i : Scheme.{u}) ⟶ (T (tn i) : Scheme.{u}))
      (hc : ∀ i, c i ≫ (T (tn i)).ι ≫ (A.chart (tn i)).lift.g = g i)
      (hcr : ∀ i, r i ≫ c i =
        mapBetweenOpens (j * l).left (hn i) ≫ reduceOpen (A.chart (tn i)) le_rfl)
      (p q : ∀ i, NeronModelInfra.SchemeHomOver (g i) L.g)
      (hpa : ∀ i, (p i).1 = a i ≫ (T (tj i)).ι ≫ ιL (tj i))
      (hqb : ∀ i, (q i).1 = b i ≫ (T (tl i)).ι ≫ ιL (tl i))
      (hcProduct : ∀ i, c i ≫ (T (tn i)).ι ≫ ιL (tn i) = (G'.mul (g i) (p i) (q i)).1)
      (z : (CM[X.hom; (π : R' →+* R); j.left; F]).cycles 1)
      (z' : (CM[X.hom; (π : R' →+* R); l.left; F']).cycles 1)
      (z'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).cycles 1)
      (hz : (localMapsOfLiftedChartMaps hπ hI F A A a ha har).RepresentsDefect e e
        (((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z))
      (hz' : (localMapsOfLiftedChartMaps hπ hI F' A A b hb hbr).RepresentsDefect e e
        (((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z'))
      (hz'' : (localMapsOfLiftedChartMaps hπ hI F'' A A c hc hcr).RepresentsDefect e e
        (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z'')),
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (eAlong : ∀ n : X ⟶ X,
        AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ n.left)
      (heAlong : ∀ n : X ⟶ X, IsAlongTensorCoordinates residue I₀ G₀ pBase φ n.left
        ((BC[ρ]).map n) hU ε hunit coordinates (eAlong n))
      (_hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (_hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥),
    let E := coefficientFunctor (residue : R' →+* k) coordinates.coefficients
    let J₀ := preimageOrderedAffineCover φ hAffine Jc
    let N := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj (structureCech X₀ J₀)
    let Q (n : X ⟶ X) (H : MorphismCover n.left K K) :=
      morphismCechIso (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ hAffine n.left
        H (eAlong n) (heAlong n).natural
    ∀ s : Fin 2 → Jc.ι,
      (E.map (cechπ J₀.U (structureSections X₀) 1 s)).hom
          ((((Q (j * l) F'').hom.f 1).hom
            (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z'') : N.X 1)) =
        (E.map (cechπ J₀.U (structureSections X₀) 1 s)).hom
          ((((Q j F).hom.f 1).hom
              (((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z) : N.X 1) +
            (((Q l F').hom.f 1).hom
              (((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z') : N.X 1)) := by
  intro F F' F'' S T g r a ha har b hb hbr c hc hcr p q hpa hqb hcProduct z z' z'' hz hz' hz'' X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ pBase I₀ residue _ hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates eAlong heAlong hφ hsmall E J₀ N Q s
  haveI (i : K.ι) : IsOpenImmersion (ιL i) := hOpen i
  -- The overlap of the two source charts, and its affine pairs for the three covers.
  let V : X.left.Opens := inter Jc.U s
  have hV : IsAffineOpen V := (multiplicationTuplePair F s).affine_source
  have hVU (i : Fin 2) : V ≤ Jc.U (s i) :=
    (chartPair (F := F) s (multiplicationTuplePair F s) i).le_source
  have hW (i : Fin 2) : V ≤ K.U (source.index (s i)) := (hVU i).trans (source.le_open (s i))
  let Pj : AffinePair j.left (inter F.opens s) := multiplicationTuplePair F s
  let Pl : AffinePair l.left (inter F'.opens s) := multiplicationTuplePair F' s
  let Pm : AffinePair (j * l).left (inter F''.opens s) := multiplicationTuplePair F'' s
  let mj := ((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z
  let ml := ((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z'
  let mm := ((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z''
  let B := A.chart (source.index (s 0))
  let O (i : Fin 2) := (A.chart (source.index (s i))).liftOpen ⟨V, hW i⟩
  let e₀ : (O 0 : Scheme.{u}) ⟶ L.Y := (O 0).ι ≫ ιL (source.index (s 0))
  let e₁ : (O 1 : Scheme.{u}) ⟶ L.Y := (O 1).ι ≫ ιL (source.index (s 1))
  let r₀ (i : Fin 2) : (O i : Scheme.{u}) ⟶ (S (s i) : Scheme.{u}) :=
    (A.chart (source.index (s i))).lift.Y.homOfLE
      ((A.chart (source.index (s i))).liftOpen.monotone
        (show (⟨V, hW i⟩ : {W : X.left.Opens // W ≤ K.U (source.index (s i))}) ≤
          ⟨Jc.U (s i), source.le_open (s i)⟩ from hVU i))
  have hO := AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero B (hW 0) hπ hI hV
  let JI := A.idealSections (source.index (s 0)) V (hW 0) hV
  let C := CommRingCat.pullbackCone (B.reduce (hW 0)) (B.reduce (hW 0))
  let ι₀ := hO.isoSpec.hom ≫ Spec.map C.fst
  let ι₁ := hO.isoSpec.hom ≫ Spec.map C.snd
  haveI : Mono e₁ := by dsimp only [e₁]; infer_instance
  have hIso := transition (source.index (s 0)) (source.index (s 1)) V (hW 0) (hW 1)
  obtain ⟨δIso, hδ, -⟩ := hIso
  let δ : (O 0 : Scheme.{u}) ⟶ (O 1 : Scheme.{u}) := δIso.hom
  have hD : IsPushout (reduceOpen B (hW 0)) (reduceOpen B (hW 0)) ι₀ ι₁ :=
    liftedOverlap_isPushout B hV hO JI
  -- Descend the two points and their product to the square-zero overlap.
  let ej := ((A.chart (tj (s 1))).liftOpen
    ⟨Pj.target, (chartPair (F := F) s Pj 1).le_target⟩).ι ≫ ιL (tj (s 1))
  let el := ((A.chart (tl (s 1))).liftOpen
    ⟨Pl.target, (chartPair (F := F') s Pl 1).le_target⟩).ι ≫ ιL (tl (s 1))
  have hOj := localMaps_overlap_pullbacks hπ hI ιL hOpen hRed (e := e)
    transition F a ha har mj hz s Pj
  have hOl := localMaps_overlap_pullbacks hπ hI ιL hOpen hRed (e := e)
    transition F' b hb hbr ml hz' s Pl
  have hOj' : ∃ (δ' : (O 0 : Scheme.{u}) ⟶ (O 1 : Scheme.{u})) (β₀ β₁ : (O 0 : Scheme.{u}) ⟶ _),
      δ' ≫ e₁ = e₀ ∧ β₀ ≫ ej = r₀ 0 ≫ (p (s 0)).1 ∧ β₁ ≫ ej = δ' ≫ r₀ 1 ≫ (p (s 1)).1 ∧
      reduceOpen B (hW 0) ≫ β₀ = reduceOpen B (hW 0) ≫ β₁ ∧ True := by
    obtain ⟨δ', β₀, β₁, h₁, h₂, h₃, h₄, -⟩ := hOj
    exact ⟨δ', β₀, β₁, h₁, h₂.trans (congrArg (fun f => r₀ 0 ≫ f) (hpa (s 0)).symm),
      h₃.trans (congrArg (fun f => δ' ≫ r₀ 1 ≫ f) (hpa (s 1)).symm), h₄, trivial⟩
  have hOl' : ∃ (δ' : (O 0 : Scheme.{u}) ⟶ (O 1 : Scheme.{u})) (β₀ β₁ : (O 0 : Scheme.{u}) ⟶ _),
      δ' ≫ e₁ = e₀ ∧ β₀ ≫ el = r₀ 0 ≫ (q (s 0)).1 ∧ β₁ ≫ el = δ' ≫ r₀ 1 ≫ (q (s 1)).1 ∧
      reduceOpen B (hW 0) ≫ β₀ = reduceOpen B (hW 0) ≫ β₁ ∧ True := by
    obtain ⟨δ', β₀, β₁, h₁, h₂, h₃, h₄, -⟩ := hOl
    exact ⟨δ', β₀, β₁, h₁, h₂.trans (congrArg (fun f => r₀ 0 ≫ f) (hqb (s 0)).symm),
      h₃.trans (congrArg (fun f => δ' ≫ r₀ 1 ≫ f) (hqb (s 1)).symm), h₄, trivial⟩
  have hDescent := descend_chart_overlap_product (V := (V : Scheme.{u}))
    (U₀ := (O 0 : Scheme.{u})) (U₁ := (O 1 : Scheme.{u})) (D := Spec C.pt) (Y := L.Y)
    (red := reduceOpen B (hW 0)) (ι₀ := ι₀) (ι₁ := ι₁) hD (g := L.g) G'
    δ e₀ e₁ hδ (r₀ 0) (r₀ 1) (g (s 0)) (g (s 1))
    (p (s 0)) (q (s 0)) (p (s 1)) (q (s 1))
    (c (s 0) ≫ (T (tn (s 0))).ι ≫ ιL (tn (s 0))) (c (s 1) ≫ (T (tn (s 1))).ι ≫ ιL (tn (s 1)))
    (hcProduct (s 0)) (hcProduct (s 1)) ej el
    (resultJ := fun _ _ _ => True) (resultL := fun _ _ _ => True) hOj' hOl'
  obtain ⟨v, pD, qD, rD, hp₀, hp₁, hq₀, hq₁, hr₀, hr₁, hmul⟩ := hDescent
  have hpL₀ := hp₀.trans (congrArg (fun f => r₀ 0 ≫ f) (hpa (s 0)))
  have hpL₁ := hp₁.trans (congrArg (fun f => δ ≫ r₀ 1 ≫ f) (hpa (s 1)))
  have hqL₀ := hq₀.trans (congrArg (fun f => r₀ 0 ≫ f) (hqb (s 0)))
  have hqL₁ := hq₁.trans (congrArg (fun f => δ ≫ r₀ 1 ≫ f) (hqb (s 1)))
  have hSquareZero := overlapSquareZeroHom residue X₀.hom φ hφ hsmall B (hW := hW 0) hV JI
  obtain ⟨χ, hfst, hsnd⟩ := hSquareZero
  -- The square-zero chart and the unit chart over the overlap ring.
  let A₀ := Γ(X₀.left, φ ⁻¹ᵁ V)
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ V)
  letI := sectionAlg pBase V
  let M₀ := A₀ ⊗[k] I₀
  letI : Module A₀ M₀ := inferInstanceAs
    (Module Γ(X₀.left, φ ⁻¹ᵁ V) (Γ(X₀.left, φ ⁻¹ᵁ V) ⊗[k] I₀))
  letI opModule : Module A₀ᵐᵒᵖ M₀ := Module.compHom M₀ (RingEquiv.toOpposite A₀).symm.toRingHom
  letI : SMul A₀ᵐᵒᵖ M₀ := opModule.toDistribMulAction.toMulAction.toSMul
  letI : IsCentralScalar A₀ M₀ := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k A₀ᵐᵒᵖ M₀ := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let Sred := affineOver k A₀
  let Ssq := affineOver k (TrivSqZeroExt A₀ M₀)
  letI := commGroupOfPoints Sred G₀
  letI := commGroupOfPoints Ssq G₀
  let εA := (Algebra.ofId k A₀).comp ε
  letI : Algebra Γ(X₀.left, U) A₀ := εA.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, U) A₀ := IsScalarTower.of_algHom εA
  letI unitChartModule : Module Γ(X₀.left, U) M₀ := Module.compHom M₀ εA.toRingHom
  letI : SMul Γ(X₀.left, U) M₀ := unitChartModule.toDistribMulAction.toMulAction.toSMul
  letI : IsScalarTower Γ(X₀.left, U) A₀ M₀ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k Γ(X₀.left, U) M₀ := IsScalarTower.to₁₂₄ k Γ(X₀.left, U) A₀ M₀
  let src (n : X ⟶ X) : Sred ⟶ X₀ := affineOpenOver X₀ (hAffine V hV) ≫ (BC[ρ]).map n
  have hJoin : φ ⁻¹ᵁ V = inter J₀.U s := multiplicationTuplePair_preimage_source φ F'' hAffine s
  let res := (structureSections X₀).map (homOfLE hJoin.le).op
  let cechProj := cechπ J₀.U (structureSections X₀) 1 s
  let mapχ := Spec.map (CommRingCat.ofHom χ)
  -- One point and one derivation for each of `j`, `l` and `j * l`.
  have hStepJ := morphism_overlap_point_coordinates π ρ hπ hI X A e L ιL hOpen hRed transition
    j F a ha har mj hz s V Pj.target Pj.le_source Pj.le_target hV Pj.affine_target Pj.le_preimage
    hVU hW hAffine hU ε hunit coordinates (eAlong j) (heAlong j) hφ hsmall hJoin.le
    δ hδ χ hfst hsnd pD.1 hpL₀ hpL₁
  have hStepL := morphism_overlap_point_coordinates π ρ hπ hI X A e L ιL hOpen hRed transition
    l F' b hb hbr ml hz' s V Pl.target Pl.le_source Pl.le_target hV Pl.affine_target Pl.le_preimage
    hVU hW hAffine hU ε hunit coordinates (eAlong l) (heAlong l) hφ hsmall hJoin.le
    δ hδ χ hfst hsnd qD.1 hqL₀ hqL₁
  have hStepM := morphism_overlap_point_coordinates π ρ hπ hI X A e L ιL hOpen hRed transition
    (j * l) F'' c hc hcr mm hz'' s V Pm.target Pm.le_source Pm.le_target hV Pm.affine_target
    Pm.le_preimage hVU hW hAffine hU ε hunit coordinates (eAlong (j * l)) (heAlong (j * l))
    hφ hsmall hJoin.le δ hδ χ hfst hsnd rD.1 hr₀ hr₁
  obtain ⟨pS, dj, hpD, hpS, hdj⟩ := hStepJ
  obtain ⟨qS, dl, hqD, hqS, hdl⟩ := hStepL
  obtain ⟨rS, dm, hrD, hrS, hdm⟩ := hStepM
  -- The third point is the product of the first two, so its derivation is their sum.
  have hmulS := closedFibre_point_eq_mul_of_lift π ρ hπ X L G' hG' Ssq mapχ pD qD rD hmul
    pS qS rS hpD hqD hrD
  have hmulRed : src (j * l) = src j * src l := by
    dsimp only [src]
    rw [Functor.map_mul, MonObj.comp_mul]
  have hdMul : dm = dj + dl :=
    normalized_derivation_eq_add_of_point_mul G₀ (affineOpenOver X₀ hU) (hunit A₀)
      (src j) (src l) (src (j * l)) pS qS rS dj dl dm hpS hqS hrS hmulRed hmulS
  haveI : IsIso (homOfLE hJoin.le : (φ ⁻¹ᵁ V) ⟶ inter J₀.U s) := by
    rw [show homOfLE hJoin.le = eqToHom hJoin from Subsingleton.elim _ _]
    infer_instance
  haveI : IsIso res := inferInstanceAs
    (IsIso ((structureSections X₀).map (homOfLE hJoin.le).op))
  exact projected_cochain_add_of_chart_coordinates E cechProj res (coordinates.equiv A₀)
    (((Q j F).hom.f 1).hom mj) (((Q l F').hom.f 1).hom ml) (((Q (j * l) F'').hom.f 1).hom mm)
    dj dl dm hdj hdl hdm hdMul

#print axioms morphism_overlap_point_coordinates
#print axioms product_cochain_chart_component

/-- Additivity of the invariant coordinates passes from one closed-fibre cover to any other. -/
private theorem invariant_coordinate_add_change_cover
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [IsSeparated (BC[ρ].obj X).hom] [(BC[ρ].obj X).left.IsSeparated]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (j l : X ⟶ X) (F : MorphismCover j.left K K) (F' : MorphismCover l.left K K)
    (F'' : MorphismCover (j * l).left K K)
    (J K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1)
    (x' : (CM[X.hom; (π : R' →+* R); l.left; F']).homology 1)
    (x'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).homology 1)
    (hEqJ : coord.equiv (j * l) F'' J x'' = coord.equiv j F J x + coord.equiv l F' J x') :
    coord.equiv (j * l) F'' K₀ x'' = coord.equiv j F K₀ x + coord.equiv l F' K₀ x' := by
  let X₀ := BC[ρ].obj X
  let id₀ : X₀ ⟶ X₀ := 𝟙 X₀
  obtain ⟨D⟩ := nonempty_morphismCover id₀.left J K₀
  let R₁ : CechPullback id₀ J D.cover :=
    cechPullbackOfCharts id₀ J D.cover D.source.index (fun i => by
      change D.cover.U i ≤ (𝟙 X₀.left) ⁻¹ᵁ J.U (D.source.index i)
      exact (D.source.le_open i).trans (le_of_eq (Scheme.Hom.id_preimage _).symm))
  let R₂ : CechPullback id₀ K₀ D.cover :=
    cechPullbackOfCharts id₀ K₀ D.cover D.target D.le_preimage
  exact invariant_coordinate_add_of_common_refinement π ρ X coord j l F F' F'' J K₀ D.cover
    R₁ R₂ x x' x'' hEqJ

set_option maxHeartbeats 400000 in
/-- The homology comparison of `multiplication_homology_coordinates` for a shared cover, with
every complex taken over the preimage of `Jc` itself. -/
private theorem shared_cover_homology_coordinates
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [X.left.IsSeparated]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (Jc : X.left.OrderedAffineCover) (source : Refinement Jc K) (n : X ⟶ X)
    (target : Jc.ι → K.ι) (hn : ∀ i, Jc.U i ≤ n.left ⁻¹ᵁ K.U (target i)) :
    let H := sharedMorphismCover n.left Jc source target hn
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (e : AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ
        n.left)
      (he : IsAlongTensorCoordinates residue I₀ G₀ pBase φ n.left ((BC[ρ]).map n) hU ε hunit
        coordinates e)
      (_hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (_hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥),
    let E := coefficientFunctor (residue : R' →+* k) coordinates.coefficients
    let J₀ := preimageOrderedAffineCover φ hAffine Jc
    let C₀ := structureCech X₀ J₀
    let N := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj C₀
    let q : CM[X.hom; (π : R' →+* R); n.left; H] ⟶ N :=
      (morphismCechIso (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ hAffine n.left
        H e he.natural).hom
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    ∀ (eL : (AbelianDeformPolarisation.Lie X₀ G ⊗[k] I₀) ≃ₗ[k] coordinates.coefficients)
      (_heL : ∀ (v : AbelianDeformPolarisation.Lie X₀ G) (i : I₀) (b : Γ(X₀.left, U)),
        ∃ hx : ⊤ ≤ (AbelianDeformPolarisation.tangentPoint X₀ G v).val ⁻¹ᵁ U,
          coordinates.evaluate b (eL (v ⊗ₜ[k] i)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
              (((AbelianDeformPolarisation.tangentPoint X₀ G v).val.appLE U ⊤ hx).hom b)).snd • i)
      (eH : N.homology 1 ≃+ (C₀.homology 1 ⊗[k] coordinates.coefficients))
      (_heH : ∀ (w : N.cycles 1) (y : C₀.cycles 1) (t : coordinates.coefficients),
        (N.iCycles 1).hom w = (show (N.X 1 : Type u) from (C₀.iCycles 1).hom y ⊗ₜ[k] t) →
        eH ((N.homologyπ 1).hom w) = (C₀.homologyπ 1).hom y ⊗ₜ[k] t)
      (x : (CM[X.hom; (π : R' →+* R); n.left; H]).homology 1),
      ((TensorProduct.assoc k (C₀.homology 1) (AbelianDeformPolarisation.Lie X₀ G) I₀).trans
        (TensorProduct.congr (LinearEquiv.refl k (C₀.homology 1)) eL)).toAddEquiv
          (coord.equiv n H J₀ x) = eH ((HomologicalComplex.homologyMap q 1).hom x) := by
  intro H X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ pBase I₀ residue hSeparated hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates e he hφ hsmall E J₀ C₀ N q G eL heL eH heH x
  have hTrans {A B C : Type u} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
      [Module k A] [Module k B] [Module k C] (e₁ : A ≃ₗ[k] B) (e₂ : B ≃ₗ[k] C) (y : A) :
      (e₁.trans e₂).toAddEquiv y = e₂ (e₁ y) := rfl
  have h := multiplication_homology_coordinates π ρ X hAffine hU ε hunit coordinates n H e
    (by exact he) (by exact hφ) (by exact hsmall) coord eL (by exact heL) eH (by exact heH) x
  exact (hTrans _ _ _).trans h.symm

set_option maxHeartbeats 400000 in
/-- One pair of additive identifications compares the invariant coordinates on the preimage of
`Jc` with the coefficient homology, for every morphism with a cover shared on `Jc`. -/
private theorem exists_shared_cover_homology_comparison
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [X.left.IsSeparated]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (Jc : X.left.OrderedAffineCover) (source : Refinement Jc K) :
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (eAlong : ∀ n : X ⟶ X,
        AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ n.left)
      (heAlong : ∀ n : X ⟶ X, IsAlongTensorCoordinates residue I₀ G₀ pBase φ n.left
        ((BC[ρ]).map n) hU ε hunit coordinates (eAlong n))
      (_hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (_hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥),
    let E := coefficientFunctor (residue : R' →+* k) coordinates.coefficients
    let J₀ := preimageOrderedAffineCover φ hAffine Jc
    let C₀ := structureCech X₀ J₀
    let N := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj C₀
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    ∃ (f : ((C₀.homology 1 ⊗[k] AbelianDeformPolarisation.Lie X₀ G) ⊗[k] I₀) ≃+
        (C₀.homology 1 ⊗[k] coordinates.coefficients))
      (eH : N.homology 1 ≃+ (C₀.homology 1 ⊗[k] coordinates.coefficients)),
      ∀ (n : X ⟶ X) (t : Jc.ι → K.ι) (ht : ∀ i, Jc.U i ≤ n.left ⁻¹ᵁ K.U (t i))
        (x : (CM[X.hom; (π : R' →+* R); n.left;
          sharedMorphismCover n.left Jc source t ht]).homology 1),
        let q : CM[X.hom; (π : R' →+* R); n.left; sharedMorphismCover n.left Jc source t ht] ⟶ N :=
          (morphismCechIso (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ hAffine
            n.left (sharedMorphismCover n.left Jc source t ht) (eAlong n) (heAlong n).natural).hom
        f (coord.equiv n (sharedMorphismCover n.left Jc source t ht) J₀ x) =
          eH ((HomologicalComplex.homologyMap q 1).hom x) := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ pBase I₀ residue hSeparated hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates eAlong heAlong hφ hsmall E J₀ C₀ N G
  have hL := exists_lie_coefficients_equiv_of_coordinates I₀ G₀ hU ε hunit coordinates
  obtain ⟨eL, heL⟩ := hL
  have hH := exists_homology_coefficientFunctor_equiv (residue : R' →+* k)
    coordinates.coefficients 1
  obtain ⟨eH, heH, -, -⟩ := hH
  refine ⟨((TensorProduct.assoc k (C₀.homology 1) (AbelianDeformPolarisation.Lie X₀ G) I₀).trans
    (TensorProduct.congr (LinearEquiv.refl k (C₀.homology 1)) eL)).toAddEquiv, eH C₀,
    fun n t ht x => ?_⟩
  exact shared_cover_homology_coordinates π ρ X coord Jc source n t ht hAffine hU ε hunit
    coordinates (eAlong n) (heAlong n) hφ hsmall eL heL (eH C₀) (heH C₀) x

set_option maxHeartbeats 400000 in
/-- Cover transport: an additive relation between the three closed-fibre cochains on the
preimage of the shared cover gives the additive relation between the invariant
coordinates on the requested closed-fibre cover `K₀`. -/
private theorem product_coordinate_add_of_cochains
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [X.left.IsSeparated]
    [IsSeparated (BC[ρ].obj X).hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (j l : X ⟶ X) (Jc : X.left.OrderedAffineCover) (source : Refinement Jc K)
    (tj tl tn : Jc.ι → K.ι)
    (hj : ∀ i, Jc.U i ≤ j.left ⁻¹ᵁ K.U (tj i))
    (hl : ∀ i, Jc.U i ≤ l.left ⁻¹ᵁ K.U (tl i))
    (hn : ∀ i, Jc.U i ≤ (j * l).left ⁻¹ᵁ K.U (tn i)) :
    let F := sharedMorphismCover j.left Jc source tj hj
    let F' := sharedMorphismCover l.left Jc source tl hl
    let F'' := sharedMorphismCover (j * l).left Jc source tn hn
    ∀ (z : (CM[X.hom; (π : R' →+* R); j.left; F]).cycles 1)
      (z' : (CM[X.hom; (π : R' →+* R); l.left; F']).cycles 1)
      (z'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).cycles 1),
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (eAlong : ∀ n : X ⟶ X,
        AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ n.left)
      (heAlong : ∀ n : X ⟶ X, IsAlongTensorCoordinates residue I₀ G₀ pBase φ n.left
        ((BC[ρ]).map n) hU ε hunit coordinates (eAlong n))
      (_hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (_hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥),
    let E := coefficientFunctor (residue : R' →+* k) coordinates.coefficients
    let J₀ := preimageOrderedAffineCover φ hAffine Jc
    let N := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj (structureCech X₀ J₀)
    let Q (n : X ⟶ X) (H : MorphismCover n.left K K) :=
      morphismCechIso (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ hAffine n.left
        H (eAlong n) (heAlong n).natural
    ((((Q (j * l) F'').hom.f 1).hom
        (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z'') : N.X 1) =
      (((Q j F).hom.f 1).hom (((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z) :
          N.X 1) +
        (((Q l F').hom.f 1).hom (((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z') :
          N.X 1)) →
    coord.equiv (j * l) F'' K₀
        (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).homologyπ 1).hom z'') =
      coord.equiv j F K₀ (((CM[X.hom; (π : R' →+* R); j.left; F]).homologyπ 1).hom z) +
        coord.equiv l F' K₀ (((CM[X.hom; (π : R' →+* R); l.left; F']).homologyπ 1).hom z') := by
  intro F F' F'' z z' z'' X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ pBase I₀ residue hSeparated hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates eAlong heAlong hφ hsmall E J₀ N Q hCochains
  have hS := exists_shared_cover_homology_comparison π ρ X coord Jc source hAffine hU ε hunit
    coordinates eAlong heAlong hφ hsmall
  obtain ⟨f, eH, compare⟩ := hS
  refine invariant_coordinate_add_change_cover π ρ X coord j l F F' F'' J₀ K₀ _ _ _ ?_
  exact coordinate_add_of_homology_cochain_add (N := N) (Q j F).hom (Q l F').hom
    (Q (j * l) F'').hom z z' z'' f eH _ _ _
    (compare j tj hj _) (compare l tl hl _) (compare (j * l) tn hn _) hCochains

end MulSteps

#print axioms overlapSquareZeroHom
#print axioms liftedOverlap_isPushout
#print axioms localMaps_overlap_pullbacks
#print axioms exists_product_chart_lift
#print axioms exists_lie_coefficients_equiv_of_coordinates
#print axioms product_coordinate_add_of_cochains

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
