module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedLiftProofs
import HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologySuppliers
import all HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechStepsProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import HodgeLean.Foundations.Library.Families.DualNumberThickening
import HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs

/-! Proofs for the two cycle-existence steps of unit 17c, piece B: a derivation
1-cycle with the twist normalization at `(x, v, a)` (step c3), and, for such a cycle and a
closed-fibre logarithmic-derivative cycle `c` of `v`, an ideal 2-cycle representing the
logarithmic derivative with the cup normalization at `(x, c, a)` (step c4). The public
statements are in `AbelianDeformTwistCycleSteps`; the consumer is the private step
`line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (inter interπ interMap)
open Scheme.Modules.GlueOfCocycle (rO)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech structureSections cupComponent)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech derivationPresheaf)
open AbelianDeformLine (idealCech idealPresheaf)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformPolarisation (Lie TranslationCocycle epsilonSection tangentPoint)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.cast (Eq.symm (Nat.add_assoc a b 1)) (Fin.natAdd a i)

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

open private AbelianDeformLineTwist.preimage_inter from
  HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistProofs
open private AbelianDeformGluing.Support.markedLift_reduction_sq_zero from
  HodgeLean.Foundations.Library.Families.AbelianDeformMarkedLiftProofs
open private AbelianDeformLineTwist.sections_reduce_apply from
  HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistProofs
open private AbelianDeformLineTwist.cechElem AbelianDeformLineTwist.π_cechElem
  AbelianDeformLineTwist.cech_ext AbelianDeformLineTwist.cech_d_apply
  AbelianDeformLineTwist.iCycles_d_apply AbelianDeformLineTwist.sum_fin_three_signs from
  HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistProofs
open private AbelianDeformIdealCechSteps.ker_inl_of_isPushout
  AbelianDeformIdealCechSteps.isPushout_appLE_of_isPullback_ring from
  HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechStepsProofs
open private AbelianDeformInvariantDifferentialsSupportAffine.transDeriv
  AbelianDeformInvariantDifferentialsSupportAffine.transDeriv_restrict
  AbelianDeformInvariantDifferentialsSupportAffine.isTranslationDerivative_transDeriv from
  HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine

/-- Every tuple intersection of the lifted cover is affine: its reduction is the affine
tuple intersection of `K`, and the reduction is a square-zero thickening because
`(ker π)² ⊆ ker π · ker (ρ ∘ π) = 0`. -/
private theorem isAffineOpen_inter_liftCover_of_small
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas (π : R' →+* R) f K}
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L) {m : ℕ}
    (s : Fin (m + 1) → K.ι) :
    IsAffineOpen (inter B.cover.U s) := by
  have hle : RingHom.ker (π : R' →+* R) ≤ RingHom.ker (ρ.comp π : R' →+* k) := fun r hr => by
    rw [RingHom.mem_ker] at hr ⊢
    change ρ (π r) = 0
    rw [show π r = 0 from hr, map_zero]
  have hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ :=
    eq_bot_iff.2 ((Ideal.mul_mono_right hle).trans hsmall.le)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : R' →+* R))) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  have : IsClosedImmersion L.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      L.pullback.flip inferInstance
  refine (SquareZeroThickeningAffine.isAffineOpen_iff_preimage_of_squareZero L.reduction
    (AbelianDeformGluing.Support.markedLift_reduction_sq_zero L hπ hI) _).2 ?_
  change IsAffineOpen (L.reduction ⁻¹ᵁ inter B.U s)
  rw [AbelianDeformLineTwist.preimage_inter B s]
  exact hAff s

/-- The image of a restricted section under a morphism of schemes is an `appLE`. -/
private theorem app_rO {Y Z : Scheme.{u}} (φ : Z ⟶ Y) {U W : Y.Opens} (h : W ≤ U)
    (x : Γ(Y, U)) :
    (φ.app W).hom (rO h x) = (φ.appLE U (φ ⁻¹ᵁ W) (fun _ hz => h hz)).hom x :=
  ConcreteCategory.congr_hom (φ.naturality (homOfLE h).op) x

/-- Restricting an `appLE` to a smaller open is the `appLE` to that open. -/
private theorem rO_appLE {Y Z : Scheme.{u}} (φ : Z ⟶ Y) {U : Y.Opens} {V V' : Z.Opens}
    (e : V ≤ φ ⁻¹ᵁ U) (h : V' ≤ V) (x : Γ(Y, U)) :
    rO h ((φ.appLE U V e).hom x) = (φ.appLE U V' (h.trans e)).hom x :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map φ e (homOfLE h).op) x

/-- The chart pullback of sections on a lifted intersection respects the `R'`-algebra
structures given by the two structure maps. -/
private theorem sections_algebraMap {π₀ : R' →+* R} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover} {A : LiftAtlas π₀ f K}
    {L : MarkedSmoothLift f π₀} (B : LiftCover A L) {n : ℕ} (s : Fin n → K.ι) (b : Fin n)
    (r : R') :
    letI := sectionAlg L.g (inter B.U s)
    letI := sectionAlg (A.chart (s b)).lift.g
      ((A.chart (s b)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s b)⟩)
    (B.sections s b).hom (algebraMap R' Γ(L.Y, inter B.U s) r) =
      algebraMap R' Γ((A.chart (s b)).lift.Y,
        (A.chart (s b)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s b)⟩) r := by
  have e := Scheme.Hom.appLE_comp_appLE (B.chart (s b)) L.g ⊤ (inter B.U s)
    ((A.chart (s b)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s b)⟩) le_top
    (B.inter_preimage s b).le
  simp only [B.overBase (s b)] at e
  exact ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r)

/-- On a triple intersection, the chart pullback of `l · a` is the ideal coefficient of
`g⁻¹ • ((g · l̄) ⊗ a)`, for a unit `g` and the reduction `l̄` of `l`. -/
private theorem sections_eq_coeff_of_lift {π₀ : R' →+* R} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover} {A : LiftAtlas π₀ f K}
    {L : MarkedSmoothLift f π₀} (B : LiftCover A L) (s : Fin 3 → K.ι)
    (hs : IsAffineOpen (inter K.U s)) (c l : Γ(L.Y, inter B.U s)) (a : RingHom.ker π₀)
    (g : Γ(X, inter K.U s)) (hg : IsUnit g)
    (v : letI := sectionAlg (f ≫ σ[π₀]) (inter K.U s)
      Γ(X, inter K.U s) ⊗[R'] RingHom.ker π₀)
    (hc : c = l * @algebraMap R' Γ(L.Y, inter B.U s) _ _ (sectionAlg L.g (inter B.U s))
      (a : R'))
    (hv : letI := sectionAlg (f ≫ σ[π₀]) (inter K.U s)
      v = (g * rO (AbelianDeformLineTwist.preimage_inter B s).ge
        ((L.reduction.app (inter B.U s)).hom l)) ⊗ₜ[R'] a) :
    letI := sectionAlg (f ≫ σ[π₀]) (inter K.U s)
    (B.sections s 0).hom c =
      (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) hs).coeff
        (Ring.inverse g • v) := by
  let _ := sectionAlg (f ≫ σ[π₀]) (inter K.U s)
  rw [hc, map_mul (B.sections s 0).hom, sections_algebraMap B s 0 (a : R'), hv,
    TensorProduct.smul_tmul', smul_eq_mul,
    Ring.inverse_mul_cancel_left g _ hg,
    ← AbelianDeformLineTwist.sections_reduce_apply B s 0 l,
    (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) hs).coeff_tmul]

/-- Restriction of the dual-number generator. -/
private theorem epsilonSection_restrict (Xo : Over (Spec (CommRingCat.of k)))
    {V V' : (pullback Xo.hom (SquareZero.toBase k k)).Opens} (h : V' ≤ V) :
    rO h (epsilonSection Xo V) = epsilonSection Xo V' := by
  unfold epsilonSection
  exact Scheme.Modules.GlueOfCocycle.rO_rO _ _ _

/-- A first-order translation identity `tr w = (1 + ε c) w` on an open gives, on a smaller
open, `tr w = w + ε (c w)` for the restricted sections. -/
private theorem translate_restrict {Y Z : Scheme.{u}} (tr proj : Z ⟶ Y) {U U' : Y.Opens}
    (hU : U' ≤ U) (e : proj ⁻¹ᵁ U ≤ tr ⁻¹ᵁ U) (e' : proj ⁻¹ᵁ U' ≤ tr ⁻¹ᵁ U')
    (ε : ∀ V : Z.Opens, Γ(Z, V)) (hε : ∀ {V V' : Z.Opens} (h : V' ≤ V), rO h (ε V) = ε V')
    (w c : Γ(Y, U))
    (h : (tr.appLE U (proj ⁻¹ᵁ U) e).hom w =
      (1 + ε (proj ⁻¹ᵁ U) * (proj.app U).hom c) * (proj.app U).hom w) :
    (tr.appLE U' (proj ⁻¹ᵁ U') e').hom (rO hU w) =
      (proj.app U').hom (rO hU w) + ε (proj ⁻¹ᵁ U') * (proj.app U').hom (rO hU c * rO hU w) := by
  have hV : proj ⁻¹ᵁ U' ≤ proj ⁻¹ᵁ U := fun _ hx => hU hx
  have h1 : (tr.appLE U' (proj ⁻¹ᵁ U') e').hom (rO hU w) =
      rO hV ((tr.appLE U (proj ⁻¹ᵁ U) e).hom w) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE tr e' (homOfLE hU).op) w).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map tr e (homOfLE hV).op) w).symm
  have h2 : ∀ x : Γ(Y, U), (proj.app U').hom (rO hU x) = rO hV ((proj.app U).hom x) :=
    fun x => ConcreteCategory.congr_hom (proj.naturality (homOfLE hU).op) x
  rw [h1, h]
  simp only [map_mul, map_add, map_one, hε hV]
  rw [h2 w, h2 c]
  ring

/-- Lifting a first-order operator `δ` of the closed-fibre ring along a surjection `q` and
tensoring with a fixed `a` gives a relative derivation, once `a` kills the kernel of `q`. -/
private noncomputable def liftTensorDerivation {F S A A₀ M : Type u} [Field F] [CommRing S]
    [CommRing A] [CommRing A₀] [Algebra S A] [Algebra F A₀] [AddCommGroup M] [Module S M]
    (q : A →+* A₀) (hq : Function.Surjective q) (χ : S →+* F)
    (hqalg : ∀ r : S, q (algebraMap S A r) = algebraMap F A₀ (χ r)) (a : M)
    (hlift : ∀ y y' : A, q y = q y' → y ⊗ₜ[S] a = y' ⊗ₜ[S] a)
    (δ : A₀ → A₀) (hadd : ∀ z z', δ (z + z') = δ z + δ z')
    (hsmul : ∀ (c : F) z, δ (algebraMap F A₀ c * z) = algebraMap F A₀ c * δ z)
    (hmul : ∀ z z', δ (z * z') = z * δ z' + z' * δ z) :
    Derivation S A (A ⊗[S] M) :=
  Derivation.mk'
    { toFun := fun h => Function.surjInv hq (δ (q h)) ⊗ₜ[S] a
      map_add' := fun h h' => by
        change Function.surjInv hq (δ (q (h + h'))) ⊗ₜ[S] a =
          Function.surjInv hq (δ (q h)) ⊗ₜ[S] a + Function.surjInv hq (δ (q h')) ⊗ₜ[S] a
        rw [← TensorProduct.add_tmul]
        exact hlift _ _ (by simp only [map_add, Function.surjInv_eq hq, hadd])
      map_smul' := fun r h => by
        change Function.surjInv hq (δ (q (r • h))) ⊗ₜ[S] a =
          r • (Function.surjInv hq (δ (q h)) ⊗ₜ[S] a)
        rw [TensorProduct.smul_tmul']
        exact hlift _ _ (by
          simp only [Algebra.smul_def, map_mul, Function.surjInv_eq hq, hqalg, hsmul]) }
    fun h h' => by
      change Function.surjInv hq (δ (q (h * h'))) ⊗ₜ[S] a =
        h • (Function.surjInv hq (δ (q h')) ⊗ₜ[S] a) +
          h' • (Function.surjInv hq (δ (q h)) ⊗ₜ[S] a)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      exact hlift _ _ (by simp only [map_mul, map_add, smul_eq_mul, Function.surjInv_eq hq, hmul])

private theorem liftTensorDerivation_apply {F S A A₀ M : Type u} [Field F] [CommRing S]
    [CommRing A] [CommRing A₀] [Algebra S A] [Algebra F A₀] [AddCommGroup M] [Module S M]
    (q : A →+* A₀) (hq : Function.Surjective q) (χ : S →+* F)
    (hqalg : ∀ r : S, q (algebraMap S A r) = algebraMap F A₀ (χ r)) (a : M)
    (hlift : ∀ y y' : A, q y = q y' → y ⊗ₜ[S] a = y' ⊗ₜ[S] a)
    (δ : A₀ → A₀) (hadd : ∀ z z', δ (z + z') = δ z + δ z')
    (hsmul : ∀ (c : F) z, δ (algebraMap F A₀ c * z) = algebraMap F A₀ c * δ z)
    (hmul : ∀ z z', δ (z * z') = z * δ z' + z' * δ z) (h y : A) (hy : q y = δ (q h)) :
    liftTensorDerivation q hq χ hqalg a hlift δ hadd hsmul hmul h = y ⊗ₜ[S] a :=
  hlift _ _ ((Function.surjInv_eq hq _).trans hy.symm)

/-- The structure map of `f ≫ Spec π₀` on sections is the one of `f` after `π₀`. -/
private theorem algebraMap_comp_spec {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (π₀ : R' →+* R) (W : X.Opens) (r : R') :
    letI := sectionAlg (f ≫ σ[π₀]) W
    algebraMap R' Γ(X, W) r =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ W le_top).hom (π₀ r) := by
  have e1 := ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE f σ[π₀] ⊤ W le_top)
    ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r)
  have e2 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom π₀)) r
  exact e1.trans (congrArg (f.appLE (σ[π₀] ⁻¹ᵁ ⊤) W le_top).hom e2.symm)

/-- On an affine open of `X`, two sections with the same closed-fibre image have the same
tensor with an element of `ker π`. -/
private theorem tmul_eq_of_reduction_eq (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X X₀ : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {red : X₀ ⟶ X}
    {g₀ : X₀ ⟶ Spec (CommRingCat.of k)} (sq : IsPullback red g₀ f σ[(ρ : R →+* k)])
    {W : X.Opens} (hW : IsAffineOpen W) (a : RingHom.ker (π : R' →+* R)) (y y' : Γ(X, W))
    (h : (red.app W).hom y = (red.app W).hom y') :
    letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
    y ⊗ₜ[R'] a = y' ⊗ₜ[R'] a := by
  let _ := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  have hρ : Function.Surjective (ρ : R →+* k) := fun c => ⟨algebraMap k R c, by simp⟩
  obtain ⟨hker, -⟩ := AbelianDeformIdealCechSteps.ker_inl_of_isPushout
    (AbelianDeformIdealCechSteps.isPushout_appLE_of_isPullback_ring sq hW) (Or.inr hρ)
  have hmem : y - y' ∈ RingHom.ker (red.appLE W (red ⁻¹ᵁ W) le_rfl).hom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← Scheme.Hom.app_eq_appLE]
    exact h
  rw [hker] at hmem
  rw [← sub_eq_zero, ← TensorProduct.sub_tmul]
  refine Submodule.span_induction (p := fun z _ => z ⊗ₜ[R'] a = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', rfl⟩ := hπ r
    have hr' : r' ∈ RingHom.ker (ρ.comp π : R' →+* k) := hr
    have ha : r' • a = 0 := Subtype.ext (by
      have hm := Ideal.mul_mem_mul a.2 hr'
      rw [hsmall, Ideal.mem_bot] at hm
      change r' * (a : R') = 0
      rw [mul_comm]
      exact hm)
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ W le_top).hom
      ((π : R' →+* R) r') ⊗ₜ[R'] a = 0
    rw [← algebraMap_comp_spec f (π : R' →+* R) W r', Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul, ha, TensorProduct.tmul_zero]
  · exact TensorProduct.zero_tmul _ _
  · intro z z' _ _ hz hz'
    rw [TensorProduct.add_tmul, hz, hz', add_zero]
  · intro c z _ hz
    rw [← TensorProduct.smul_tmul', hz, smul_zero]

/-- The reduction to the closed fibre is onto on sections over an affine open
(the public `closedFibre_appLE_surjective`, for the fibre square of `P`). -/
private theorem reduction_app_surjective {ρ : R →ₐ[k] k} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) {W : X.Opens} (hW : IsAffineOpen W) :
    Function.Surjective (P.reduction.app W).hom := by
  rw [Scheme.Hom.app_eq_appLE]
  exact AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.closedFibre_appLE_surjective f
    P.fibre.hom P.reduction ρ P.square W hW

/-- The reduction to the closed fibre carries the `R'`-structure to the `k`-structure
through `ρ ∘ π`. -/
private theorem reduction_app_algebraMap (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) {X X₀ : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {red : X₀ ⟶ X} {g₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    (sq : IsPullback red g₀ f σ[(ρ : R →+* k)]) {W : X.Opens} (hW : IsAffineOpen W) (r : R') :
    letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
    letI := sectionAlg g₀ (red ⁻¹ᵁ W)
    (red.app W).hom (algebraMap R' Γ(X, W) r) =
      algebraMap k Γ(X₀, red ⁻¹ᵁ W) ((ρ.comp π : R' →+* k) r) := by
  let _ := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  let _ := sectionAlg g₀ (red ⁻¹ᵁ W)
  rw [algebraMap_comp_spec f (π : R' →+* R) W r, Scheme.Hom.app_eq_appLE]
  exact ConcreteCategory.congr_hom
    (AbelianDeformIdealCechSteps.isPushout_appLE_of_isPullback_ring sq hW).w ((π : R' →+* R) r)

/-- The closed-fibre preimage of an affine open is affine (the first part of the public
`pullback_affine_sections_equiv`, for the fibre square of `P`). -/
private theorem isAffineOpen_preimage_reduction {ρ : R →ₐ[k] k} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) {W : X.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen (P.reduction ⁻¹ᵁ W) :=
  letI : Algebra R k := (ρ : R →+* k).toAlgebra
  (AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.pullback_affine_sections_equiv f
    P.fibre.hom P.reduction P.square W hW).1

/-- Restriction commutes with a morphism of schemes on sections. -/
private theorem app_presheaf_map {Y Z : Scheme.{u}} (φ : Z ⟶ Y) {U W : Y.Opens} (h : W ≤ U)
    (h' : φ ⁻¹ᵁ W ≤ φ ⁻¹ᵁ U) (y : Γ(Y, U)) :
    (φ.app W).hom ((Y.presheaf.map (homOfLE h).op).hom y) =
      (Z.presheaf.map (homOfLE h').op).hom ((φ.app U).hom y) :=
  ConcreteCategory.congr_hom (φ.naturality (homOfLE h).op) y

private theorem rid_smul_left {A : Type u} [CommRing A] [Algebra k A] (z : A) (w : A ⊗[k] k) :
    TensorProduct.rid k A (z • w) = z * TensorProduct.rid k A w := by
  induction w using TensorProduct.inductionOn with
  | tmul b c =>
    rw [TensorProduct.smul_tmul', TensorProduct.rid_tmul, TensorProduct.rid_tmul, smul_eq_mul,
      mul_smul_comm]
  | add w w' hw hw' => rw [smul_add, map_add, map_add, hw, hw', mul_add]

private theorem rid_map_id {A A' : Type u} [AddCommGroup A] [Module k A] [AddCommGroup A']
    [Module k A'] (g : A →ₗ[k] A') (w : A ⊗[k] k) :
    TensorProduct.rid k A' (TensorProduct.map g LinearMap.id w) = g (TensorProduct.rid k A w) := by
  induction w using TensorProduct.inductionOn with
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      map_smul]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', map_add, map_add]

/-- The translation derivative along `v` on an affine open of the closed fibre: the
first-order part of right translation by the dual-number point of `v`. -/
private noncomputable def tDer (X₀ : Over (Spec (CommRingCat.of k)))
    (G : RelativeGroupLaw k X₀.hom) (v : Lie X₀ G) (W : X₀.left.Opens) (hW : IsAffineOpen W)
    (z : Γ(X₀.left, W)) : Γ(X₀.left, W) :=
  letI := sectionAlg X₀.hom W
  TensorProduct.rid k Γ(X₀.left, W)
    (AbelianDeformInvariantDifferentialsSupportAffine.transDeriv X₀ G k (tangentPoint X₀ G v) W hW z)

private theorem tDer_add (X₀ : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X₀.hom)
    (v : Lie X₀ G) (W : X₀.left.Opens) (hW : IsAffineOpen W) (z z' : Γ(X₀.left, W)) :
    tDer X₀ G v W hW (z + z') = tDer X₀ G v W hW z + tDer X₀ G v W hW z' := by
  simp only [tDer, map_add]

private theorem tDer_smul (X₀ : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X₀.hom)
    (v : Lie X₀ G) (W : X₀.left.Opens) (hW : IsAffineOpen W) (c : k) (z : Γ(X₀.left, W)) :
    letI := sectionAlg X₀.hom W
    tDer X₀ G v W hW (algebraMap k Γ(X₀.left, W) c * z) =
      algebraMap k Γ(X₀.left, W) c * tDer X₀ G v W hW z := by
  let _ := sectionAlg X₀.hom W
  simp only [tDer]
  rw [← Algebra.smul_def, Derivation.map_smul, LinearEquiv.map_smul, Algebra.smul_def]

private theorem tDer_mul (X₀ : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X₀.hom)
    (v : Lie X₀ G) (W : X₀.left.Opens) (hW : IsAffineOpen W) (z z' : Γ(X₀.left, W)) :
    tDer X₀ G v W hW (z * z') = z * tDer X₀ G v W hW z' + z' * tDer X₀ G v W hW z := by
  let _ := sectionAlg X₀.hom W
  simp only [tDer]
  rw [Derivation.leibniz, map_add, rid_smul_left, rid_smul_left]

private theorem tDer_restrict (X₀ : Over (Spec (CommRingCat.of k)))
    (G : RelativeGroupLaw k X₀.hom) (v : Lie X₀ G) (W W' : X₀.left.Opens) (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hle : W' ≤ W) (z : Γ(X₀.left, W)) :
    tDer X₀ G v W' hW' ((X₀.left.presheaf.map (homOfLE hle).op).hom z) =
      (X₀.left.presheaf.map (homOfLE hle).op).hom (tDer X₀ G v W hW z) := by
  let _ := sectionAlg X₀.hom W
  let _ := sectionAlg X₀.hom W'
  have e := AbelianDeformInvariantDifferentialsSupportAffine.transDeriv_restrict X₀ G k
    (tangentPoint X₀ G v) W W' hW hW' hle z
  exact (congrArg (TensorProduct.rid k Γ(X₀.left, W')) e).trans (rid_map_id _ _)

/-- A first-order translation identity `tr z = z + ε d` pins `d` down as the translation
derivative of `z`. -/
private theorem tDer_eq_of_translate {X₀ : Over (Spec (CommRingCat.of k))}
    {G : RelativeGroupLaw k X₀.hom} {v : Lie X₀ G} {W : X₀.left.Opens} (hW : IsAffineOpen W)
    (z d : Γ(X₀.left, W))
    (e : (pullback.fst X₀.hom (SquareZero.toBase k k)) ⁻¹ᵁ W ≤
      G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X₀ G v).val, (tangentPoint X₀ G v).property.1⟩ ⁻¹ᵁ W)
    (h : ((G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X₀ G v).val, (tangentPoint X₀ G v).property.1⟩).appLE W
          ((pullback.fst X₀.hom (SquareZero.toBase k k)) ⁻¹ᵁ W) e).hom z =
      ((pullback.fst X₀.hom (SquareZero.toBase k k)).app W).hom z +
        epsilonSection X₀ ((pullback.fst X₀.hom (SquareZero.toBase k k)) ⁻¹ᵁ W) *
          ((pullback.fst X₀.hom (SquareZero.toBase k k)).app W).hom d) :
    tDer X₀ G v W hW z = d := by
  obtain ⟨_, hf⟩ :=
    AbelianDeformInvariantDifferentialsSupportAffine.isTranslationDerivative_transDeriv X₀ G v W hW
  exact (DualNumberThickening.eq_of_fst_app_add_epsilon_mul_eq X₀ ((hf z).symm.trans h)).2

/-- The closed-fibre preimage of an open below a tuple intersection of `K` lies below the
matching tuple intersection of the fibre cover. -/
private theorem preimage_le_of_index {ρ : R →ₐ[k] k} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) {m : ℕ} {s : Fin m → K.ι} {W : X.Opens}
    (hW : W ≤ inter K.U s) :
    P.reduction ⁻¹ᵁ W ≤ inter P.cover.U (P.index.symm ∘ s) := by
  have hpre : P.reduction ⁻¹ᵁ inter K.U (P.index ∘ (P.index.symm ∘ s)) =
      inter P.cover.U (P.index.symm ∘ s) := by
    rw [funext P.preimage, AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
    rfl
  have hs : P.index ∘ (P.index.symm ∘ s) = s := funext fun i => P.index.apply_symm_apply (s i)
  rw [← hpre, hs]
  exact fun _ hz => hW hz

/-- The component of a closed-fibre 1-cochain on the pair `t`, restricted to an open below
the pair intersection. -/
private abbrev xRes {ρ : R →ₐ[k] k} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    {j : X ⟶ X} {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (t : Fin 2 → P.cover.ι)
    {V : P.fibre.left.Opens} (hV : V ≤ inter P.cover.U t) : Γ(P.fibre.left, V) :=
  (P.fibre.left.presheaf.map (homOfLE hV).op).hom
    ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
      (((structureCech P.fibre P.cover).iCycles 1).hom x))

/-- The cocycle identity of a closed-fibre 1-cycle, restricted to an open below a triple
intersection. -/
private theorem xRes_cocycle {ρ : R →ₐ[k] k} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (x : (structureCech P.fibre P.cover).cycles 1)
    (t : Fin 3 → P.cover.ι) {V : P.fibre.left.Opens} (hV : V ≤ inter P.cover.U t)
    (h₀ : V ≤ inter P.cover.U (t ∘ Fin.succAbove 0))
    (h₁ : V ≤ inter P.cover.U (t ∘ Fin.succAbove 1))
    (h₂ : V ≤ inter P.cover.U (t ∘ Fin.succAbove 2)) :
    xRes P x (t ∘ Fin.succAbove 0) h₀ - xRes P x (t ∘ Fin.succAbove 1) h₁ +
      xRes P x (t ∘ Fin.succAbove 2) h₂ = 0 := by
  have hd := AbelianDeformLineTwist.iCycles_d_apply P.cover.U (structureSections P.fibre) 1 x
  have h0 := congrArg (cechπ P.cover.U (structureSections P.fibre) 2 t).hom hd
  rw [AbelianDeformLineTwist.cech_d_apply, map_zero] at h0
  let ev : (structureSections P.fibre).obj (Opposite.op (inter P.cover.U t)) →+
      Γ(P.fibre.left, V) :=
    { toFun := fun z => (P.fibre.left.presheaf.map (homOfLE hV).op).hom z
      map_zero' := map_zero _
      map_add' := map_add _ }
  have h1 := congrArg ev h0
  rw [map_sum, map_zero] at h1
  simp only [map_zsmul] at h1
  rw [AbelianDeformLineTwist.sum_fin_three_signs] at h1
  have e : ∀ (i : Fin 3) (hi : V ≤ inter P.cover.U (t ∘ Fin.succAbove i)),
      ev (((structureSections P.fibre).map (interMap P.cover.U t (Fin.succAbove i)).op).hom
        ((cechπ P.cover.U (structureSections P.fibre) 1 (t ∘ Fin.succAbove i)).hom
          (((structureCech P.fibre P.cover).iCycles 1).hom x))) =
        xRes P x (t ∘ Fin.succAbove i) hi :=
    fun i hi => Scheme.Modules.GlueOfCocycle.rO_rO _ _ _
  rw [← e 0 h₀, ← e 1 h₁, ← e 2 h₂]
  exact h1

/-- The twist derivation on an affine open `W` of `X` whose closed-fibre preimage lies in
the pair intersection `t` of the fibre cover: `h ↦ lift (x_t · ∂_v h̄) ⊗ a`. -/
private noncomputable def twistComp (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (t : Fin 2 → P.cover.ι) (W : X.Opens)
    (hW : IsAffineOpen W) (hWt : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t) :
    AbelianDeformGluing.derivationsAt (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R)) W :=
  letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  letI := sectionAlg P.fibre.hom (P.reduction ⁻¹ᵁ W)
  liftTensorDerivation (P.reduction.app W).hom (reduction_app_surjective P hW)
    (ρ.comp π : R' →+* k) (reduction_app_algebraMap π ρ P.square hW) a
    (tmul_eq_of_reduction_eq π ρ hπ hsmall P.square hW a)
    (fun z => xRes P x t hWt *
      tDer P.fibre P.group v _ (isAffineOpen_preimage_reduction P hW) z)
    (fun z z' => by rw [tDer_add, mul_add])
    (fun c z => by rw [tDer_smul, mul_left_comm])
    (fun z z' => by rw [tDer_mul]; ring)

private theorem twistComp_apply (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (t : Fin 2 → P.cover.ι) (W : X.Opens)
    (hW : IsAffineOpen W) (hWt : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t) (h y : Γ(X, W))
    (hy : (P.reduction.app W).hom y = xRes P x t hWt *
      tDer P.fibre P.group v _ (isAffineOpen_preimage_reduction P hW)
        ((P.reduction.app W).hom h)) :
    letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
    twistComp π ρ hπ hsmall P x v a t W hW hWt h = y ⊗ₜ[R'] a :=
  letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  letI := sectionAlg P.fibre.hom (P.reduction ⁻¹ᵁ W)
  liftTensorDerivation_apply _ _ _ _ _ _ _ _ _ _ h y hy

private theorem twistComp_congr (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) {t₁ t₂ : Fin 2 → P.cover.ι} (e : t₁ = t₂) (W : X.Opens)
    (hW : IsAffineOpen W) (h₁ : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t₁)
    (h₂ : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t₂) (h : Γ(X, W)) :
    twistComp π ρ hπ hsmall P x v a t₁ W hW h₁ h = twistComp π ρ hπ hsmall P x v a t₂ W hW h₂ h := by
  subst e
  rfl

private theorem twistComp_restrict (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (t : Fin 2 → P.cover.ι) (V W : X.Opens)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hVt : P.reduction ⁻¹ᵁ V ≤ inter P.cover.U t)
    (hWt : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t) (e : V ≤ W) (h : Γ(X, W)) :
    AbelianDeformGluing.restrictIdealCoefficient (f ≫ σ[(π : R' →+* R)])
        (RingHom.ker (π : R' →+* R)) e (twistComp π ρ hπ hsmall P x v a t W hW hWt h) =
      twistComp π ρ hπ hsmall P x v a t V hV hVt
        (Scheme.TwoAffineOpenCover.restrictAlgHom (f ≫ σ[(π : R' →+* R)]) e h) := by
  let _ := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  let _ := sectionAlg (f ≫ σ[(π : R' →+* R)]) V
  have hW₀ := isAffineOpen_preimage_reduction P hW
  have hV₀ := isAffineOpen_preimage_reduction P hV
  have hle : P.reduction ⁻¹ᵁ V ≤ P.reduction ⁻¹ᵁ W := fun _ hz => e hz
  obtain ⟨y, hy⟩ := reduction_app_surjective P hW
    (xRes P x t hWt * tDer P.fibre P.group v _ hW₀ ((P.reduction.app W).hom h))
  rw [twistComp_apply π ρ hπ hsmall P x v a t W hW hWt h y hy]
  refine (TensorProduct.map_tmul _ _ y a).trans
    (twistComp_apply π ρ hπ hsmall P x v a t V hV hVt _ _ ?_).symm
  change (P.reduction.app V).hom ((X.presheaf.map (homOfLE e).op).hom y) =
    xRes P x t hVt * tDer P.fibre P.group v _ hV₀
      ((P.reduction.app V).hom ((X.presheaf.map (homOfLE e).op).hom h))
  rw [app_presheaf_map P.reduction e hle y, app_presheaf_map P.reduction e hle h, hy, map_mul,
    ← tDer_restrict P.fibre P.group v _ _ hW₀ hV₀ hle]
  congr 1
  exact Scheme.Modules.GlueOfCocycle.rO_rO _ _ _

/-- The twist derivations on the affine opens below a pair intersection of `K`, at the
matching pair of the fibre cover. -/
private noncomputable def twistOn (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (s : Fin 2 → K.ι) :
    AbelianDeformGluing.derivationsOn (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R))
      (inter K.U s) :=
  ⟨fun W => twistComp π ρ hπ hsmall P x v a (P.index.symm ∘ s) W.val W.2.2
      (preimage_le_of_index P W.2.1),
    fun V W e h => twistComp_restrict π ρ hπ hsmall P x v a _ V.val W.val V.2.2 W.2.2
      (preimage_le_of_index P V.2.1) (preimage_le_of_index P W.2.1) e h⟩

private theorem twistComp_alt_sum (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (W : X.Opens) (hW : IsAffineOpen W)
    (t₀ t₁ t₂ : Fin 2 → P.cover.ι) (h₀ : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t₀)
    (h₁ : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t₁) (h₂ : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U t₂)
    (h : Γ(X, W)) (hx : xRes P x t₀ h₀ - xRes P x t₁ h₁ + xRes P x t₂ h₂ = 0) :
    letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
    twistComp π ρ hπ hsmall P x v a t₀ W hW h₀ h - twistComp π ρ hπ hsmall P x v a t₁ W hW h₁ h +
      twistComp π ρ hπ hsmall P x v a t₂ W hW h₂ h = 0 := by
  let _ := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  have hW₀ := isAffineOpen_preimage_reduction P hW
  obtain ⟨y₀, hy₀⟩ := reduction_app_surjective P hW
    (xRes P x t₀ h₀ * tDer P.fibre P.group v _ hW₀ ((P.reduction.app W).hom h))
  obtain ⟨y₁, hy₁⟩ := reduction_app_surjective P hW
    (xRes P x t₁ h₁ * tDer P.fibre P.group v _ hW₀ ((P.reduction.app W).hom h))
  obtain ⟨y₂, hy₂⟩ := reduction_app_surjective P hW
    (xRes P x t₂ h₂ * tDer P.fibre P.group v _ hW₀ ((P.reduction.app W).hom h))
  rw [twistComp_apply π ρ hπ hsmall P x v a t₀ W hW h₀ h y₀ hy₀,
    twistComp_apply π ρ hπ hsmall P x v a t₁ W hW h₁ h y₁ hy₁,
    twistComp_apply π ρ hπ hsmall P x v a t₂ W hW h₂ h y₂ hy₂,
    ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul,
    tmul_eq_of_reduction_eq π ρ hπ hsmall P.square hW a _ 0 (by
      rw [map_add, map_sub, hy₀, hy₁, hy₂, map_zero, ← sub_mul, ← add_mul, hx, zero_mul]),
    TensorProduct.zero_tmul]

/-- Step c3 of unit 17c: a derivation 1-cycle with the twist normalization at `(x, v, a)`.
Statement and source: `exists_twistNormalized_derivation_cycle`. -/
theorem exists_twistNormalized_derivation_cycle_aux
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    {g₀ : Scheme.Modules.UnitCocycle P.cover.U} (C : TranslationCocycle P.fibre P.group g₀)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) :
    ∃ ξ : CD[f; (π : R' →+* R); K].cycles 1,
      (∀ (t : Fin 2 → P.cover.ι)
          (W : {W : X.Opens // W ≤ inter K.U (P.index ∘ t) ∧ IsAffineOpen W})
          (hW : P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U t)
          (h y : Γ(X, W.val)) (d : Γ(P.fibre.left, P.reduction ⁻¹ᵁ W.val)),
          (let pv := tangentPoint P.fibre P.group v
           let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
           let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
           let U₀ := P.reduction ⁻¹ᵁ W.val
           (tr.appLE U₀ (proj ⁻¹ᵁ U₀) (le_of_eq (C.opens_eq v U₀))).hom
                ((P.reduction.app W.val).hom h) =
              (proj.app U₀).hom ((P.reduction.app W.val).hom h) +
                epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
          (P.reduction.app W.val).hom y =
            (P.fibre.left.presheaf.map (homOfLE hW).op).hom
              ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
                (((structureCech P.fibre P.cover).iCycles 1).hom x)) * d →
          letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W.val
          ((cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
              (RingHom.ker (π : R' →+* R))) 1 (P.index ∘ t)).hom
              ((CD[f; (π : R' →+* R); K].iCycles 1).hom ξ)).val W h =
            y ⊗ₜ[R'] a) := by
  obtain ⟨ξc, hξc⟩ : ∃ ξc : CD[f; (π : R' →+* R); K].X 1, ∀ s : Fin 2 → K.ι,
      (cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R))) 1
        s).hom ξc = twistOn π ρ hπ hsmall P x v a s :=
    ⟨AbelianDeformLineTwist.cechElem K.U _ (fun s => twistOn π ρ hπ hsmall P x v a s),
      fun s => AbelianDeformLineTwist.π_cechElem K.U _ _ s⟩
  have hd : (CD[f; (π : R' →+* R); K].d 1 2).hom ξc = 0 := by
    apply AbelianDeformLineTwist.cech_ext K.U
    intro u
    change (cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
          (RingHom.ker (π : R' →+* R))) (1 + 1) u).hom
        ((((cechComplexFunctor K.U).obj (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
          (RingHom.ker (π : R' →+* R)))).d 1 (1 + 1)).hom ξc) =
      (cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
          (RingHom.ker (π : R' →+* R))) 2 u).hom 0
    rw [AbelianDeformLineTwist.cech_d_apply, map_zero, AbelianDeformLineTwist.sum_fin_three_signs]
    simp only [hξc]
    refine Subtype.ext (funext fun W => ?_)
    let _ := sectionAlg (f ≫ σ[(π : R' →+* R)]) W.val
    refine Derivation.ext fun h => ?_
    have hWk : ∀ i : Fin 3,
        P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U (P.index.symm ∘ (u ∘ Fin.succAbove i)) :=
      fun i => preimage_le_of_index P (W.2.1.trans (leOfHom (interMap K.U u (Fin.succAbove i))))
    exact twistComp_alt_sum π ρ hπ hsmall P x v a W.val W.2.2
      (P.index.symm ∘ (u ∘ Fin.succAbove 0)) (P.index.symm ∘ (u ∘ Fin.succAbove 1))
      (P.index.symm ∘ (u ∘ Fin.succAbove 2)) (hWk 0) (hWk 1) (hWk 2) h
      (xRes_cocycle P x (P.index.symm ∘ u) (preimage_le_of_index P W.2.1) _ _ _)
  have hnext : (ComplexShape.up ℕ).next 1 = 2 := CochainComplex.next ℕ 1
  have hξ : (CD[f; (π : R' →+* R); K].iCycles 1).hom
      (CD[f; (π : R' →+* R); K].cyclesMk ξc 2 hnext hd) = ξc :=
    CD[f; (π : R' →+* R); K].i_cyclesMk ξc 2 hnext hd
  refine ⟨CD[f; (π : R' →+* R); K].cyclesMk ξc 2 hnext hd, ?_⟩
  intro t W hW h y d H1 H2
  rw [hξ, hξc]
  have ht : P.index.symm ∘ (P.index ∘ t) = t := funext fun i => P.index.symm_apply_apply (t i)
  exact (twistComp_congr π ρ hπ hsmall P x v a ht W.val W.2.2 (preimage_le_of_index P W.2.1) hW
    h).trans (twistComp_apply π ρ hπ hsmall P x v a t W.val W.2.2 hW h y
      (H2.trans (congrArg (xRes P x t hW * ·)
        (tDer_eq_of_translate (isAffineOpen_preimage_reduction P W.2.2) _ _ _ H1).symm)))

/-- Step c4 of unit 17c: for a derivation 1-cycle with the twist normalization at
`(x, v, a)` and a closed-fibre logarithmic-derivative cycle `c` of `v`, an ideal 2-cycle
representing the logarithmic derivative with the cup normalization at `(x, c, a)`.
Statement and source: `exists_cupNormalized_logDerivative_cycle`. -/
theorem exists_cupNormalized_logDerivative_cycle_aux
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (A : LiftAtlas (π : R' →+* R) f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (g : Scheme.Modules.UnitCocycle K.U)
    {g₀ : Scheme.Modules.UnitCocycle P.cover.U} (C : TranslationCocycle P.fibre P.group g₀)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (ξ : CD[f; (π : R' →+* R); K].cycles 1)
    (c : (structureCech P.fibre P.cover).cycles 1)
    (hξ : ∀ (t : Fin 2 → P.cover.ι)
        (W : {W : X.Opens // W ≤ inter K.U (P.index ∘ t) ∧ IsAffineOpen W})
        (hW : P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U t)
        (h y : Γ(X, W.val)) (d : Γ(P.fibre.left, P.reduction ⁻¹ᵁ W.val)),
        (let pv := tangentPoint P.fibre P.group v
         let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
         let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
         let U₀ := P.reduction ⁻¹ᵁ W.val
         (tr.appLE U₀ (proj ⁻¹ᵁ U₀) (le_of_eq (C.opens_eq v U₀))).hom
              ((P.reduction.app W.val).hom h) =
            (proj.app U₀).hom ((P.reduction.app W.val).hom h) +
              epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
        (P.reduction.app W.val).hom y =
          (P.fibre.left.presheaf.map (homOfLE hW).op).hom
            ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x)) * d →
        letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W.val
        ((cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
            (RingHom.ker (π : R' →+* R))) 1 (P.index ∘ t)).hom
            ((CD[f; (π : R' →+* R); K].iCycles 1).hom ξ)).val W h =
          y ⊗ₜ[R'] a)
    (hc : ∀ (t : Fin 2 → P.cover.ι)
        (hle : inter P.cover.U t ≤
          P.reduction ⁻¹ᵁ (K.U (P.index (t 0)) ⊓ K.U (P.index (t 1)))),
        (let pv := tangentPoint P.fibre P.group v
         let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
         let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
         let U₀ := inter P.cover.U t
         let unit := (P.reduction.appLE _ U₀ hle).hom (g.u (P.index (t 0)) (P.index (t 1)))
         let c₀ := (cechπ P.cover.U (structureSections P.fibre) 1 t).hom
            (((structureCech P.fibre P.cover).iCycles 1).hom c)
         (tr.appLE U₀ (proj ⁻¹ᵁ U₀) (le_of_eq (C.opens_eq v U₀))).hom unit =
            (1 + epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom c₀) *
              (proj.app U₀).hom unit)) :
    ∃ (δ : (idealCech L.reduction B.cover).cycles 2)
      (l : ∀ s : Fin 3 → P.cover.ι, Γ(L.Y, inter B.cover.U (P.index ∘ s)))
      (hle : ∀ s : Fin 3 → P.cover.ι,
        inter P.cover.U s ≤ (P.reduction ≫ L.reduction) ⁻¹ᵁ inter B.cover.U (P.index ∘ s)),
      B.RepresentsLogDerivative (fun s => hAff s) g ξ δ ∧
      (∀ s, ((P.reduction ≫ L.reduction).appLE (inter B.cover.U (P.index ∘ s))
          (inter P.cover.U s) (hle s)).hom (l s) =
        cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s
          ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ front[1, 1])).hom
            (((structureCech P.fibre P.cover).iCycles 1).hom x))
          ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ back[1, 1])).hom
            (((structureCech P.fibre P.cover).iCycles 1).hom c))) ∧
      (∀ s, ((cechπ B.cover.U (idealPresheaf L.reduction) 2 (P.index ∘ s)).hom
          (((idealCech L.reduction B.cover).iCycles 2).hom δ)).val =
        letI := sectionAlg L.g (inter B.cover.U (P.index ∘ s))
        l s * algebraMap R' Γ(L.Y, inter B.cover.U (P.index ∘ s)) (a : R')) := by
  have hAffY : ∀ {m : ℕ} (s : Fin (m + 1) → K.ι), IsAffineOpen (inter B.cover.U s) :=
    fun s => isAffineOpen_inter_liftCover_of_small π ρ hπ hsmall hAff B s
  have hpre : ∀ i, P.cover.U i = (P.reduction ≫ L.reduction) ⁻¹ᵁ B.cover.U (P.index i) :=
    fun i => (P.preimage i).trans
      (congrArg (fun V => P.reduction ⁻¹ᵁ V) (B.preimage (P.index i)).symm)
  have hpreP : ∀ {m : ℕ} (r : Fin m → P.cover.ι),
      P.reduction ⁻¹ᵁ inter K.U (P.index ∘ r) = inter P.cover.U r := by
    intro m r
    rw [funext P.preimage,
      AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
    rfl
  have hle : ∀ s : Fin 3 → P.cover.ι,
      inter P.cover.U s ≤ (P.reduction ≫ L.reduction) ⁻¹ᵁ inter B.cover.U (P.index ∘ s) := by
    intro s
    rw [funext hpre, AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
    exact le_rfl
  -- The cup 2-cycle of `x` and `c`, and its lift to the ideal Čech complex tensored with `a`.
  obtain ⟨Cup⟩ := AbelianDeformCohomology.structureCech_cup_exists P.fibre P.cover
  obtain ⟨z, hz, -⟩ := Cup.represents (a := 1) (b := 1) x c
  obtain ⟨-, -, hsec⟩ := AbelianDeformIdealCechSteps.idealCech_homology_equiv_closedFibre_tensor
    π ρ hsmall f L.g L.reduction L.pullback P.fibre P.reduction P.square B.cover hAffY P.cover
    P.index hpre 2
  obtain ⟨l, δ, hl, hδ⟩ := hsec z a
  refine ⟨δ, l, hle, ?_, fun s => (hl s).trans (hz s), hδ⟩
  -- The logarithmic derivative on each triple intersection.
  intro s
  obtain ⟨s', rfl⟩ : ∃ s' : Fin 3 → P.cover.ι, s = P.index ∘ s' :=
    ⟨P.index.symm ∘ s, funext fun i => (P.index.apply_symm_apply (s i)).symm⟩
  intro t W hWt g₁₂ p Cd D cδ
  have hS : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U s' := (hpreP s').le
  have hW : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U (s' ∘ front[1, 1]) :=
    hS.trans (interMap P.cover.U s' front[1, 1]).le
  have hW₂ : P.reduction ⁻¹ᵁ W ≤ inter P.cover.U (s' ∘ back[1, 1]) :=
    hS.trans (interMap P.cover.U s' back[1, 1]).le
  let xf := (cechπ P.cover.U (structureSections P.fibre) 1 (s' ∘ front[1, 1])).hom
    (((structureCech P.fibre P.cover).iCycles 1).hom x)
  let cb := (cechπ P.cover.U (structureSections P.fibre) 1 (s' ∘ back[1, 1])).hom
    (((structureCech P.fibre P.cover).iCycles 1).hom c)
  let r : Γ(X, inter K.U (P.index ∘ s')) :=
    rO (AbelianDeformLineTwist.preimage_inter B (P.index ∘ s')).ge
      ((L.reduction.app (inter B.U (P.index ∘ s'))).hom (l s'))
  -- The closed-fibre image of `r` is the cup product.
  have hr : (P.reduction.app W).hom r =
      rO hS (cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s' xf cb) := by
    have e1 := app_rO P.reduction (AbelianDeformLineTwist.preimage_inter B (P.index ∘ s')).ge
      ((L.reduction.app (inter B.U (P.index ∘ s'))).hom (l s'))
    have e2 := ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE P.reduction L.reduction
      (inter B.U (P.index ∘ s')) (P.reduction ⁻¹ᵁ W) (hS.trans (hle s'))) (l s')
    have e3 := rO_appLE (P.reduction ≫ L.reduction) (hle s') hS (l s')
    exact e1.trans (e2.symm.trans (e3.symm.trans (congrArg (rO hS) ((hl s').trans (hz s')))))
  have hcupR : rO hS (cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s' xf cb) =
      (P.fibre.left.presheaf.map (homOfLE hW).op).hom xf * rO hW₂ cb := by
    simp only [cupComponent, map_mul]
    exact congrArg₂ (· * ·) (Scheme.Modules.GlueOfCocycle.rO_rO _ _ _)
      (Scheme.Modules.GlueOfCocycle.rO_rO _ _ _)
  have hy : (P.reduction.app W).hom (g₁₂ * r) =
      (P.fibre.left.presheaf.map (homOfLE hW).op).hom xf *
        (rO hW₂ cb * (P.reduction.app W).hom g₁₂) := by
    rw [map_mul, hr, hcupR]
    ring
  -- The translation identity for the transition unit, restricted to the triple intersection.
  have hle₂ : inter P.cover.U (s' ∘ back[1, 1]) ≤ P.reduction ⁻¹ᵁ
      (K.U (P.index ((s' ∘ back[1, 1]) 0)) ⊓ K.U (P.index ((s' ∘ back[1, 1]) 1))) := by
    rw [← hpreP (s' ∘ back[1, 1])]
    exact fun _ hx => le_inf (leOfHom (interπ K.U (P.index ∘ (s' ∘ back[1, 1])) 0))
      (leOfHom (interπ K.U (P.index ∘ (s' ∘ back[1, 1])) 1)) hx
  have htr := translate_restrict _ _ hW₂ _ (le_of_eq (C.opens_eq v (P.reduction ⁻¹ᵁ W)))
    (epsilonSection P.fibre) (epsilonSection_restrict P.fibre) _ cb (hc (s' ∘ back[1, 1]) hle₂)
  have hunit : rO hW₂ ((P.reduction.appLE _ _ hle₂).hom (g.u _ _)) =
      (P.reduction.app W).hom g₁₂ :=
    (rO_appLE P.reduction hle₂ hW₂ _).trans (app_rO P.reduction _ _).symm
  rw [hunit] at htr
  -- The derivation cycle on the triple intersection, by the twist normalization.
  let instW := sectionAlg (f ≫ σ[(π : R' →+* R)]) W
  have hD : D.val ⟨W, hWt, hAff (P.index ∘ s')⟩ g₁₂ = (g₁₂ * r) ⊗ₜ[R'] a :=
    hξ (s' ∘ front[1, 1]) ⟨W, hWt, hAff (P.index ∘ s')⟩ hW g₁₂ (g₁₂ * r)
      (rO hW₂ cb * (P.reduction.app W).hom g₁₂) htr hy
  have hg : IsUnit g₁₂ := (g.isUnit _ _).map _
  let l' : Γ(L.Y, inter B.U (P.index ∘ s')) := l s'
  have hcv : cδ.val = l' * @algebraMap R' Γ(L.Y, inter B.U (P.index ∘ s')) _ _
      (sectionAlg L.g (inter B.U (P.index ∘ s'))) (a : R') := hδ s'
  exact sections_eq_coeff_of_lift B (P.index ∘ s') (hAff (P.index ∘ s')) cδ.val l' a g₁₂ hg _
    hcv hD

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
