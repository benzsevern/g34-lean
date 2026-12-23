module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecialization
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedGoodOpen
public import HodgeLean.Foundations.Library.Hilbert.CTrimJointMapDefs

import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicRelativeLaw
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicOrderedLevel
import HodgeLean.Foundations.Library.Hilbert.CTrimFramedComparison
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Library.Curves.Picard.Families.ClosedKernelIso
import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Library.Families.ProjSpaceMapComp
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_sections_finite_projective_and_isSectionBasisOn_pullback_type0
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_of_field
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isOpen_forall_isSectionBasisOn_pullback_iff
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_exists_projPresentation_toProj_eq_and_locallyTrivial
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isSectionBasisOn_pullback_comp_iff_of_toProj_comp_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isSectionBasis_of_isSectionBasisOn_pullback_id
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedIncidence
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedRestriction
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open GoodReductionJacobian NeronModelInfra
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open HodgeLean.Foundations.Library.Families (projSpace_map_comp_eq_id)
open scoped Manifold

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (GraphCubeFrameData.n (graphCubeFrameAt b))
local notation "loc(" R ", " s ")" => IsScalarTower.toAlgHom ℂ R (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}
local notation "p(" b ", " S ")" => pullback.snd (Over.hom (X(b))) (Over.hom (coefficientSpec S))
local notation "f₀(" b ", " A ")" =>
  (Scheme.IdealSheafData.subschemeι (RetainedCubicFlatChart.J A) ≫
    p(b, Localization.Away (RetainedCubicFlatChart.s A)))
local notation "Tests(" q ", " s ")" => {w : _ // q w s ≠ 0}

namespace G34RetainedCubicDirectBProofs

private theorem productMap_fst_step (X : Over (Spec ↧ℂ)) {T S : Over (Spec ↧ℂ)}
    (t : T ⟶ S) : productMap X t ≫ pullback.fst X.hom S.hom = pullback.fst X.hom T.hom := by
  change pullback.lift (pullback.fst X.hom T.hom ≫ 𝟙 X.left)
    (pullback.snd X.hom T.hom ≫ t.left) _ ≫ pullback.fst X.hom S.hom = _
  rw [pullback.lift_fst, Category.comp_id]

private theorem coefficientSpecMap_comp_step {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] (a : R →ₐ[ℂ] S) (b : S →ₐ[ℂ] T) :
    coefficientSpecMap b ≫ coefficientSpecMap a = coefficientSpecMap (b.comp a) := by
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom b.toRingHom)).symm

private theorem eqToHom_f_step {N n : ℕ} {W : Type} (F : W → FramedPolarisedAbelianScheme 8 N n ℂ)
    {v v' : W} (h : v = v') : eqToHom (congrArg (fun u ↦ (F u).A) h) ≫ (F v').f = (F v).f := by
  subst h
  exact Category.id_comp _

private theorem eqToHom_toProj_step {N n : ℕ} {W : Type} (F : W → FramedPolarisedAbelianScheme 8 N n ℂ)
    {v v' : W} (h : v = v') :
    eqToHom (congrArg (fun u ↦ (F u).A) h) ≫ (F v').frame.toProj = (F v).frame.toProj := by
  subst h
  exact Category.id_comp _

private theorem orderedMark_eqToHom_step {N n : ℕ} {W : Type}
    (F : W → FramedPolarisedAbelianScheme 8 N n ℂ) {v v' : W} (h : v = v') (j : Fin 17) :
    orderedMark (F v) j ≫ eqToHom (congrArg (fun u ↦ (F u).A) h) = orderedMark (F v') j := by
  subst h
  exact Category.comp_id _

private theorem projective_embedding_step {S : Type} [CommRing S] [Algebra ℂ S]
    (n : ℕ) {Y : Scheme} (ι : Y ⟶ Product (degreeProjectiveSpace n) (coefficientSpec S))
    [IsClosedImmersion ι] :
    ∃ (j : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)),
      IsClosedImmersion j ∧ j ≫ ProjSpace.π S n =
        ι ≫ pullback.snd (degreeProjectiveSpace n).hom (coefficientSpec S).hom ∧
      j ≫ ProjSpace.map ℂ S n =
        ι ≫ pullback.fst (degreeProjectiveSpace n).hom (coefficientSpec S).hom := by
  let sq := ProjSpace.isPullback_map ℂ S n
  refine ⟨ι ≫ sq.isoPullback.inv, inferInstance, ?_, ?_⟩
  · exact Category.assoc _ _ _ |>.trans (congrArg (ι ≫ ·) sq.isoPullback_inv_snd)
  · exact Category.assoc _ _ _ |>.trans (congrArg (ι ≫ ·) sq.isoPullback_inv_fst)

private theorem comap_field_ideal_step {R K : Type} [CommRing R] [Field K] (q : R →+* K)
    (p : PrimeSpectrum K) : (PrimeSpectrum.comap q p).asIdeal = RingHom.ker q := by
  have : p.asIdeal.IsPrime := p.isPrime
  change Ideal.comap q p.asIdeal = _
  rw [Ideal.eq_bot_of_prime p.asIdeal]
  rfl

private theorem finitePresentation_of_proper_step {S : Type} [CommRing S] [IsNoetherianRing S]
    {Y : Scheme} (f : Y ⟶ Spec ↧S) (hf : IsProper f) : LocallyOfFinitePresentation f :=
  (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f)).mpr hf.toLocallyOfFiniteType

private theorem numerator_basicOpen_step {R : Type} [CommRing R] (s : R)
    (r : Localization.Away s) :
    ∃ num : R, PrimeSpectrum.basicOpen (algebraMap R (Localization.Away s) num) =
      PrimeSpectrum.basicOpen r := by
  obtain ⟨m, num, hnum⟩ := IsLocalization.Away.surj s r
  refine ⟨num, ?_⟩
  rw [← hnum, PrimeSpectrum.basicOpen_mul]
  refine le_antisymm inf_le_left (le_inf le_rfl fun p _ ↦ ?_)
  exact p.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_pow_isUnit s m)

private theorem detects_localization_step {R W : Type} [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (d : R) (hdetect : ∀ x, (∀ w, q w x = 0) → x = 0)
    (U : Set W) (hU : U = {w | q w d ≠ 0})
    (Q : U → Localization.Away d →ₐ[ℂ] ℂ)
    (hQ : ∀ w x, Q w (algebraMap R (Localization.Away d) x) = q w.val x) :
    ∀ x, (∀ w, Q w x = 0) → x = 0 := by
  intro x hx
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj d x
  have hda : d * a = 0 := hdetect _ fun w ↦ by
    rw [map_mul]
    by_cases hw : q w d = 0
    · rw [hw, zero_mul]
    · let v : U := ⟨w, hU.symm ▸ hw⟩
      rw [← hQ v a, ← ha, map_mul, hx v, zero_mul, mul_zero]
  have h := congrArg (algebraMap R (Localization.Away d)) hda
  rw [map_mul, map_zero] at h
  have ha0 := (IsLocalization.Away.algebraMap_isUnit d).mul_left_cancel (h.trans (mul_zero _).symm)
  rw [ha0] at ha
  exact (IsLocalization.Away.algebraMap_pow_isUnit d m).mul_right_cancel (ha.trans (zero_mul _).symm)

private theorem presentation_over_step {S : Type} [CommRing S] {N : ℕ} {Y : Scheme.{0}}
    (φ : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S))
    (f : Y ⟶ Spec (CommRingCat.of S)) (hf : φ ≫ ProjSpace.π S N = f) :
    ∃ (M : Y.Modules) (𝔓 : Scheme.Modules.ProjPresentation M f N),
      𝔓.toProj = φ ∧ Scheme.Modules.IsInvertible M := by
  subst hf
  obtain ⟨M, 𝔓, h𝔓, hloc⟩ := ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial φ
  exact ⟨M, 𝔓, h𝔓, ⟨hloc⟩⟩

/-- The fibre inclusion of a pointed chart, followed by its embedding, is the prescribed frame
of the fibre after coefficient extension. -/
private theorem chart_j_embedding
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    {A : RetainedCubicFlatChart A₃ i} {F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ}
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    {e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w))}
    (hEmb : ∀ w : Tests(q₀, A.s), (e₀ w).hom ≫ pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫
      A.J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom =
        (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val)
    {r : Localization.Away A.s} (G : PointedGoodChart A F e₀ r) (w : G.U) :
    letI : Algebra G.ring ℂ := (G.eval w).toRingHom.toAlgebra
    G.j w ≫ G.embedding = (F (G.forget w).val).frame.toProj ≫ ProjSpace.map G.ring ℂ (N(b)) := by
  let _ : Algebra G.ring ℂ := (G.eval w).toRingHom.toAlgebra
  have hmap := projSpace_map_comp_eq_id ℂ G.ring (RingHom.ext (G.eval w).commutes) (N(b))
  apply (ProjSpace.coefficientExtension_isPullback ℂ G.ring (N(b))).hom_ext
  · have h1 : G.j w ≫ G.ι ≫
        pullback.fst (X(b)).hom (coefficientSpec G.ring).hom =
        (e₀ (G.forget w)).hom ≫ pullback.fst (f₀(b, A)) (spec(A.q' (G.forget w))) ≫
          A.J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom := by
      rw [← productMap_fst_step (X(b)) (coefficientSpecMap G.localize)]
      have ht := G.toRaw_embedded
      have hr := G.e_restricted w
      calc
        _ = (G.e w).hom ≫ pullback.fst G.f (G.t w) ≫ (G.ι ≫
              productMap (X(b)) (coefficientSpecMap G.localize)) ≫
              pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom := by
          simp only [PointedGoodChart.j, Category.assoc]
        _ = (G.e w).hom ≫ pullback.fst G.f (G.t w) ≫ G.toRaw ≫ A.J.subschemeι ≫
              pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom := by
          rw [← ht, Category.assoc]
        _ = _ := by
          have hr' := congrArg (· ≫ A.J.subschemeι ≫
            pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom) hr
          simpa only [Category.assoc] using hr'
    calc
      _ = G.j w ≫ G.ι ≫ pullback.fst (X(b)).hom (coefficientSpec G.ring).hom := by
        rw [Category.assoc, G.embedding_toAmbient]
      _ = (F (G.forget w).val).frame.toProj := by
        rw [h1, hEmb (G.forget w), hframe]
      _ = _ := by
        rw [Category.assoc, hmap, Category.comp_id]
  · have hw := (ProjSpace.coefficientExtension_isPullback G.ring ℂ (N(b))).w
    calc
      _ = G.j w ≫ G.f := by rw [Category.assoc, G.embedding_over]
      _ = (F (G.forget w).val).f ≫ G.t w := by
        simp only [PointedGoodChart.j, Category.assoc]
        rw [pullback.condition, ← Category.assoc, G.e_over]
      _ = _ := by
        rw [Category.assoc, hw, ← Category.assoc, (F (G.forget w).val).frame.toProj_π]

/-- Assembly: a pointed good chart whose pullback of `𝒪(1)` has its coordinate sections as a
section basis carries the framed model in the joint map's form. -/
theorem directB_of_sectionBasisChart
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (hn : 3 ≤ n)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    {e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w))}
    (hEmb : ∀ w : Tests(q₀, A.s), (e₀ w).hom ≫ pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫
      A.J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom =
        (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val)
    {r : Localization.Away A.s} (G : PointedGoodChart A F e₀ r)
    (hQ : EvaluationsOver G.localize (fun w ↦ A.q' (G.forget w)) G.eval)
    (hdetect : ∀ x, (∀ w, G.eval w x = 0) → x = 0)
    (hbundle : AbelianSchemePropertyBundle G.ring G.f)
    (hdim : ∀ s, topologicalKrullDim ↥(G.f.base ⁻¹' {s}) = 8)
    (hzero : G.zero.1 ≫ G.ι = G.η 0)
    (hzero' : ∀ w, orderedMark (F (G.forget w).val) 0 ≫ G.j w = G.t w ≫ G.zero.1)
    (M : G.J.subscheme.Modules) (𝔓 : Scheme.Modules.ProjPresentation M G.f (N(b)))
    (h𝔓 : 𝔓.toProj = G.embedding) (hM : Scheme.Modules.IsInvertible M)
    (hbasis : Scheme.Modules.IsSectionBasis G.f M 𝔓.σ) :
    ∃ (s : R₀) (q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ)
      (F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s))
      (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val)),
      (∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j) ∧
      ∀ w, FramedBaseChangeAlong (q_s w).toRingHom F_S (F w.val)
        ((C.e w).hom ≫ pullback.fst F_S.f (spec(q_s w))) := by
  have hmem (w : Retained(q₀, A.s * G.numerator)) : w.val ∈ G.U := by
    rw [← SetLike.mem_coe, G.U_eq]
    exact w.property
  let toU : Retained(q₀, A.s * G.numerator) → G.U := fun w ↦ ⟨w.val, hmem w⟩
  let q_s : Retained(q₀, A.s * G.numerator) → G.ring →ₐ[ℂ] ℂ := fun w ↦ G.eval (toU w)
  have : Algebra.FiniteType ℂ G.ring := Algebra.FiniteType.trans (S := R₀) inferInstance inferInstance
  have : IsProper (X(b)).hom := inferInstanceAs (IsProper (ProjSpace.π ℂ (N(b))))
  have : IsSeparated (p(b, G.ring)) := inferInstance
  have : IsClosedImmersion G.embedding := G.embedding_closed
  have hva : Scheme.Modules.ClosedImmersionBySections M G.f := ⟨N(b), 𝔓, h𝔓 ▸ G.embedding_closed⟩
  obtain ⟨L, hL1, hLc, hLw⟩ := retainedCubic_relativeLaw G.f hbundle G.embedding G.embedding_closed
    G.embedding_over G.zero (fun _ _ _ s ↦ hbundle.baseChange_of_field s) G.eval
    (fun w ↦ F (G.forget w).val) G.e G.e_over hzero'
  let η : Fin 17 → SchemeHomOver (𝟙 (Spec ↧G.ring)) (p(b, G.ring)) := fun j ↦ ⟨G.η j, G.η_section j⟩
  obtain ⟨_, _, _, P, hP, hPm⟩ := retainedCubic_orderedLevel G.f L hLc hbundle G.ι (p(b, G.ring)) rfl
    G.eval hdetect hn (fun w ↦ (F (G.forget w).val).toPolarisedAbelianScheme) G.e G.e_over hLw η
    (fun w l ↦ G.e_marks w l.succ)
  have hfin := (AbelianSchemePropertyBundle.sections_finite_projective_and_isSectionBasisOn_pullback_type0
    L hbundle M hM hva).2.2.2 𝔓.σ hbasis
  let F_S : FramedPolarisedAbelianScheme 8 (N(b)) n G.ring :=
    { A := G.J.subscheme
      f := G.f
      L := L
      comm := hLc
      bundle := hbundle
      dim_fibre := hdim
      P := P
      P_torsion := hP.torsion
      P_indep := hP.indep
      P_span := hP.span
      pol := M
      pol_isInvertible := hM
      pol_veryAmple := hva
      pol_finrank := hfin
      frame := 𝔓
      frame_isClosedImmersion := h𝔓 ▸ G.embedding_closed
      frame_basis := hbasis }
  have hfv (w : Retained(q₀, A.s * G.numerator)) : w.val = (G.forget (toU w)).val :=
    (G.forget_val (toU w)).symm
  let e : ∀ w : Retained(q₀, A.s * G.numerator), (F w.val).A ≅ pullback F_S.f (spec(q_s w)) :=
    fun w ↦ eqToIso (congrArg (fun u ↦ (F u).A) (hfv w)) ≪≫ G.e (toU w)
  let C : A7MarkedEmbeddedFibres A₃ (A.s * G.numerator) q_s F_S (fun w ↦ F w.val) := {
    centre := by
      have h := G.centre_mem
      rw [← SetLike.mem_coe, G.U_eq] at h
      exact h
    evaluationsOver := by
      intro w
      apply AlgHom.ext
      intro x
      have h1 := DFunLike.congr_fun G.localize_comp x
      have h2 := DFunLike.congr_fun (hQ (toU w)) (loc(R₀, A.s) x)
      have h3 := DFunLike.congr_fun (A.overLocalization (G.forget (toU w))) x
      change G.eval (toU w) (loc(R₀, A.s * G.numerator) x) = q₀ w.val x
      rw [← h1]
      exact h2.trans (h3.trans (congrArg (fun v ↦ q₀ v x) (hfv w).symm))
    detects := fun x hx ↦ hdetect x fun w ↦ hx ⟨w.val, by
      have h := w.property
      rw [← SetLike.mem_coe, G.U_eq] at h
      exact h⟩
    J := G.J
    model := Iso.refl _
    model_base := Category.id_comp _
    model_proj := by
      change 𝟙 _ ≫ G.ι ≫ _ = 𝔓.toProj ≫ _
      rw [Category.id_comp, h𝔓, G.embedding_toAmbient]
    flat := G.flat
    comap := by
      intro w
      have hloc : (q_s w).comp G.localize = A.q' (G.forget (toU w)) := hQ (toU w)
      rw [G.J_eq, ← Scheme.IdealSheafData.comap_comp,
        ← HodgeLean.Foundations.Curves.Picard.Families.productMap_comp,
        coefficientSpecMap_comp_step, hloc, A.comap]
      have hC : (coefficientSpec ℂ).hom = 𝟙 (Spec ↧ℂ) := by
        change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
        rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
      let jj := pullback.lift (f := (X(b)).hom) (g := (coefficientSpec ℂ).hom)
        (F w.val).frame.toProj (F w.val).f (by
          calc
            _ = (F w.val).f := (F w.val).frame.toProj_π
            _ = _ := ((congrArg (fun m ↦ (F w.val).f ≫ m) hC).trans (Category.comp_id _)).symm)
      change retainedCubicIdeal (b := b) (G.forget (toU w)).val.val = jj.ker
      rw [← hfv w]
      have : IsIso (coefficientSpec ℂ).hom := hC.symm ▸ (Iso.refl (Spec ↧ℂ)).isIso_hom
      let rr := pullback.fst (X(b)).hom (coefficientSpec ℂ).hom
      have : IsIso rr := inferInstanceAs (IsIso (pullback.fst (X(b)).hom (coefficientSpec ℂ).hom))
      change (retainedCubicImmersion (b := b) w.val.val).ker.comap rr = jj.ker
      have hj : jj ≫ rr = (F w.val).frame.toProj := pullback.lift_fst _ _ _
      have hj' : jj = (F w.val).frame.toProj ≫ (asIso rr).inv :=
        (Iso.eq_comp_inv _).mpr hj
      have : IsIso (δ w.val).hom.left :=
        inferInstanceAs (IsIso ((Over.forget _).map (δ w.val).hom))
      have : IsClosedImmersion (F w.val).frame.toProj := (F w.val).frame_isClosedImmersion
      rw [← Scheme.Hom.ker_comp_of_isIso (δ w.val).hom.left, ← hframe, hj']
      exact (HodgeLean.Foundations.Curves.Picard.Families.closed_kernel_iso _ (asIso rr)).symm
    η := G.η
    η_section := G.η_section
    η_restricted := by
      intro j
      rw [← G.localize_comp, ← coefficientSpecMap_comp_step,
        HodgeLean.Foundations.Curves.Picard.Families.productMap_comp, ← Category.assoc,
        G.η_restricted j, Category.assoc, A.η_restricted j, ← Category.assoc, ← Spec.map_comp]
      rfl
    e := e
    e_over := by
      intro w
      change (eqToHom (congrArg (fun u ↦ (F u).A) (hfv w)) ≫ (G.e (toU w)).hom) ≫ _ = _
      rw [Category.assoc, G.e_over]
      exact eqToHom_f_step F (hfv w)
    e_embedded := by
      intro w
      have hje := chart_j_embedding δ hframe hEmb G (toU w)
      change (eqToHom (congrArg (fun u ↦ (F u).A) (hfv w)) ≫ (G.e (toU w)).hom) ≫ pullback.fst G.f (G.t (toU w)) ≫ 𝔓.toProj = _
      rw [h𝔓, Category.assoc]
      refine (congrArg (eqToHom (congrArg (fun u ↦ (F u).A) (hfv w)) ≫ ·)
        ((Category.assoc _ _ _).symm.trans hje)).trans ?_
      rw [← Category.assoc, eqToHom_toProj_step F (hfv w)]
    e_marks := by
      intro w j
      change orderedMark (F w.val) j ≫ (eqToHom (congrArg (fun u ↦ (F u).A) (hfv w)) ≫ (G.e (toU w)).hom) ≫ _ ≫ 𝟙 _ ≫ G.ι = _
      rw [Category.id_comp]
      have hm := orderedMark_eqToHom_step F (hfv w) j
      calc
        _ = (orderedMark (F w.val) j ≫ eqToHom (congrArg (fun u ↦ (F u).A) (hfv w))) ≫
              (G.e (toU w)).hom ≫ pullback.fst G.f (G.t (toU w)) ≫ G.ι :=
          (Category.assoc _ _ _).symm
        _ = _ := by
          rw [hm]
          exact G.e_marks (toU w) j }
  have hmarks : ∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j := by
    intro j
    change orderedMark F_S j ≫ 𝟙 _ ≫ G.ι = G.η j
    rw [Category.id_comp]
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · change (L.one (𝟙 _)).1 ≫ G.ι = G.η 0
      rw [hL1]
      exact hzero
    · exact (hPm l).2.1
  exact ⟨A.s * G.numerator, q_s, F_S, C, hmarks, ctrim_framedComparisonAt C hmarks⟩

/-- The pointed good chart of B1, shrunk once more inside FLT's section-basis open, so that
the coordinate sections of the pullback of `𝒪(1)` form a section basis. -/
theorem directB_sectionBasisChart
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (he₀ : ∀ w, (e₀ w).hom ≫ pullback.snd (f₀(b, A)) (spec(A.q' w)) = (F w.val).f)
    (hmarks : ∀ w j, orderedMark (F w.val) j ≫ (e₀ w).hom ≫
      pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫ A.J.subschemeι = spec(A.q' w) ≫ A.η j)
    (hEmb : ∀ w : Tests(q₀, A.s), (e₀ w).hom ≫ pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫
      A.J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom =
        (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val) :
    ∃ (r : Localization.Away A.s) (G : PointedGoodChart A F e₀ r),
      EvaluationsOver G.localize (fun w ↦ A.q' (G.forget w)) G.eval ∧
      (∀ x, (∀ w, G.eval w x = 0) → x = 0) ∧
      AbelianSchemePropertyBundle G.ring G.f ∧
      (∀ s, topologicalKrullDim ↥(G.f.base ⁻¹' {s}) = 8) ∧
      (G.zero.1 ≫ G.ι = G.η 0) ∧
      (∀ w, orderedMark (F (G.forget w).val) 0 ≫ G.j w = G.t w ≫ G.zero.1) ∧
      ∃ (M : G.J.subscheme.Modules) (𝔓 : Scheme.Modules.ProjPresentation M G.f (N(b))),
        𝔓.toProj = G.embedding ∧ Scheme.Modules.IsInvertible M ∧
        Scheme.Modules.IsSectionBasis G.f M 𝔓.σ := by
  obtain ⟨_, _, G, hQ, _, _, hpr, hbun, _, hgeo, _, _⟩ :=
    retainedCubic_pointedGoodOpen A F e₀ hhol he₀ hmarks
  have : IsProper G.f := hpr
  have : Flat G.f := G.flat
  have : LocallyOfFinitePresentation G.f := G.finitePresentation
  have : IsClosedImmersion G.embedding := G.embedding_closed
  have hev (w : G.U) (y : R₀) : G.eval w (algebraMap R₀ G.ring y) = q₀ w.val y := by
    have h1 := DFunLike.congr_fun G.localize_comp y
    have h2 := DFunLike.congr_fun (hQ w) (loc(R₀, A.s) y)
    have h3 := DFunLike.congr_fun (A.overLocalization (G.forget w)) y
    calc
      _ = G.eval w (G.localize (loc(R₀, A.s) y)) := congrArg (G.eval w) h1.symm
      _ = A.q' (G.forget w) (loc(R₀, A.s) y) := h2
      _ = q₀ (G.forget w).val y := h3
      _ = q₀ w.val y := congrArg (fun v ↦ q₀ v y) (G.forget_val w)
  -- the line, its coordinate sections and FLT's section-basis open on the first chart
  obtain ⟨M, 𝔓, h𝔓, hM⟩ := presentation_over_step G.embedding G.f G.embedding_over
  have hva : Scheme.Modules.ClosedImmersionBySections M G.f := ⟨N(b), 𝔓, h𝔓 ▸ G.embedding_closed⟩
  obtain ⟨U, hUo, hU⟩ := AbelianSchemePropertyBundle.exists_isOpen_forall_isSectionBasisOn_pullback_iff
    hbun.hasGroupLaw.some hbun M hM hva 𝔓.σ
  -- the centre lies in it: the centre fibre carries the prescribed frame
  let wC : G.U := ⟨w₀, G.centre_mem⟩
  let v := (G.forget wC).val
  have hpbC : IsPullback (G.j wC) (F v).f G.f (G.t wC) :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, G.e_over]⟩
      (G.e wC) rfl (G.e_over wC)
  have hbasisC : Scheme.Modules.IsSectionBasisOn (F v).f
      ((Scheme.Modules.pullback (G.j wC)).obj M) ((G.j wC) ⁻¹ᵁ ⊤)
      (fun i ↦ Scheme.Modules.pullbackLocalSection (G.j wC) (𝔓.σ i)) := by
    let _ : Algebra G.ring ℂ := (G.eval wC).toRingHom.toAlgebra
    have heι : G.j wC ≫ 𝔓.toProj = (F v).frame.toProj ≫ ProjSpace.map G.ring ℂ (N(b)) := by
      rw [h𝔓]
      exact chart_j_embedding δ hframe hEmb G wC
    have hiff := Scheme.Modules.isSectionBasisOn_pullback_comp_iff_of_toProj_comp_eq 𝔓 (F v).frame
      (G.j wC) heι (F v).f (𝟙 _)
    have hid : IsPullback (𝟙 (F v).A) (F v).f (F v).f (Spec.map (CommRingCat.ofHom (RingHom.id ℂ))) := by
      rw [show CommRingCat.ofHom (RingHom.id ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
    have hF := (AbelianSchemePropertyBundle.sections_finite_projective_and_isSectionBasisOn_pullback_type0
      (F v).L (F v).bundle (F v).pol (F v).pol_isInvertible (F v).pol_veryAmple).2.2.1
      (F v).frame.σ (F v).frame_basis ℂ (RingHom.id ℂ) (F v).A (F v).f (𝟙 _) hid
    have h := hiff.mpr hF
    rwa [Category.id_comp] at h
  have hcent := (hU ℂ (G.eval wC).toRingHom (F v).A (F v).f (G.j wC) hpbC).mp hbasisC
  have hc : PrimeSpectrum.comap (G.eval wC).toRingHom default ∈ U := hcent ⟨default, rfl⟩
  obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, hxc, hxU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hc hUo
  obtain ⟨num₂, hn₂⟩ := numerator_basicOpen_step (A.s * G.numerator) x
  have hcn₂ : G.eval wC (algebraMap R₀ G.ring num₂) ≠ 0 := by
    have hmem : PrimeSpectrum.comap (G.eval wC).toRingHom default ∈
        PrimeSpectrum.basicOpen (algebraMap R₀ G.ring num₂) := hn₂.symm ▸ hxc
    have hnot := (PrimeSpectrum.mem_basicOpen _ _).mp hmem
    rwa [comap_field_ideal_step, RingHom.mem_ker] at hnot
  have hnum' : q₀ w₀ (G.numerator * num₂) ≠ 0 := by
    have hcen := G.centre_mem
    rw [← SetLike.mem_coe, G.U_eq] at hcen
    change q₀ w₀ (A.s * G.numerator) ≠ 0 at hcen
    rw [map_mul] at hcen ⊢
    exact mul_ne_zero (right_ne_zero_of_mul hcen) ((hev wC num₂) ▸ hcn₂)
  -- the unit section on A's family and the second restriction
  let S₀ := Localization.Away A.s
  let f₀ := f₀(b, A)
  obtain ⟨j₀, hj₀, hproj₀, _⟩ := projective_embedding_step (N(b)) A.J.subschemeι
  have : IsClosedImmersion j₀ := hj₀
  have hp₀ : IsProper f₀ := by
    change IsProper (A.J.subschemeι ≫ p(b, S₀))
    rw [← hproj₀]
    infer_instance
  have : IsProper f₀ := hp₀
  have : Algebra.FiniteType ℂ S₀ := Algebra.FiniteType.trans (S := R₀) inferInstance inferInstance
  have : IsNoetherianRing S₀ := Algebra.FiniteType.isNoetherianRing ℂ S₀
  have : LocallyOfFinitePresentation f₀ := finitePresentation_of_proper_step (S := S₀) f₀ hp₀
  have : IsProper (X(b)).hom := inferInstanceAs (IsProper (ProjSpace.π ℂ (N(b))))
  have : IsSeparated (p(b, S₀)) := inferInstance
  have : IsClosedImmersion (A.η 0 ≫ p(b, S₀)) := by rw [A.η_section]; infer_instance
  have : IsClosedImmersion (A.η 0) := IsClosedImmersion.of_comp (A.η 0) (p(b, S₀))
  obtain ⟨z, ⟨hz, hzη, _⟩, _⟩ := existsUnique_embeddedSection_of_detectingEvaluations
    A.J.subschemeι (p(b, S₀)) (A.η 0) (A.η_section 0) A.q' A.detects
    (fun w ↦ orderedMark (F w.val) 0 ≫ (e₀ w).hom ≫ pullback.fst f₀ (spec(A.q' w)))
    (fun w ↦ by simpa only [Category.assoc] using hmarks w 0)
  let zero₀ : SchemeHomOver (𝟙 _) f₀ := ⟨z, hz⟩
  obtain ⟨G', hnG', hQb', hz'⟩ :=
    retainedCubic_restrictPointedChart A F e₀ hhol he₀ hmarks (G.numerator * num₂) hnum' zero₀ hzη
  -- the restriction map from the first chart to the second
  have hunit : IsUnit (algebraMap R₀ G'.ring (A.s * G.numerator)) :=
    IsLocalization.Away.isUnit_of_dvd (S := G'.ring) (A.s * G'.numerator)
      (by rw [hnG', ← mul_assoc]; exact dvd_mul_right _ _)
  let ψ : G.ring →+* G'.ring := IsLocalization.Away.lift (A.s * G.numerator) hunit
  have hψ (y : R₀) : ψ (algebraMap R₀ G.ring y) = algebraMap R₀ G'.ring y :=
    IsLocalization.Away.lift_eq (A.s * G.numerator) hunit y
  have hloc : ψ.comp G.localize.toRingHom = G'.localize.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers A.s)
    ext y
    change ψ (G.localize (loc(R₀, A.s) y)) = G'.localize (loc(R₀, A.s) y)
    have h1 : G.localize (loc(R₀, A.s) y) = algebraMap R₀ G.ring y := DFunLike.congr_fun G.localize_comp y
    have h2 : G'.localize (loc(R₀, A.s) y) = algebraMap R₀ G'.ring y :=
      DFunLike.congr_fun G'.localize_comp y
    rw [h1, h2]
    exact hψ y
  have hspec : Spec.map (CommRingCat.ofHom ψ) ≫ spec(G.localize) = spec(G'.localize) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hloc]
  let gA : G'.J.subscheme ⟶ G.J.subscheme :=
    G.familyPullback.lift G'.toRaw (G'.f ≫ Spec.map (CommRingCat.ofHom ψ)) (by
      rw [Category.assoc, hspec]
      exact G'.familyPullback.w)
  have hgA : gA ≫ G.toRaw = G'.toRaw := G.familyPullback.lift_fst _ _ _
  have hgA' : gA ≫ G.f = G'.f ≫ Spec.map (CommRingCat.ofHom ψ) := G.familyPullback.lift_snd _ _ _
  have hs : IsPullback (gA ≫ G.toRaw) G'.f f₀ (Spec.map (CommRingCat.ofHom ψ) ≫ spec(G.localize)) := by
    rw [hgA, hspec]
    exact G'.familyPullback
  have hpb : IsPullback gA G'.f G.f (Spec.map (CommRingCat.ofHom ψ)) :=
    IsPullback.of_right hs hgA' G.familyPullback
  -- the second chart keeps B1's conclusions
  have hbun' : AbelianSchemePropertyBundle G'.ring G'.f := hbun.of_isPullback hpb
  have : IsProper G'.f := hbun'.proper
  have : Flat G'.f := G'.flat
  have : LocallyOfFinitePresentation G'.f := G'.finitePresentation
  have hL := AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    G.f ⟨N(b), G.embedding, G.embedding_closed, G.embedding_over⟩ 8 G.zero
  have hpre := hL.2 G'.ring ψ G'.J.subscheme G'.f gA hpb
  have hgeo' (K : Type) [Field K] [IsAlgClosed K] (y : G'.ring →+* K) : PointedGeometricFibre G'.f y :=
    (Set.ext_iff.mp hpre (PrimeSpectrum.comap y default)).mpr
      (by intro K' _ _ y' _; exact hgeo K' y') K y (comap_field_ideal_step y default).symm
  have hQ' : EvaluationsOver G'.localize (fun w ↦ A.q' (G'.forget w)) G'.eval := by
    intro w
    apply IsLocalization.algHom_ext (Submonoid.powers A.s)
    apply AlgHom.ext
    intro y
    change G'.eval w (G'.localize (loc(R₀, A.s) y)) = A.q' (G'.forget w) (loc(R₀, A.s) y)
    calc
      _ = G'.eval w (algebraMap R₀ G'.ring y) :=
        congrArg (G'.eval w) (DFunLike.congr_fun G'.localize_comp y)
      _ = q₀ w.val y := hQb' w y
      _ = q₀ (G'.forget w).val y := congrArg (fun u ↦ q₀ u y) (G'.forget_val w).symm
      _ = _ := (DFunLike.congr_fun (A.overLocalization (G'.forget w)) y).symm
  have hdet' := detects_localization_step q₀ (A.s * G'.numerator) A₃.detects G'.U G'.U_eq G'.eval hQb'
  have hzero'' : ∀ w, orderedMark (F (G'.forget w).val) 0 ≫ G'.j w = G'.t w ≫ G'.zero.1 := by
    intro w
    apply (cancel_mono G'.ι).mp
    simpa only [PointedGoodChart.j, Category.assoc, hz'] using G'.e_marks w 0
  -- the line on the second chart and its section basis, pulled back from the first chart
  obtain ⟨M', 𝔓', h𝔓', hM'⟩ := presentation_over_step G'.embedding G'.f G'.embedding_over
  have hrange : Set.range (PrimeSpectrum.comap ψ) ⊆ U := by
    rintro _ ⟨p, rfl⟩
    refine hxU ?_
    rw [← hn₂]
    refine (PrimeSpectrum.mem_basicOpen _ _).mpr ?_
    change ψ (algebraMap R₀ G.ring num₂) ∉ p.asIdeal
    rw [hψ]
    have : p.asIdeal.IsPrime := p.isPrime
    exact p.asIdeal.notMem_of_isUnit (IsLocalization.Away.isUnit_of_dvd (S := G'.ring)
      (A.s * G'.numerator) (by rw [hnG']; exact dvd_mul_of_dvd_right (dvd_mul_left num₂ G.numerator) A.s))
  have hbas0 := (hU G'.ring ψ G'.J.subscheme G'.f gA hpb).mpr hrange
  let _ : Algebra G.ring G'.ring := ψ.toAlgebra
  have hsc : algebraMap ℂ G'.ring = (algebraMap G.ring G'.ring).comp (algebraMap ℂ G.ring) := by
    ext c
    change algebraMap ℂ G'.ring c = ψ (algebraMap ℂ G.ring c)
    rw [IsScalarTower.algebraMap_apply ℂ R₀ G.ring, hψ, ← IsScalarTower.algebraMap_apply]
  have hmc := HodgeLean.Foundations.Library.Families.projSpace_map_comp ℂ G.ring G'.ring hsc (N(b))
  have heι' : gA ≫ 𝔓.toProj = 𝔓'.toProj ≫ ProjSpace.map G.ring G'.ring (N(b)) := by
    rw [h𝔓, h𝔓']
    apply (ProjSpace.coefficientExtension_isPullback ℂ G.ring (N(b))).hom_ext
    · have e1 := productMap_fst_step (X(b)) (coefficientSpecMap G.localize)
      have e2 := productMap_fst_step (X(b)) (coefficientSpecMap G'.localize)
      have t1 := G.toRaw_embedded
      have t2 := G'.toRaw_embedded
      calc
        _ = gA ≫ G.ι ≫ pullback.fst (X(b)).hom (coefficientSpec G.ring).hom := by
          rw [Category.assoc, G.embedding_toAmbient]
        _ = gA ≫ (G.ι ≫ productMap (X(b)) (coefficientSpecMap G.localize)) ≫
              pullback.fst (X(b)).hom (coefficientSpec S₀).hom := by
          rw [Category.assoc, e1]
        _ = (gA ≫ G.toRaw) ≫ A.J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec S₀).hom := by
          rw [← t1]
          simp only [Category.assoc]
        _ = (G'.ι ≫ productMap (X(b)) (coefficientSpecMap G'.localize)) ≫
              pullback.fst (X(b)).hom (coefficientSpec S₀).hom := by
          rw [hgA, ← Category.assoc, t2]
        _ = G'.ι ≫ pullback.fst (X(b)).hom (coefficientSpec G'.ring).hom := by
          rw [Category.assoc, e2]
        _ = _ := by
          rw [Category.assoc, hmc, G'.embedding_toAmbient]
    · have hw := (ProjSpace.coefficientExtension_isPullback G.ring G'.ring (N(b))).w
      calc
        _ = gA ≫ G.f := by rw [Category.assoc, G.embedding_over]
        _ = G'.f ≫ Spec.map (CommRingCat.ofHom ψ) := hgA'
        _ = _ := ((congrArg (· ≫ Spec.map (CommRingCat.ofHom ψ)) G'.embedding_over.symm).trans
            (Category.assoc _ _ _)).trans ((congrArg (G'.embedding ≫ ·) hw.symm).trans
              (Category.assoc _ _ _).symm)
  have hiff := Scheme.Modules.isSectionBasisOn_pullback_comp_iff_of_toProj_comp_eq 𝔓 𝔓' gA heι'
    G'.f (𝟙 _)
  have h2 := hiff.mp (by rw [Category.id_comp]; exact hbas0)
  exact ⟨_, G', hQ', hdet', hbun', fun p ↦ (isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre
      G'.f 8 (fun p K _ _ y _ ↦ let h := hgeo' K y; ⟨h.1, h.2.1, h.2.2.1⟩) p).2, hz', hzero'', M', 𝔓', h𝔓', hM',
    Scheme.Modules.isSectionBasis_of_isSectionBasisOn_pullback_id G'.f M' 𝔓'.σ h2⟩

theorem retainedCubic_directB_aux
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (hn : 3 ≤ n)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hlabel : ∀ w j, orderedMark (F w) j ≫ (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j)
    (hp : ∀ w j, A₃.p w j = retainedCubicMarkImage (b := b) n w.val j)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x)) :
    ∃ (s : R₀) (q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ)
      (F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s))
      (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val)),
      (∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j) ∧
      ∀ w, FramedBaseChangeAlong (q_s w).toRingHom F_S (F w.val)
        ((C.e w).hom ≫ pullback.fst F_S.f (spec(q_s w))) := by
  obtain ⟨e₀, he₀, hEmb, hMark⟩ := retainedCubic_exists_markedEmbeddedFibres A F δ hlabel hp
  have hEmb' : ∀ w : Tests(q₀, A.s), (e₀ w).hom ≫ pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫
      A.J.subschemeι ≫ pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom =
        (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val := hEmb
  obtain ⟨r, G, hQ, hdetect, hbundle, hdim, hzero, hzero', M, 𝔓, h𝔓, hM, hbasis⟩ :=
    directB_sectionBasisChart A F δ hframe e₀ hhol he₀ hMark hEmb'
  exact directB_of_sectionBasisChart A hn F δ hframe hEmb' G hQ hdetect hbundle hdim hzero hzero'
    M 𝔓 h𝔓 hM hbasis

end G34RetainedCubicDirectBProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
