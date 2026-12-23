module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedGoodOpenDefs

import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedIncidence
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedRestriction
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (A3MarkedPivots orderedMark)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open scoped Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (N(b))
local notation "loc(" s ")" => IsScalarTower.toAlgHom ℂ _ (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "p(" b ", " S ")" => pullback.snd (Over.hom (X(b))) (Over.hom (coefficientSpec S))
local notation "f₀(" b ", " A ")" =>
  (Scheme.IdealSheafData.subschemeι (RetainedCubicFlatChart.J A) ≫
    p(b, Localization.Away (RetainedCubicFlatChart.s A)))
local notation "Tests(" q ", " s ")" => {w : _ // q w s ≠ 0}

namespace G34RetainedCubicPointedGoodOpenProofs

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projective_embedding {S : Type} [CommRing S] [Algebra ℂ S]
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

private theorem comap_field_ideal {R K : Type} [CommRing R] [Field K] (q : R →+* K)
    (p : PrimeSpectrum K) : (PrimeSpectrum.comap q p).asIdeal = RingHom.ker q := by
  have : p.asIdeal.IsPrime := p.isPrime
  change Ideal.comap q p.asIdeal = _
  rw [Ideal.eq_bot_of_prime p.asIdeal]
  rfl

private theorem finitePresentation_of_proper {S : Type} [CommRing S] [IsNoetherianRing S]
    {Y : Scheme} (f : Y ⟶ Spec ↧S) (hf : IsProper f) : LocallyOfFinitePresentation f :=
  (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f)).mpr hf.toLocallyOfFiniteType

private theorem numerator_basicOpen {R : Type} [CommRing R] (s : R)
    (r : Localization.Away s) :
    ∃ num : R, PrimeSpectrum.basicOpen (algebraMap R (Localization.Away s) num) =
      PrimeSpectrum.basicOpen r := by
  obtain ⟨m, num, hnum⟩ := IsLocalization.Away.surj s r
  refine ⟨num, ?_⟩
  rw [← hnum, PrimeSpectrum.basicOpen_mul]
  refine le_antisymm inf_le_left (le_inf le_rfl fun p _ ↦ ?_)
  exact p.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_pow_isUnit s m)

private theorem detects_localization {R W : Type} [CommRing R] [Algebra ℂ R]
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

theorem retainedCubic_pointedGoodOpen_aux
    {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (he₀ : ∀ w, (e₀ w).hom ≫ pullback.snd (f₀(b, A)) (spec(A.q' w)) = (F w.val).f)
    (hmarks : ∀ w j, orderedMark (F w.val) j ≫ (e₀ w).hom ≫
      pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫ A.J.subschemeι = spec(A.q' w) ≫ A.η j)
    [Algebra.FiniteType ℂ R₀] :
    ∃ (r : Localization.Away A.s) (_ : A.q' ⟨w₀, A.centre⟩ r ≠ 0)
      (G : PointedGoodChart A F e₀ r),
      EvaluationsOver G.localize (fun w ↦ A.q' (G.forget w)) G.eval ∧
      (∀ x, (∀ w, G.eval w x = 0) → x = 0) ∧
      Smooth G.f ∧ IsProper G.f ∧ AbelianSchemePropertyBundle G.ring G.f ∧
      (∀ s, topologicalKrullDim ↥(G.f.base ⁻¹' {s}) = 8) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (x : G.ring →+* K), PointedGeometricFibre G.f x) ∧
      (G.zero.1 ≫ G.ι = G.η 0) ∧
      ∀ w, orderedMark (F (G.forget w).val) 0 ≫ G.j w = G.t w ≫ G.zero.1 := by
  let S₀ := Localization.Away A.s
  let f₀ := f₀(b, A)
  let wC : Tests(q₀, A.s) := ⟨w₀, A.centre⟩
  let tC := spec(A.q' wC)
  obtain ⟨j₀, hj₀, hproj₀, _⟩ := projective_embedding (N(b)) A.J.subschemeι
  let : IsClosedImmersion j₀ := hj₀
  have hp₀ : IsProper f₀ := by change IsProper (A.J.subschemeι ≫ p(b, S₀)); rw [← hproj₀]; infer_instance
  let : IsProper f₀ := hp₀
  let : Flat f₀ := A.flat
  let : Algebra.FiniteType ℂ S₀ := Algebra.FiniteType.trans (S := R₀) inferInstance inferInstance
  let : IsNoetherianRing S₀ := Algebra.FiniteType.isNoetherianRing ℂ S₀
  let : LocallyOfFinitePresentation f₀ := finitePresentation_of_proper (S := S₀) f₀ hp₀
  let : IsProper (X(b)).hom := inferInstanceAs (IsProper (ProjSpace.π ℂ (N(b))))
  let : IsSeparated (p(b, S₀)) := inferInstance
  let : IsClosedImmersion (A.η 0 ≫ p(b, S₀)) := by rw [A.η_section]; infer_instance
  let : IsClosedImmersion (A.η 0) := IsClosedImmersion.of_comp (A.η 0) (p(b, S₀))
  obtain ⟨z, ⟨hz, hzη, _⟩, _⟩ := existsUnique_embeddedSection_of_detectingEvaluations
    A.J.subschemeι (p(b, S₀)) (A.η 0) (A.η_section 0) A.q' A.detects
    (fun w ↦ orderedMark (F w.val) 0 ≫ (e₀ w).hom ≫ pullback.fst f₀ (spec(A.q' w)))
    (fun w ↦ by simpa only [Category.assoc] using hmarks w 0)
  let zero₀ : SchemeHomOver (𝟙 _) f₀ := ⟨z, hz⟩
  let L := {p : Spec ↧S₀ | ∀ (K : Type) [Field K] [IsAlgClosed K] (x : S₀ →+* K),
    RingHom.ker x = p.asIdeal → PointedGeometricFibre f₀ x}
  have hL := AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    f₀ ⟨N(b), j₀, hj₀, hproj₀⟩ 8 zero₀
  have hCpb : IsPullback ((e₀ wC).hom ≫ pullback.fst f₀ tC) (F w₀).f f₀ tC :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he₀]⟩
      (e₀ wC) rfl (he₀ wC)
  have hC : tC.base default ∈ L := by
    have hpre : {p : Spec ↧ℂ | ∀ (K : Type) [Field K] [IsAlgClosed K] (x : ℂ →+* K),
        RingHom.ker x = p.asIdeal → PointedGeometricFibre (F w₀).f x} = tC.base ⁻¹' L :=
      hL.2 ℂ (A.q' wC).toRingHom _ _ _ hCpb
    apply (Set.ext_iff.mp hpre default).mp
    exact AbelianSchemePropertyBundle.smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
      (F w₀).L (F w₀).bundle 8 (F w₀).dim_fibre default
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hrC, hrL⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hC hL.1
  obtain ⟨num, hn⟩ := numerator_basicOpen A.s r
  have hUnitC : A.q' wC (loc(A.s) num) ≠ 0 := by
    have hmem : tC.base default ∈ PrimeSpectrum.basicOpen (loc(A.s) num) := hn.symm ▸ hrC
    have hnot := (PrimeSpectrum.mem_basicOpen (loc(A.s) num) (tC.base default)).mp hmem
    have hk : (tC.base default).asIdeal = RingHom.ker (A.q' wC).toRingHom := by
      change ((spec(A.q' wC)).base default).asIdeal = _
      rw [Spec.map_base]
      exact comap_field_ideal (A.q' wC).toRingHom _
    rwa [hk, RingHom.mem_ker] at hnot
  have hnum : q₀ w₀ num ≠ 0 := by
    rw [← DFunLike.congr_fun (A.overLocalization wC) num]
    exact hUnitC
  obtain ⟨G, hnG, hQbase, hzero⟩ :=
    retainedCubic_restrictPointedChart A F e₀ hhol he₀ hmarks num hnum zero₀ hzη
  have hdetect := detects_localization q₀ (A.s * G.numerator) A₃.detects G.U G.U_eq G.eval hQbase
  have hQ : EvaluationsOver G.localize (fun w ↦ A.q' (G.forget w)) G.eval := by
    intro w
    apply IsLocalization.algHom_ext (Submonoid.powers A.s)
    apply AlgHom.ext
    intro x
    change G.eval w (G.localize (loc(A.s) x)) = A.q' (G.forget w) (loc(A.s) x)
    calc
      _ = G.eval w (algebraMap R₀ G.ring x) :=
        congrArg (G.eval w) (DFunLike.congr_fun G.localize_comp x)
      _ = q₀ w.val x := hQbase w x
      _ = q₀ (G.forget w).val x := congrArg (fun v ↦ q₀ v x) (G.forget_val w).symm
      _ = _ := (DFunLike.congr_fun (A.overLocalization (G.forget w)) x).symm
  let : IsProper G.f := MorphismProperty.of_isPullback (P := @IsProper) G.familyPullback inferInstance
  let : Flat G.f := G.flat
  let : LocallyOfFinitePresentation G.f := G.finitePresentation
  have hG (p : Spec ↧G.ring) : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : G.ring →+* K),
      RingHom.ker x = p.asIdeal → PointedGeometricFibre G.f x := by
    have hpre : {p : Spec ↧G.ring | ∀ (K : Type) [Field K] [IsAlgClosed K] (x : G.ring →+* K),
        RingHom.ker x = p.asIdeal → PointedGeometricFibre G.f x} = (spec(G.localize)).base ⁻¹' L :=
      hL.2 G.ring G.localize.toRingHom G.J.subscheme G.f G.toRaw G.familyPullback
    apply (Set.ext_iff.mp hpre p).mpr
    apply hrL
    rw [← hn]
    change G.localize (loc(A.s) num) ∉ p.asIdeal
    have ha : G.localize (loc(A.s) num) = algebraMap R₀ G.ring num := DFunLike.congr_fun G.localize_comp num
    rw [ha, congrArg (algebraMap R₀ G.ring) hnG.symm]
    let : p.asIdeal.IsPrime := (show PrimeSpectrum G.ring from p).isPrime
    exact p.asIdeal.notMem_of_isUnit (IsLocalization.Away.isUnit_of_dvd (S := G.ring)
      (A.s * G.numerator) (dvd_mul_left G.numerator A.s))
  obtain ⟨hs, hc, _, _⟩ := smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre G.f 8 hG
  obtain ⟨law, _, _, _⟩ := exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
    G.f ⟨N(b), G.embedding, G.embedding_closed, G.embedding_over⟩ 8 G.zero hG
  refine ⟨loc(A.s) num, hUnitC, G, hQ, hdetect, hs, inferInstance, ⟨hs, inferInstance, hc, ⟨law⟩⟩,
    fun p ↦ (isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre G.f 8
      (fun p K _ _ x hx ↦ let h := hG p K x hx; ⟨h.1, h.2.1, h.2.2.1⟩) p).2,
    fun K _ _ x ↦ hG (PrimeSpectrum.comap x default) K x (comap_field_ideal x default).symm, hzero, ?_⟩
  intro w
  apply (cancel_mono G.ι).mp
  simpa only [PointedGoodChart.j, Category.assoc, hzero] using G.e_marks w 0

#print axioms retainedCubic_pointedGoodOpen_aux

end G34RetainedCubicPointedGoodOpenProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
