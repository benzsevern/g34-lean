module

public import HodgeLean.Foundations.Program.G34Native.SupplierRetainedOrbitCycleComparisonDefs

import HodgeLean.Foundations.Program.SchoenTransferJ12SumReflection
import HodgeLean.Foundations.Program.SchoenCycleFiniteQuotientDescent
import HodgeLean.Foundations.Program.SchoenCycleRetainedAction
import HodgeLean.Foundations.Program.SchoenTransferQuotientLinear
import HodgeLean.Foundations.CyclicAction
import HodgeLean.Foundations.Program.SchoenTransferBaseChangeRange
import HodgeLean.Foundations.Program.SchoenTransferCyclotomicEigenGenerator
import HodgeLean.Foundations.Program.SchoenTransferEigenspaceRange
import HodgeLean.Foundations.Program.SchoenTransferComplexTensorAction
import HodgeLean.Foundations.Program.SchoenTransferTensorEigenImage
import HodgeLean.Foundations.Program.SchoenTransferComplexAlternation
import HodgeLean.Foundations.Program.SchoenTransferCoordinateExpansion
import HodgeLean.Foundations.Program.SchoenTransferSumComplexCup
import HodgeLean.Foundations.Program.SchoenTransferAlternatingCoordinates
import HodgeLean.Foundations.Program.SchoenTransferAlternatingCupInjection
import HodgeLean.Foundations.Program.SchoenTransferLinear
import HodgeLean.Foundations.Program.SchoenTransferE1PrimitiveComponents
import HodgeLean.Foundations.Program.SchoenTransferE1
import HodgeLean.Foundations.Program.SchoenTransferFiniteBaseChange
import HodgeLean.Foundations.Program.SchoenTransferSubmoduleBaseChange
import HodgeLean.Foundations.Program.SchoenTransferEqualCoordinateOperators
import HodgeLean.Foundations.Program.SchoenTransferPolynomialIntertwining
import HodgeLean.Foundations.Program.SchoenTransferExteriorImages
import HodgeLean.Foundations.Program.SchoenTransferImageScaling
import HodgeLean.Foundations.Program.SchoenTransferTensorPrimitiveDecomposition
import HodgeLean.Foundations.Program.SchoenTransferTupleEigenAction

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace
open scoped BigOperators CategoryTheory.MonObj DirectSum TensorProduct
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations

namespace HodgeLean.Foundations.Program.SupplierDeterminant

attribute [local instance] SupplierCyclicChartTower.integralY SupplierCyclicChartTower.smoothY
  SupplierCyclicChartTower.projectiveY SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW

/-- The retained deck tuples compose by the semidirect product law. -/
private theorem retained_coordinate_laws {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    supplierChart_s2_action S Y a e h 0 1 = 𝟙 (g3_power Y h) ∧
    ∀ (v w : Fin h → ZMod S.m) (σ τ : Equiv.Perm (Fin h)),
      supplierChart_s2_action S Y a e h v σ ≫ supplierChart_s2_action S Y a e h w τ =
        supplierChart_s2_action S Y a e h (fun i => w i + v (τ.symm i)) (τ * σ) := by
  have hc (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
      supplierChart_s2_action S Y a e h v σ ≫ g3_proj Y h i =
        g3_proj Y h (σ.symm i) ≫ a (e.symm (.ofAdd (v i))) := s2_check_lift_proj _ _ _
  constructor
  · apply s2e_power_hom_ext h
    intro i
    rw [hc]
    simp only [Pi.zero_apply, ofAdd_zero, map_one, ha1,
      Category.comp_id, Category.id_comp]
    rfl
  · intro v w σ τ
    apply s2e_power_hom_ext h
    intro i
    rw [Category.assoc, hc, ← Category.assoc, hc, Category.assoc, hc]
    rw [ofAdd_add, map_mul, hamul]
    rfl

/-- Realize each retained element by the specified scheme automorphism.
Source: Schoen (1988), section 1, printed pp. 5–6. -/
private def retained_action {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m)) (h : ℕ)
    (g : s2e_Retained S.m h) : g3_power Y h ⟶ g3_power Y h :=
  supplierChart_s2_action S Y a e h g.vector g.perm

/-- The realization has the action order used by rational quotient comparison.
Source: Schoen (1988), section 1, printed pp. 5–6. -/
private theorem retained_action_laws {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    retained_action S Y a e h 1 = 𝟙 _ ∧
    ∀ u v, retained_action S Y a e h (u * v) =
      retained_action S Y a e h v ≫ retained_action S Y a e h u := by
  obtain ⟨h1, hmul⟩ := retained_coordinate_laws S Y a e ha1 hamul h
  exact ⟨h1, fun u v => (hmul v.vector u.vector v.perm u.perm).symm⟩

set_option maxRecDepth 2000 in
/-- The quotient pullback identifies rational cohomology with the retained fixed subspace. -/
private theorem retained_quotient_range {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom]
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (q : g3_power Y h ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ q = q)
    (hquot : ∀ (Z : Over (Spec ↧ℂ)) (f : g3_power Y h ⟶ Z),
      (∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ f = f) →
      ∃! g : W ⟶ Z, q ≫ g = f) (n : ℕ) :
    Function.Injective (s4_quotientPullback q n) ∧
      LinearMap.range (s4_quotientPullback q n) =
        ⨅ v : {v : Fin h → ZMod S.m // ∑ i, v i = 0},
          ⨅ σ : Equiv.Perm (Fin h),
            LinearMap.ker (HodgeLean.Adapters.homPullback (supplierChart_s2_action S Y a e h v.val σ) n -
              LinearMap.id) := by
  classical
  let T := g3_power Y h
  let K := s2e_Retained S.m h
  let A := retained_action S Y a e h
  obtain ⟨h1, hm⟩ := retained_action_laws S Y a e ha1 hamul h
  have hi (g : K) : A g ≫ q = q := hqinv g.vector g.perm g.zero_sum
  have hQ (Z : Over (Spec ↧ℂ)) (f : T ⟶ Z)
      (hf : ∀ g : K, A g ≫ f = f) : ∃! g : W ⟶ Z, q ≫ g = f :=
    hquot Z f (fun v σ hv => hf ⟨v, hv, σ⟩)
  have hinj : Function.Injective (s4_singularPullback q n) :=
    s2e_chain_finite_quotient_pullback_injective_aux T W K A h1 hm q hqsurj hi hQ n
  have hdesc (b : Cohomology ℚ (TopCat.of (ComplexPoint T)) n)
      (hb : ∀ g : K, s4_singularPullback (A g) n b = b) :
      ∃ c, s4_singularPullback q n c = b :=
    s2e_finite_quotient_invariant_descent T W K A h1 hm q hqsurj hi hQ n b hb
  letI : ∀ U : Opens (ComplexPoint T), ParacompactSpace U :=
    fun U => openParacompactSpace T U
  have hc := spec_singularToFieldCohomology_bijective ℚ T n
  have hquotinj : Function.Injective (s4_quotientPullback q n) :=
    hc.1.comp hinj
  have hn (g : T ⟶ T) (b : Cohomology ℚ (TopCat.of (ComplexPoint T)) n) :
      homPullback g n (singularToFieldCohomology ℚ T n b) =
      singularToFieldCohomology ℚ T n (s4_singularPullback g n b) := by
    have H := LinearMap.congr_fun
      (s4_quotientPullback_naturality (𝟙 T) g g (by simp) n) b
    change homPullback g n (singularToFieldCohomology ℚ T n
      (s4_singularPullback (𝟙 T) n b)) = singularToFieldCohomology ℚ T n
        (s4_singularPullback (𝟙 T) n (s4_singularPullback g n b)) at H
    simpa only [s4_singularPullback_id, LinearMap.id_apply] using H
  refine ⟨hquotinj, ?_⟩
  ext z
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩ v σ
    exact s4_quotientPullback_fixed q _ (hqinv _ _ v.property) n c
  · intro hz
    obtain ⟨b, rfl⟩ := hc.2 z
    obtain ⟨c, hc'⟩ := hdesc b (fun g => hc.1 (by
      rw [← hn]
      exact hz ⟨g.vector, g.zero_sum⟩ g.perm))
    exact ⟨c, congrArg (singularToFieldCohomology ℚ T n) hc'⟩

set_option maxRecDepth 2000 in
/-- Descending the fixed subspace and intertwining the two residual deck maps gives
the primitive quotient image in rational cohomology. -/
private theorem retained_quotient_primitive_image
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (d : ℕ)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom] :
    let e := QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
    let deck := supplierChart_s2_action S R.Y R.a e (h + 1)
      (supplierChart_s2_delta S (h + 1) (by omega) 1) 1
    (LinearMap.ker (Polynomial.aeval (s4_singularPullback R.d₀.hom d)
      (Polynomial.cyclotomic S.m ℚ))).map (s4_quotientPullback R.q₀ d) =
      LinearMap.ker (Polynomial.aeval (homPullback deck d) (Polynomial.cyclotomic S.m ℚ)) ⊓
        ⨅ v : {v : Fin (h + 1) → ZMod S.m // ∑ i, v i = 0},
          ⨅ σ : Equiv.Perm (Fin (h + 1)),
            LinearMap.ker (homPullback (supplierChart_s2_action S R.Y R.a e
              (h + 1) v.val σ) d - LinearMap.id) := by
  letI := R.finiteQ
  dsimp only
  let e := QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  let deck := supplierChart_s2_action S R.Y R.a e (h + 1)
    (supplierChart_s2_delta S (h + 1) (by omega) 1) 1
  let p := Polynomial.cyclotomic S.m ℚ
  obtain ⟨hinj, hrange⟩ := retained_quotient_range S R.Y R.a e R.a_one R.a_mul
    (h + 1) R.W₀ R.q₀ R.q_surjective R.q_invariant R.q_universal d
  apply le_antisymm
  · intro z hz
    refine ⟨s4_quotientPullback_polynomial_kernel R.q₀ deck R.d₀.hom R.generator.symm d p hz, ?_⟩
    rw [← hrange]
    obtain ⟨x, _, rfl⟩ := hz
    exact LinearMap.mem_range_self _ x
  · intro z hz
    have hzr : z ∈ LinearMap.range (s4_quotientPullback R.q₀ d) := hrange.symm ▸ hz.2
    obtain ⟨x, rfl⟩ := hzr
    refine Submodule.mem_map.mpr ⟨x, LinearMap.mem_ker.mpr ?_, rfl⟩
    apply hinj
    have hintertwine := g32y_aeval_intertwine (s4_quotientPullback R.q₀ d)
      (s4_singularPullback R.d₀.hom d) (homPullback deck d)
      (s4_quotientPullback_naturality R.q₀ deck R.d₀.hom R.generator.symm d).symm p
    have hzero : Polynomial.aeval (homPullback deck d) p (s4_quotientPullback R.q₀ d x) = 0 :=
      hz.1
    simpa only [LinearMap.comp_apply, hzero, map_zero] using LinearMap.congr_fun hintertwine x

/-- A character average fixes the corresponding eigenspace in the finite-index convention. -/
private theorem retained_character_average_fixes {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : ζ ≠ 0)
    (v : V) (hv : T v = ζ • v) :
    (m : ℂ)⁻¹ • (∑ j : Fin m, (ζ⁻¹ ^ j.val) • (T ^ j.val) v) = v := by
  have hp (j : ℕ) : (T ^ j) v = ζ ^ j • v := by
    induction j with
    | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul, pow_succ']
  have hc (j : Fin m) : ζ⁻¹ ^ j.val • (T ^ j.val) v = v := by
    rw [hp, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hζ), one_smul]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- Nonvanishing inside the complexified image detects a rational class in the source. -/
private theorem retained_projector_rational_witness
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (P : Submodule ℚ V) (f : V →ₗ[ℚ] W) (T : Module.End ℂ (ℂ ⊗[ℚ] W))
    (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : ζ ≠ 0)
    (v : ℂ ⊗[ℚ] W) (hv : v ∈ (P.map f).baseChange ℂ) (hne : v ≠ 0)
    (heigen : T v = ζ • v) :
    ∃ x ∈ P, (m : ℂ)⁻¹ • (∑ j : Fin m, (ζ⁻¹ ^ j.val) •
      (T ^ j.val) ((1 : ℂ) ⊗ₜ[ℚ] f x)) ≠ 0 := by
  classical
  let E : Module.End ℂ (ℂ ⊗[ℚ] W) :=
    (m : ℂ)⁻¹ • ∑ j : Fin m, (ζ⁻¹ ^ j.val) • (T ^ j.val)
  have hE (z : ℂ ⊗[ℚ] W) :
      E z = (m : ℂ)⁻¹ • (∑ j : Fin m, (ζ⁻¹ ^ j.val) • (T ^ j.val) z) := by
    simp only [E, LinearMap.smul_apply, LinearMap.sum_apply]
  by_contra! h
  have hkill : (P.map f).baseChange ℂ ≤ LinearMap.ker E := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((hE _).trans (h x hx))
  have hfixed : E v = v :=
    (hE v).trans (retained_character_average_fixes T m hm ζ hζ v heigen)
  exact hne (hfixed.symm.trans (LinearMap.mem_ker.mp (hkill hv)))

set_option maxRecDepth 2000 in
/-- The forward residual generator acts by the inverse of the supplied scalar. -/
private theorem retained_forward_scalar
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A)
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v)) :
    ∀ v, homPullback (R.a ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
        (Multiplicative.ofAdd 1))) 1 (homPullback f 1 v) =
      homPullback f 1 (cyc_scalar coords
        (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m))⁻¹ v) := by
  let ζ := IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)
  let δ := (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm (Multiplicative.ofAdd 1)
  let D := homPullback (R.a δ) 1
  let B := homPullback (R.a δ⁻¹) 1
  let T := cyc_scalar coords ζ
  let Ti := cyc_scalar coords ζ⁻¹
  obtain ⟨u, hu⟩ := S.surjective (Multiplicative.ofAdd 1)
  let e := QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  have huq : QuotientGroup.mk u = δ := by
    apply e.injective
    change S.χ u = e (e.symm (Multiplicative.ofAdd 1))
    exact hu.trans (e.apply_symm_apply _).symm
  have hfu : supplier_fieldValue S u = ζ := by
    simp only [supplier_fieldValue, hu, toAdd_ofAdd,
      ZMod.val_one'' (n := S.m) (by have := S.three_le; omega), pow_one]
    rfl
  have hDB : D.comp B = LinearMap.id := by
    dsimp only [D, B]
    rw [← spec_homPullback_comp, ← R.a_mul, inv_mul_cancel, R.a_one, spec_homPullback_id]
  have hTi : T.comp Ti = LinearMap.id := by
    change cyc_rep coords ζ * cyc_rep coords ζ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ ((IsCyclotomicExtension.zeta_spec S.m ℚ
      (cyc_Field S.m)).ne_zero (by have := S.three_le; omega)), map_one]
  intro v
  have hs := hscalar u (Ti v)
  rw [huq, hfu] at hs
  have ht := congrArg D hs
  change D (B (homPullback f 1 (Ti v))) = D (homPullback f 1 (T (Ti v))) at ht
  rw [← LinearMap.comp_apply D B, hDB, LinearMap.id_apply,
    ← LinearMap.comp_apply T Ti, hTi, LinearMap.id_apply] at ht
  exact ht.symm

set_option maxRecDepth 2000 in
/-- Pullback identifies the cyclotomic scalar eigenspace with the forward generator eigenspace. -/
private theorem retained_forward_eigenspace
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v)) :
    ∀ t : cyc_Field S.m →ₐ[ℚ] ℂ,
      (cyc_eigenspace coords t).map ((homPullback f 1).baseChange ℂ) =
        Module.End.eigenspace
          ((homPullback (R.a ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
            (.ofAdd 1))) 1).baseChange ℂ)
          (t ((IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m))⁻¹)) := by
  intro t
  let ζ := IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)
  let F := (homPullback f 1).baseChange ℂ
  let B := (homPullback (R.a ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
    (.ofAdd 1))) 1).baseChange ℂ
  let T := (cyc_scalar coords ζ⁻¹).baseChange ℂ
  let Q := (Polynomial.cyclotomic S.m ℚ).map (algebraMap ℚ ℂ)
  have hζ : IsPrimitiveRoot ζ⁻¹ S.m := (IsCyclotomicExtension.zeta_spec S.m ℚ (cyc_Field S.m)).inv
  have hF : Function.Injective F := Module.Flat.lTensor_preserves_injective_linearMap _ hf
  have hr : LinearMap.range F = LinearMap.ker (Polynomial.aeval B Q) := by
    dsimp only [F, B, Q]
    rw [s4_baseChange_range, himage, ← ker_baseChange, baseChange_aeval]
  have hFA : ∀ x, B (F x) = F (T x) := by
    have hh : homPullback (R.a ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
        (.ofAdd 1))) 1 ∘ₗ homPullback f 1 =
        homPullback f 1 ∘ₗ cyc_scalar coords ζ⁻¹ :=
      LinearMap.ext (retained_forward_scalar R k A coords f hscalar)
    have hb := congrArg (LinearMap.baseChange ℂ) hh
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hb
    exact LinearMap.congr_fun hb
  have hroot : Q.IsRoot (t ζ⁻¹) := by
    dsimp only [Q]
    rw [Polynomial.map_cyclotomic]
    exact Polynomial.isRoot_cyclotomic_iff.mpr (hζ.map_of_injective t.injective)
  rw [s4_cyclotomic_eigenspace_primitive_generator coords t ζ⁻¹ hζ]
  exact s4_eigenspace_map_of_polynomial_range F T B Q hF hFA hr (t ζ⁻¹) hroot

/-- A single actual deck generator is the corresponding complex tensor coordinate operator.
Source: Schoen (1988), Lemma 1.2, pp. 5–6; the actual projection squares. -/
private theorem retained_tensor_coordinate_action
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (h : ℕ)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] (i : Fin h) :
    (homPullback (supplierChart_s2_action S Y a e h (Pi.single i 1) 1) h).baseChange ℂ ∘ₗ s4_complexOneCup Y h =
      s4_complexOneCup Y h ∘ₗ
        s4_tensorCoordinate ((homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ) i := by
  classical
  let b (j : Fin h) := a (e.symm (.ofAdd ((Pi.single i (1 : ZMod S.m) : Fin h → ZMod S.m) j)))
  have hu (j : Fin h) :
      supplierChart_s2_action S Y a e h (Pi.single i 1) 1 ≫ g3_proj Y h j = g3_proj Y h j ≫ b j :=
    s2_check_lift_proj _ _ j
  rw [s4_complexOneCup_coordinate_action Y h _ b hu]
  congr 1
  unfold s4_tensorCoordinate
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [b, Pi.single_eq_same, Function.update_self]
  · simp only [b, Pi.single_eq_of_ne hj, ofAdd_zero, map_one, ha1,
      spec_homPullback_id, LinearMap.baseChange_id, Function.update_of_ne hj]


/-- An alternating wedge of vectors in one eigenspace has that eigenvalue on each slot. -/
private theorem retained_alternating_eigen
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (h : ℕ)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom]
    (r : ℂ) (i : Fin h) :
    let D := (homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ
    let W := Module.End.eigenspace D r
    ∀ w : ⋀[ℂ]^h ↥W,
      let x := s4_e2_alternatingCup Y h (exteriorPower.map h W.subtype w)
      (homPullback (supplierChart_s2_action S Y a e h (Pi.single i 1) 1) h).baseChange ℂ x =
        r • x := by
  dsimp only
  intro w
  let D := (homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ
  let W := Module.End.eigenspace D r
  let v := exteriorPower.map h W.subtype w
  let y := exteriorPower.toTensorPower ℂ (ℂ ⊗[ℚ] HQ Y 1) h v
  let x := s4_e2_alternatingCup Y h v
  let B := (homPullback (supplierChart_s2_action S Y a e h (Pi.single i 1) 1) h).baseChange ℂ
  change B x = r • x
  have hy : y ∈ LinearMap.range (PiTensorProduct.map (fun _ : Fin h => W.subtype)) :=
    ⟨exteriorPower.toTensorPower ℂ W h w,
      LinearMap.congr_fun (s4_tensorAlternation_map h W.subtype) w⟩
  have heigen : s4_tensorCoordinate D i y = r • y := s4_tensor_eigen_image h D r hy i
  have hrepr : x = (Nat.factorial h : ℂ)⁻¹ • s4_complexOneCup Y h y :=
    LinearMap.congr_fun (s4_alternatingCup_eq_complex_tensor Y h) v
  have hcoord : B (s4_complexOneCup Y h y) = s4_complexOneCup Y h (s4_tensorCoordinate D i y) :=
    LinearMap.congr_fun (retained_tensor_coordinate_action S Y a e ha1 h i) y
  rw [hrepr, map_smul, hcoord, heigen, map_smul, smul_comm]

set_option maxRecDepth 2000 in
/-- Repeated coordinates give zero for an eigenspace whose character square is nontrivial. -/
private theorem retained_signed_cup_expansion
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (δ : Y ⟶ Y) [IsIso δ]
    (r : ℂ) (hr : r * r ≠ 1) (d : ℕ)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom]
    (v : Fin d → Module.End.eigenspace ((homPullback δ 1).baseChange ℂ) r) :
    (cupProductOf (g3_power Y d)).cupMultiC d
      (fun i => ∑ j, (homPullback (g3_proj Y d j) 1).baseChange ℂ (v i)) =
      ∑ σ : Equiv.Perm (Fin d), σ.sign • (cupProductOf (g3_power Y d)).cupMultiC d
        (fun i => (homPullback (g3_proj Y d i) 1).baseChange ℂ (v (σ i))) := by
  letI := (finbetti_finiteBetti (g3_power Y d)).finite 1
  have hexpand : (cupProductOf (g3_power Y d)).cupMultiC d
      (fun i => ∑ j, (homPullback (g3_proj Y d j) 1).baseChange ℂ (v i)) =
      ∑ σ : Equiv.Perm (Fin d), (cupProductOf (g3_power Y d)).cupMultiC d
        (fun i => (homPullback (g3_proj Y d (σ i)) 1).baseChange ℂ (v i)) := by
    apply multilinear_coordinate_expansion
    intro b hb
    obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hb
    apply s4_cupMultiC_zero_of_pair _ d _ i j hij
    rw [← heq, ← s4_complex_pullback_cup (g3_proj Y d (b i)) rfl]
    rw [s4_curve_equal_character_cup_zero Y hdim δ r hr
      (Module.End.mem_eigenspace_iff.mp (v i).property)
      (Module.End.mem_eigenspace_iff.mp (v j).property), map_zero]
  rw [hexpand]
  apply Fintype.sum_bijective (fun σ : Equiv.Perm (Fin d) => σ⁻¹)
    (inv_involutive.bijective) _ _
  intro σ
  have hp := s4_complex_cup_permutation (g3_power Y d) d
    (fun i => (homPullback (g3_proj Y d i) 1).baseChange ℂ (v (σ⁻¹ i))) σ
  have hi : (fun i => (homPullback (g3_proj Y d i) 1).baseChange ℂ (v (σ⁻¹ i))) ∘ σ =
      (fun i => (homPullback (g3_proj Y d (σ i)) 1).baseChange ℂ (v i)) := by
    funext i
    dsimp only [Function.comp_apply]
    rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
  rw [hi] at hp
  simpa only [Equiv.Perm.sign_inv] using hp

set_option maxRecDepth 2000 in
/-- On a transported determinant line the sum pullback is the factorial-scaled alternating cup. -/
private theorem retained_sum_wedge_formula
    (A Y : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (f : Y ⟶ A) (δ : Y ⟶ Y) [IsIso δ]
    (r : ℂ) (hr : r * r ≠ 1) (d : ℕ)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom]
    (U : Submodule ℂ (ℂ ⊗[ℚ] HQ A 1))
    (hU : U.map ((homPullback f 1).baseChange ℂ) ≤
      Module.End.eigenspace ((homPullback δ 1).baseChange ℂ) r) :
    letI := (torusCohomology_cupProductOf A).finite
    ∀ x ∈ LinearMap.range (exteriorPower.map d U.subtype),
      ((homPullback (s4_sum f d) d).baseChange ℂ ∘ₗ
        ((cupProductOf A).cupWedgeMap d).baseChange ℂ ∘ₗ
        (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ A 1) d).symm.toLinearMap) x =
        (Nat.factorial d : ℂ) • s4_e2_alternatingCup Y d
          (exteriorPower.map d ((homPullback f 1).baseChange ℂ) x) := by
  letI := (torusCohomology_cupProductOf A).finite
  let F := (homPullback f 1).baseChange ℂ
  let E := exteriorPower.map d F
  let L := (homPullback (s4_sum f d) d).baseChange ℂ ∘ₗ
    ((cupProductOf A).cupWedgeMap d).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ A 1) d).symm.toLinearMap
  have hmaps : L ∘ₗ exteriorPower.map d U.subtype =
      ((Nat.factorial d : ℂ) • (s4_e2_alternatingCup Y d ∘ₗ E)) ∘ₗ
        exteriorPower.map d U.subtype := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    let w (i : Fin d) : Module.End.eigenspace ((homPullback δ 1).baseChange ℂ) r :=
      ⟨F (v i), hU ⟨v i, (v i).property, rfl⟩⟩
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, LinearMap.smul_apply]
    dsimp only [L, E]
    rw [s4_sum_complex_cup_generators, exteriorPower.map_apply_ιMulti, s4_alternatingCup_coordinates]
    exact retained_signed_cup_expansion Y hdim δ r hr d w
  rintro _ ⟨y, rfl⟩
  simpa only [L, E, F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] using
    LinearMap.congr_fun hmaps y

set_option maxRecDepth 2000 in
/-- Each forward eigenvalue has a nonzero vector in the complexified sum pullback. -/
private theorem retained_sum_eigen_witness
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (A Y : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (f : Y ⟶ A)
    (hf : Function.Injective (homPullback f 1))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (d k : ℕ) (hd : d = 2 * k)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (t : cyc_Field S.m →ₐ[ℚ] ℂ) (r : ℂ) (hr : IsPrimitiveRoot r S.m)
    (hU : (cyc_eigenspace coords t).map ((homPullback f 1).baseChange ℂ) =
      Module.End.eigenspace ((homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ) r)
    (i : Fin d) :
    ∃ v ∈ ((cyc_classSpace (cupProductOf A) coords).map
        (homPullback (s4_sum f d) (2 * k))).baseChange ℂ,
      v ≠ 0 ∧ (homPullback (supplierChart_s2_action S Y a e d (Pi.single i 1) 1)
        (2 * k)).baseChange ℂ v = r • v := by
  subst d
  letI := (torusCohomology_cupProductOf A).finite
  let δ := e.symm (.ofAdd 1)
  letI : IsIso (a δ) := by
    refine ⟨⟨a δ⁻¹, ?_, ?_⟩⟩
    · rw [← hamul, inv_mul_cancel, ha1]
    · rw [← hamul, mul_inv_cancel, ha1]
  let F := (homPullback f 1).baseChange ℂ
  let L := (homPullback (s4_sum f (2 * k)) (2 * k)).baseChange ℂ ∘ₗ
    ((cupProductOf A).cupWedgeMap (2 * k)).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ A 1) (2 * k)).symm.toLinearMap
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ ↥(cyc_line coords t) by rw [cyc_finrank_line]; exact Nat.zero_lt_one)
  have hx0 : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  let v := L x.val
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [cyc_classSpace, s4_determinant_transport_baseChange]
    exact Submodule.mem_iSup_of_mem t ⟨x.val, x.property, rfl⟩
  · have hv := retained_sum_wedge_formula A Y hdim f (a δ) r
      (primitive_character_square_ne_one hr S.three_le) (2 * k) (cyc_eigenspace coords t)
      hU.le x.val x.property
    change v = _ at hv
    rw [hv]
    apply smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    intro hz
    have hF : Function.Injective F :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hf
    apply hx0
    apply exteriorPower.map_injective_field hF
    rw [map_zero]
    apply s4_alternatingCup_injective Y hdim (2 * k)
    rw [map_zero]
    exact hz
  · obtain ⟨y, hy⟩ := x.property
    let U := cyc_eigenspace coords t
    let W := Module.End.eigenspace ((homPullback (a δ) 1).baseChange ℂ) r
    let F' : U →ₗ[ℂ] W := F.restrict (fun z hz => hU.le ⟨z, hz, rfl⟩)
    have hcomp : F ∘ₗ U.subtype = W.subtype ∘ₗ F' := rfl
    have hw : exteriorPower.map (2 * k) F x.val =
        exteriorPower.map (2 * k) W.subtype (exteriorPower.map (2 * k) F' y) := by
      rw [← hy, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomp,
        exteriorPower.map_comp, LinearMap.comp_apply]
    have hv := retained_sum_wedge_formula A Y hdim f (a δ) r
      (primitive_character_square_ne_one hr S.three_le) (2 * k) U hU.le x.val x.property
    change v = _ at hv
    rw [hv, hw, map_smul, retained_alternating_eigen S Y a e ha1 (2 * k) r i, smul_comm]

section RetainedPrimitive

variable {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (h : ℕ) (hh : 0 < h)

private def retained_primitive
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] (degree : ℕ := h) :
    Submodule ℚ (HQ (g3_power Y h) degree) :=
  LinearMap.ker (Polynomial.aeval
    (homPullback (supplierChart_s2_action S Y a e h (Pi.single (⟨0, hh⟩ : Fin h) 1) 1) degree)
    (Polynomial.cyclotomic S.m ℚ)) ⊓
      ⨅ v : {v : Fin h → ZMod S.m // ∑ i, v i = 0},
        ⨅ σ : Equiv.Perm (Fin h),
          LinearMap.ker (homPullback (supplierChart_s2_action S Y a e h v.val σ) degree -
            LinearMap.id)

end RetainedPrimitive

set_option maxRecDepth 4000 in
/-- An inverse Künneth component other than all degree one vanishes on the
supplied primitive invariant part.
Source: Schoen (1988), Lemma 1.1, p. 5; the sum-zero coordinate action. -/
private theorem retained_other_component_zero
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (h : ℕ) [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] (hh : 0 < h)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (hK : Function.Bijective (s4_e1_kunneth Y h h))
    (d : {d : Fin h → ℕ // ∑ i, d i = h}) (hd : d.val ≠ fun _ => 1)
    (x : HQ (g3_power Y h) h) (hx : x ∈ retained_primitive S Y a e h hh) :
    DirectSum.component ℚ _ _ d
      ((LinearEquiv.ofBijective (s4_e1_kunneth Y h h) hK).symm x) = 0 := by
  classical
  let E := LinearEquiv.ofBijective (s4_e1_kunneth Y h h) hK
  let p := (DirectSum.component ℚ _ (fun d : {d : Fin h → ℕ // ∑ i, d i = h} =>
    s4_e1_tensor Y h d.val) d).comp E.symm.toLinearMap
  let r : Fin h → ZMod S.m := Pi.single ⟨0, hh⟩ 1
  let b (v : Fin h → ZMod S.m) (i : Fin h) := a (e.symm (.ofAdd (v i)))
  let u (v : Fin h → ZMod S.m) := supplierChart_s2_action S Y a e h v 1
  have hu (v : Fin h → ZMod S.m) (i : Fin h) :
      u v ≫ g3_proj Y h i = g3_proj Y h i ≫ b v i :=
    s2_check_lift_proj _ _ i
  have hpull (v : Fin h → ZMod S.m) (y : HQ (g3_power Y h) h) :
      p (homPullback (u v) h y) = s4_e1_tensorPullback Y h d.val (b v) (p y) :=
    s4_e1_kunneth_inverse_component Y h (u v) (b v) (hu v) h hK d y
  have hfixed (v : Fin h → ZMod S.m) (hv : ∑ i, v i = 0) :
      homPullback (u v) h x = x := by
    have hi := (Submodule.mem_iInf _).mp hx.2 ⟨v, hv⟩
    have hk := (Submodule.mem_iInf _).mp hi (1 : Equiv.Perm (Fin h))
    change homPullback (u v) h x - x = 0 at hk
    exact sub_eq_zero.mp hk
  obtain ⟨j, hj⟩ := (s4_e1_multidegree_one_or_zero h d.val d.property).resolve_left hd
  let v : Fin h → ZMod S.m := r - Pi.single j 1
  have hv : ∑ i, v i = 0 := by
    simp only [v, r, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hbc : s4_e1_tensorPullback Y h d.val (b r) =
      s4_e1_tensorPullback Y h d.val (b v) := by
    apply s4_e1_tensorPullback_congr_active
    intro i hi
    have hij : i ≠ j := by
      intro he
      exact hi (he ▸ hj)
    have hvri : v i = r i := by simp only [v, Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]
    simp only [b, hvri]
  have hres : s4_e1_tensorPullback Y h d.val (b r) (p x) = p x := by
    rw [hbc, ← hpull, hfixed v hv]
  exact s4_e1_fixed_primitive_component_eq_zero p
    (homPullback (u r) h) (s4_e1_tensorPullback Y h d.val (b r))
    (hpull r) S.m S.three_le x hres hx.1

set_option maxRecDepth 4000 in
/-- Bijectivity of the specified Künneth map gives the actual all-degree-one
image for the supplied primitive invariant part.
Source: Schoen (1988), Lemma 1.1, p. 5, and Lemma 1.2, pp. 5–6. -/
private theorem retained_degree_one
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (h : ℕ) [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] (hh : 0 < h)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (hK : Function.Bijective (s4_e1_kunneth Y h h)) :
    retained_primitive S Y a e h hh ≤ LinearMap.range (s4_e1_oneCup Y h) := by
  classical
  intro x hx
  let I := {d : Fin h → ℕ // ∑ i, d i = h}
  let d0 : I := ⟨fun _ => 1, s4_e1_sum_one h⟩
  let E := LinearEquiv.ofBijective (s4_e1_kunneth Y h h) hK
  let z := E.symm x
  have hz : z = DirectSum.lof ℚ I _ d0 (DirectSum.component ℚ I _ d0 z) := by
    apply DirectSum.ext_component ℚ
    intro d
    by_cases hd : d = d0
    · subst d
      rw [DirectSum.component.lof_self]
    · have hdv : d.val ≠ fun _ => 1 := by
        intro he
        exact hd (Subtype.ext he)
      rw [retained_other_component_zero S Y h hh a e hK d hdv x hx,
        DirectSum.component.of, dif_neg (Ne.symm hd)]
  refine ⟨s4_e1_oneTensorEquiv Y h (DirectSum.component ℚ I _ d0 z), ?_⟩
  rw [s4_e1_oneCup_kunneth_factor]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  change s4_e1_kunneth Y h h
    (DirectSum.lof ℚ I _ d0 (DirectSum.component ℚ I _ d0 z)) = x
  rw [← hz]
  exact E.apply_symm_apply x


/-- The defining primitive and fixed equations characterize the scalar-extended invariant space.
Source: Schoen (1988), Lemmas 1.1–1.2, pp. 5–6; finite intersections under scalar extension. -/
private theorem retained_primitive_mem_complex
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (h : ℕ) (hh : 0 < h)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (z : ℂ ⊗[ℚ] HQ (g3_power Y h) h) :
    z ∈ (retained_primitive S Y a e h hh).baseChange ℂ ↔
      (Polynomial.aeval
        (homPullback (supplierChart_s2_action S Y a e h (Pi.single (⟨0, hh⟩ : Fin h) 1) 1) h)
        (Polynomial.cyclotomic S.m ℚ)).baseChange ℂ z = 0 ∧
      ∀ (v : Fin h → ZMod S.m), (∑ i, v i) = 0 →
        ∀ σ : Equiv.Perm (Fin h),
          (homPullback (supplierChart_s2_action S Y a e h v σ) h).baseChange ℂ z = z := by
  classical
  simp only [retained_primitive, HodgeLean.Foundations.baseChange_inf,
    s4_baseChange_iInf, ← ker_baseChange, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.baseChange_sub, LinearMap.baseChange_id,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall]

/-- Zero coordinate translations of the retained action are the specified permutations. -/
private theorem retained_zero_deck_permutation
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (h : ℕ) (σ : Equiv.Perm (Fin h)) :
    supplierChart_s2_action S Y a e h 0 σ = s2_permute Y h σ := by
  apply s2e_power_hom_ext h
  intro i
  rw [show supplierChart_s2_action S Y a e h 0 σ ≫ g3_proj Y h i =
    g3_proj Y h (σ.symm i) ≫ a (e.symm (.ofAdd 0)) from s2_check_lift_proj _ _ i]
  rw [ofAdd_zero, map_one, ha1, Category.comp_id]
  exact (s4_e1_power_lift_projection h (fun k => g3_proj Y h (σ.symm k)) i).symm

/-- Pullback of retained coordinate translations is a tuple-group representation. -/
private def retained_deck_representation
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] :
    Multiplicative (Fin h → ZMod S.m) →* Module.End ℚ (HQ (g3_power Y h) h) :=
  s4_e1_curvePullbackRepresentation (g3_power Y h)
    (fun v : Multiplicative (Fin h → ZMod S.m) => supplierChart_s2_action S Y a e h v.toAdd 1)
    (retained_coordinate_laws S Y a e ha1 hamul h).1
    (fun v w => by
      change supplierChart_s2_action S Y a e h (v * w).toAdd 1 =
        supplierChart_s2_action S Y a e h v.toAdd 1 ≫
          supplierChart_s2_action S Y a e h w.toAdd 1
      have hvw : (v * w).toAdd = fun i => w.toAdd i + v.toAdd i :=
        funext (fun i => add_comm (v.toAdd i) (w.toAdd i))
      rw [hvw]
      have H := (retained_coordinate_laws S Y a e ha1 hamul h).2 v.toAdd w.toAdd 1 1
      simpa only [one_mul, Equiv.Perm.one_symm, Equiv.Perm.one_apply] using H.symm) h


section RetainedComplexTensor

variable {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (h : ℕ) (hh : 0 < h)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)

set_option maxRecDepth 2500 in
include hdim in
/-- Every primitive invariant class has a preimage in the actual complex tensor carrier.
Source: Schoen (1988), Lemma 1.1, p. 5; scalar extension of the ordered Künneth map. -/
private theorem retained_complex_tensor_preimage
    {z : ℂ ⊗[ℚ] HQ (g3_power Y h) h}
    (hz : z ∈ (retained_primitive S Y a e h hh).baseChange ℂ) :
    ∃ y, s4_complexOneCup Y h y = z := by
  letI := (finbetti_finiteBetti Y).finite 1
  have hz' : z ∈ LinearMap.range ((s4_e1_oneCup Y h).baseChange ℂ) := by
    rw [s4_baseChange_range]
    exact s4_baseChange_le (L := ℂ) (retained_degree_one S Y h hh a e
      (s4_e1_power_kunneth Y hdim h h)) hz
  obtain ⟨w, hw⟩ := hz'
  refine ⟨s4_tensorBaseChangeEquiv (L := ℂ) (I := Fin h) (Module.finBasis ℚ (HQ Y 1)) w, ?_⟩
  exact (LinearMap.congr_fun (s4_complexOneCup_scalarExtension Y h
    (Module.finBasis ℚ (HQ Y 1))) w).trans hw

set_option maxRecDepth 2500 in
include hdim ha1 hamul in
/-- A primitive invariant tensor preimage has equal coordinate actions and the alternating law.
Source: Schoen (1988), Lemmas 1.1–1.2, pp. 5–6. -/
private theorem retained_complex_tensor_equations
    {y : ⨂[ℂ] i : Fin h, ℂ ⊗[ℚ] HQ Y 1}
    (hy : s4_complexOneCup Y h y ∈ (retained_primitive S Y a e h hh).baseChange ℂ) :
    (∀ i j : Fin h,
      s4_tensorCoordinate ((homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ) i y =
      s4_tensorCoordinate ((homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ) j y) ∧
    (∀ σ : Equiv.Perm (Fin h), s4_tensorPermutation h σ y = σ.sign • y) := by
  let ρ := (Module.End.baseChangeHom ℚ ℂ (HQ (g3_power Y h) h)).toMonoidHom.comp
    (retained_deck_representation S Y a e ha1 hamul h)
  have hfixed (v : Fin h → ZMod S.m) (hv : ∑ i, v i = 0) :
      ρ (.ofAdd v) (s4_complexOneCup Y h y) = s4_complexOneCup Y h y :=
    ((retained_primitive_mem_complex S Y h hh a e _).mp hy).2 v hv 1
  have hi := s4_complexOneCup_injective Y hdim h
  constructor
  · intro i j
    apply hi
    have he := s4_equal_coordinate_operators (1 : ZMod S.m) ρ
      (s4_complexOneCup Y h y) hfixed i j
    change (homPullback (supplierChart_s2_action S Y a e h (Pi.single i 1) 1) h).baseChange ℂ
      (s4_complexOneCup Y h y) =
      (homPullback (supplierChart_s2_action S Y a e h (Pi.single j 1) 1) h).baseChange ℂ
        (s4_complexOneCup Y h y) at he
    change ((homPullback (supplierChart_s2_action S Y a e h (Pi.single i 1) 1) h).baseChange ℂ ∘ₗ
      s4_complexOneCup Y h) y =
      ((homPullback (supplierChart_s2_action S Y a e h (Pi.single j 1) 1) h).baseChange ℂ ∘ₗ
        s4_complexOneCup Y h) y at he
    rw [retained_tensor_coordinate_action S Y a e ha1 h i,
      retained_tensor_coordinate_action S Y a e ha1 h j] at he
    exact he
  · intro σ
    apply hi
    have hp := ((retained_primitive_mem_complex S Y h hh a e _).mp hy).2 0
      (by simp only [Pi.zero_apply, Finset.sum_const_zero]) σ
    rw [retained_zero_deck_permutation S Y a e ha1 h σ] at hp
    have hc := LinearMap.congr_fun (s4_complexOneCup_permutation_action Y h σ) y
    simp only [LinearMap.comp_apply, s4_linearMap_unit_apply] at hc
    have hs := congrArg (fun w => σ.sign • w) (hc.symm.trans hp)
    simp only [smul_smul, Int.units_mul_self, one_smul] at hs
    simpa only [Units.smul_def, map_zsmul] using hs

set_option maxRecDepth 2500 in
include hdim ha1 in
/-- The residual polynomial equation transports to a coordinate of the complex tensor preimage.
Source: Schoen (1988), Lemma 1.1, p. 5; polynomial naturality. -/
private theorem retained_complex_tensor_polynomial
    {y : ⨂[ℂ] i : Fin h, ℂ ⊗[ℚ] HQ Y 1}
    (hy : s4_complexOneCup Y h y ∈ (retained_primitive S Y a e h hh).baseChange ℂ) :
    Polynomial.aeval
      (s4_tensorCoordinate ((homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ)
        (⟨0, hh⟩ : Fin h))
      ((Polynomial.cyclotomic S.m ℚ).map (algebraMap ℚ ℂ)) y = 0 := by
  have hi := s4_complexOneCup_injective Y hdim h
  have hp := ((retained_primitive_mem_complex S Y h hh a e _).mp hy).1
  rw [baseChange_aeval] at hp
  apply hi
  rw [map_zero, s4_polynomial_intertwines (s4_complexOneCup Y h) _
    ((homPullback (supplierChart_s2_action S Y a e h (Pi.single (⟨0, hh⟩ : Fin h) 1) 1) h).baseChange ℂ)
    (fun x => (LinearMap.congr_fun (retained_tensor_coordinate_action S Y a e ha1 h
      (⟨0, hh⟩ : Fin h)) x).symm)]
  exact hp

end RetainedComplexTensor

set_option maxRecDepth 2500 in
/-- The transported determinant line is the alternating image of its forward eigenspace. -/
private theorem retained_sum_line_image
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (A Y : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (f : Y ⟶ A)
    (δ : Y ⟶ Y) [IsIso δ] (d : ℕ)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin d → cyc_Field S.m))
    (t : cyc_Field S.m →ₐ[ℚ] ℂ) (r : ℂ) (hr : IsPrimitiveRoot r S.m)
    (hU : (cyc_eigenspace coords t).map ((homPullback f 1).baseChange ℂ) =
      Module.End.eigenspace ((homPullback δ 1).baseChange ℂ) r) :
    letI := (torusCohomology_cupProductOf A).finite
    (cyc_line coords t).map
      ((homPullback (s4_sum f d) d).baseChange ℂ ∘ₗ
        ((cupProductOf A).cupWedgeMap d).baseChange ℂ ∘ₗ
        (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ A 1) d).symm.toLinearMap) =
      (LinearMap.range (exteriorPower.map d
        (Module.End.eigenspace ((homPullback δ 1).baseChange ℂ) r).subtype)).map
        (s4_e2_alternatingCup Y d) := by
  letI := (torusCohomology_cupProductOf A).finite
  have htransport :
      (cyc_line coords t).map (exteriorPower.map d ((homPullback f 1).baseChange ℂ)) =
        LinearMap.range (exteriorPower.map d
          (Module.End.eigenspace ((homPullback δ 1).baseChange ℂ) r).subtype) := by
    rw [cyc_line, exterior_image_submodule, hU]
  rw [← htransport, ← Submodule.map_comp]
  apply submodule_image_of_scaled_agreement
    (c := (Nat.factorial d : ℂ))
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  · exact retained_sum_wedge_formula A Y hdim f δ r
      (primitive_character_square_ne_one hr S.three_le) d (cyc_eigenspace coords t) hU.le

set_option maxRecDepth 2500 in
/-- Every primitive invariant lies in the sum of the alternating images of the primitive roots. -/
private theorem retained_primitive_exhaustion
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (d : ℕ) (hd : 0 < d)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom] :
    let B := (homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ
    let Q := (Polynomial.cyclotomic S.m ℚ).map (algebraMap ℚ ℂ)
    (retained_primitive S Y a e d hd).baseChange ℂ ≤
      ⨆ r : {r : ℂ // Q.IsRoot r},
        (LinearMap.range (exteriorPower.map d (Module.End.eigenspace B r.val).subtype)).map
          (s4_e2_alternatingCup Y d) := by
  classical
  dsimp only
  letI := (finbetti_finiteBetti Y).finite 1
  letI := Fintype.ofFinite (rootsOfUnity S.m ℂ)
  let δ := e.symm (.ofAdd 1)
  let B := (homPullback (a δ) 1).baseChange ℂ
  let Q := (Polynomial.cyclotomic S.m ℚ).map (algebraMap ℚ ℂ)
  have hm : 0 < S.m := by have := S.three_le; omega
  have hcomp (u v : S.H ⧸ S.χ.ker) : a (u * v) = a u ≫ a v := by
    have huv : u * v = v * u := e.injective (by rw [map_mul, map_mul, mul_comm])
    exact (congrArg a huv).trans (hamul v u)
  have hpow : homPullback (a δ) 1 ^ S.m = 1 := by
    apply s4_e1_curvePullback_pow Y a ha1 hcomp 1 δ S.m
    have hp : Multiplicative.ofAdd (1 : ZMod S.m) ^ S.m = 1 := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, mul_one, ofAdd_zero]
    dsimp only [δ]
    rw [← map_pow, hp, map_one]
  let D := HodgeLean.Foundations.isInternal_eigenspace_baseChange _ hm hpow
  let b := D.collectedBasis (fun r : rootsOfUnity S.m ℂ =>
    Module.finBasis ℂ (Module.End.eigenspace B ((r : ℂˣ) : ℂ)))
  have hb (i) : B (b i) = ((i.1 : ℂˣ) : ℂ) • b i :=
    Module.End.mem_eigenspace_iff.mp (D.collectedBasis_mem _ i)
  intro z hz
  obtain ⟨y, rfl⟩ := retained_complex_tensor_preimage S Y hdim d hd a e hz
  have hy := retained_complex_tensor_equations S Y hdim d hd a e ha1 hamul hz
  have hp := retained_complex_tensor_polynomial S Y hdim d hd a e ha1 hz
  have hcore := s4_primitive_tensor_exhaustion b B (fun i => ((i.1 : ℂˣ) : ℂ)) hb
    d (⟨0, hd⟩ : Fin d) Q hp (fun i => hy.1 i ⟨0, hd⟩) hy.2
  have hle : (⨆ r : {r : ℂ // Q.IsRoot r}, LinearMap.range
      ((exteriorPower.toTensorPower ℂ (ℂ ⊗[ℚ] HQ Y 1) d).comp
        (exteriorPower.map d (Module.End.eigenspace B r.val).subtype))) ≤
      (⨆ r : {r : ℂ // Q.IsRoot r},
        (LinearMap.range (exteriorPower.map d (Module.End.eigenspace B r.val).subtype)).map
          (s4_e2_alternatingCup Y d)).comap (s4_complexOneCup Y d) := by
    apply iSup_le
    intro r
    rintro _ ⟨w, rfl⟩
    change s4_complexOneCup Y d
      (exteriorPower.toTensorPower ℂ (ℂ ⊗[ℚ] HQ Y 1) d
        (exteriorPower.map d (Module.End.eigenspace B r.val).subtype w)) ∈
        (⨆ r : {r : ℂ // Q.IsRoot r},
          (LinearMap.range (exteriorPower.map d (Module.End.eigenspace B r.val).subtype)).map
            (s4_e2_alternatingCup Y d))
    rw [← LinearMap.comp_apply, s4_complexOneCup_tensorAlternation, LinearMap.smul_apply]
    apply Submodule.smul_mem
    exact Submodule.mem_iSup_of_mem r ⟨_, ⟨w, rfl⟩, rfl⟩
  exact hle hcore

set_option maxRecDepth 2500 in
/-- The finite-quotient primitive condition matches the rational determinant pullback. -/
private theorem retained_fixed_image_comparison
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (A Y : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (f : Y ⟶ A)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (d k : ℕ) (hd : d = 2 * k) (hpos : 0 < d)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (hU : ∀ t : cyc_Field S.m →ₐ[ℚ] ℂ,
      (cyc_eigenspace coords t).map ((homPullback f 1).baseChange ℂ) =
        Module.End.eigenspace ((homPullback (a (e.symm (.ofAdd 1))) 1).baseChange ℂ)
          (t (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m))⁻¹)) :
    retained_primitive S Y a e d hpos (2 * k) =
      (cyc_classSpace (cupProductOf A) coords).map (homPullback (s4_sum f d) (2 * k)) := by
  subst d
  letI := (torusCohomology_cupProductOf A).finite
  let δ := e.symm (.ofAdd 1)
  letI : IsIso (a δ) := by
    refine ⟨⟨a δ⁻¹, ?_, ?_⟩⟩
    · rw [← hamul, inv_mul_cancel, ha1]
    · rw [← hamul, mul_inv_cancel, ha1]
  let B := (homPullback (a δ) 1).baseChange ℂ
  let ξ := IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)
  let Q := (Polynomial.cyclotomic S.m ℚ).map (algebraMap ℚ ℂ)
  let P := (retained_primitive S Y a e (2 * k) hpos).baseChange ℂ
  let L := (homPullback (s4_sum f (2 * k)) (2 * k)).baseChange ℂ ∘ₗ
    ((cupProductOf A).cupWedgeMap (2 * k)).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ A 1) (2 * k)).symm.toLinearMap
  let I (r : ℂ) := (LinearMap.range
      (exteriorPower.map (2 * k) (Module.End.eigenspace B r).subtype)).map
        (s4_e2_alternatingCup Y (2 * k))
  have hroot (t : cyc_Field S.m →ₐ[ℚ] ℂ) : IsPrimitiveRoot (t ξ⁻¹) S.m :=
    ((IsCyclotomicExtension.zeta_spec S.m ℚ (cyc_Field S.m)).inv).map_of_injective t.injective
  have hline (t : cyc_Field S.m →ₐ[ℚ] ℂ) : (cyc_line coords t).map L = I (t ξ⁻¹) :=
    retained_sum_line_image S A Y hdim f (a δ) (2 * k) coords t (t ξ⁻¹) (hroot t) (hU t)
  apply Submodule.baseChange_injective (A := ℂ)
  rw [cyc_classSpace, s4_determinant_transport_baseChange]
  change P = ⨆ t : cyc_Field S.m →ₐ[ℚ] ℂ, (cyc_line coords t).map L
  apply le_antisymm
  · refine (retained_primitive_exhaustion S Y hdim a e ha1 hamul (2 * k) hpos).trans ?_
    apply iSup_le
    intro r
    obtain ⟨t, ht⟩ := s4_embedding_of_cyclotomic_root S.m
      (by have := S.three_le; omega) r.val r.property
    change I r.val ≤ _
    rw [← show t ξ⁻¹ = r.val from ht, ← hline t]
    exact le_iSup (fun t : cyc_Field S.m →ₐ[ℚ] ℂ => (cyc_line coords t).map L) t
  · apply iSup_le
    intro t
    rw [hline t]
    rintro _ ⟨w, ⟨x, rfl⟩, rfl⟩
    let r := t ξ⁻¹
    let v := s4_e2_alternatingCup Y (2 * k)
      (exteriorPower.map (2 * k) (Module.End.eigenspace B r).subtype x)
    change v ∈ P
    have hdeck (i : Fin (2 * k)) :
        (homPullback (supplierChart_s2_action S Y a e (2 * k) (Pi.single i 1) 1)
          (2 * k)).baseChange ℂ v = r • v :=
      retained_alternating_eigen S Y a e ha1 (2 * k) r i x
    have hperm (σ : Equiv.Perm (Fin (2 * k))) :
        (homPullback (s2_permute Y (2 * k) σ) (2 * k)).baseChange ℂ v = v := by
      have hv : v ∈ (cyc_line coords t).map L := (hline t).symm ▸ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨y, _, hy⟩ := hv
      have hp : homPullback (s2_permute Y (2 * k) σ) (2 * k) ∘ₗ
          homPullback (s4_sum f (2 * k)) (2 * k) =
          homPullback (s4_sum f (2 * k)) (2 * k) :=
        LinearMap.ext (s4_sum_pullback_permute A Y f (2 * k) (2 * k) σ)
      have hb := congrArg (LinearMap.baseChange ℂ) hp
      rw [LinearMap.baseChange_comp] at hb
      rw [← hy]
      exact LinearMap.congr_fun hb _
    apply (retained_primitive_mem_complex S Y (2 * k) hpos a e v).mpr
    constructor
    · have hr : Q.IsRoot r := by
        dsimp only [Q]
        rw [Polynomial.map_cyclotomic]
        exact Polynomial.isRoot_cyclotomic_iff.mpr (hroot t)
      rw [baseChange_aeval, Module.End.aeval_apply_of_mem_apply_eq_smul (hdeck ⟨0, hpos⟩),
        hr, zero_smul]
    · intro w hw σ
      let ρ := (Module.End.baseChangeHom ℚ ℂ (HQ (g3_power Y (2 * k)) (2 * k))).toMonoidHom.comp
        (retained_deck_representation S Y a e ha1 hamul (2 * k))
      have hfixed := s4_sum_zero_tuple_eigen_fixed S.m ρ v r (hroot t).pow_eq_one hdeck w hw
      change (homPullback (supplierChart_s2_action S Y a e (2 * k) w 1)
        (2 * k)).baseChange ℂ v = v at hfixed
      have hsplit : supplierChart_s2_action S Y a e (2 * k) w σ =
          supplierChart_s2_action S Y a e (2 * k) 0 σ ≫
            supplierChart_s2_action S Y a e (2 * k) w 1 := by
        have H := (retained_coordinate_laws S Y a e ha1 hamul (2 * k)).2 0 w σ 1
        simpa only [Pi.zero_apply, add_zero, one_mul] using H.symm
      rw [hsplit, retained_zero_deck_permutation S Y a e ha1, spec_homPullback_comp,
        LinearMap.baseChange_comp, LinearMap.comp_apply, hfixed, hperm]

set_option maxRecDepth 2500 in
theorem supplier_retained_primitive_image_aux
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v)) :
    (LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ))).map
        (s4_quotientPullback R.q₀ (2 * k)) =
      (cyc_classSpace (cupProductOf A) coords).map
        (homPullback (s4_sum f (h + 1)) (2 * k)) := by
  rw [retained_quotient_primitive_image R (2 * k)]
  let e := QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  have hpos : 0 < h + 1 := Nat.zero_lt_succ h
  have hδ : supplierChart_s2_delta S (h + 1) hpos 1 =
      Pi.single (⟨0, hpos⟩ : Fin (h + 1)) 1 := by
    ext j
    simp only [supplierChart_s2_delta, Pi.single_apply]
  rw [hδ]
  exact retained_fixed_image_comparison S A R.Y R.dimY f R.a e R.a_one R.a_mul
    (h + 1) k hdegree hpos coords (retained_forward_eigenspace R k A coords f hf himage hscalar)

set_option maxRecDepth 2000 in
theorem supplier_retained_primitive_projection_exists_aux
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ S.m) :
    let deck := supplierChart_s2_action S R.Y R.a
      (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1)
      (supplierChart_s2_delta S (h + 1) (by omega) 1) 1
    let T := (homPullback deck (2 * k)).baseChange ℂ
    let project := fun v => (S.m : ℂ)⁻¹ •
      ∑ j : Fin S.m, (ζ⁻¹ ^ j.val) • (T ^ j.val) v
    ∃ x ∈ cyc_classSpace (cupProductOf A) coords,
      ∃ y ∈ LinearMap.ker
          (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
            (Polynomial.cyclotomic S.m ℚ)),
        project ((1 : ℂ) ⊗ₜ[ℚ] s4_quotientPullback R.q₀ (2 * k) y) =
          project ((1 : ℂ) ⊗ₜ[ℚ] homPullback (s4_sum f (h + 1)) (2 * k) x) ∧
        project ((1 : ℂ) ⊗ₜ[ℚ] s4_quotientPullback R.q₀ (2 * k) y) ≠ 0 := by
  dsimp only
  let e := QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  let i : Fin (h + 1) := ⟨0, by omega⟩
  have hδ : supplierChart_s2_delta S (h + 1) (by omega) 1 = Pi.single i 1 := by
    ext j
    simp only [supplierChart_s2_delta, Pi.single_apply, i]
  rw [hδ]
  have hm : 0 < S.m := by have := S.three_le; omega
  have hroot : ((Polynomial.cyclotomic S.m ℚ).map (algebraMap ℚ ℂ)).IsRoot ζ := by
    rw [Polynomial.map_cyclotomic]
    exact Polynomial.isRoot_cyclotomic_iff.mpr hζ
  obtain ⟨t, ht⟩ := s4_embedding_of_cyclotomic_root S.m hm ζ hroot
  have hU := retained_forward_eigenspace R k A coords f hf himage hscalar t
  rw [ht] at hU
  obtain ⟨v, hv, hvne, hveigen⟩ := retained_sum_eigen_witness S A R.Y R.dimY f hf
    R.a e R.a_one R.a_mul (h + 1) k hdegree coords t ζ hζ hU i
  obtain ⟨x, hx, hpx⟩ := retained_projector_rational_witness
    (cyc_classSpace (cupProductOf A) coords) (homPullback (s4_sum f (h + 1)) (2 * k))
    ((homPullback (supplierChart_s2_action S R.Y R.a e (h + 1) (Pi.single i 1) 1)
      (2 * k)).baseChange ℂ) S.m hm ζ (hζ.ne_zero hm.ne') v hv hvne hveigen
  have hximage : homPullback (s4_sum f (h + 1)) (2 * k) x ∈
      (cyc_classSpace (cupProductOf A) coords).map (homPullback (s4_sum f (h + 1)) (2 * k)) :=
    Submodule.mem_map_of_mem hx
  rw [← supplier_retained_primitive_image_aux R k hk hdegree A coords f hf himage hscalar] at hximage
  obtain ⟨y, hy, hyx⟩ := hximage
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · rw [hyx]
  · rw [hyx]
    exact hpx

private theorem retained_sum_reflects_cycles
    (A Y : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1)
    (f : Y ⟶ A) (hf : Function.Injective (homPullback f 1)) (k d : ℕ)
    (hdegree : d = 2 * k)
    [IsIntegral (g3_power Y d).left] [Smooth (g3_power Y d).hom]
    [IsProjective (g3_power Y d).hom]
    (x : HQ A (2 * k))
    (hx : homPullback (s4_sum f d) (2 * k) x ∈ cfd_cycleSpan (g3_power Y d) k) :
    x ∈ cfd_cycleSpan A k := by
  subst d
  exact s4_selected_sum_reflects_cycles A Y hdim f hf k x hx

theorem supplier_retained_primitive_algebraic_of_transfer_aux
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (htransfer :
      (LinearMap.ker
        (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
          (Polynomial.cyclotomic S.m ℚ))).map
          (s4_quotientPullback R.q₀ (2 * k)) ≤
        cfd_cycleSpan (g3_power R.Y (h + 1)) k) :
    cyc_Algebraic (cupProductOf A) coords := by
  intro x hx
  apply retained_sum_reflects_cycles A R.Y R.dimY f hf k (h + 1) hdegree x
  apply htransfer
  rw [supplier_retained_primitive_image_aux R k hk hdegree A coords f hf himage hscalar]
  exact Submodule.mem_map_of_mem hx

#print axioms retained_quotient_primitive_image
#print axioms retained_sum_reflects_cycles
#print axioms retained_projector_rational_witness
#print axioms retained_forward_eigenspace
#print axioms retained_alternating_eigen
#print axioms retained_sum_eigen_witness
#print axioms supplier_retained_primitive_image_aux
#print axioms supplier_retained_primitive_projection_exists_aux
#print axioms supplier_retained_primitive_algebraic_of_transfer_aux

end HodgeLean.Foundations.Program.SupplierDeterminant
