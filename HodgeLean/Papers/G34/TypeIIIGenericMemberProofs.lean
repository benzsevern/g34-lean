module

public import HodgeLean.Foundations.Program.G32Native.TypeIIIRealization
public import HodgeLean.Foundations.Program.G32Native.PELHodgeGroupContainment
import HodgeLean.Adapters.GagaWiring
import HodgeLean.Adapters.HodgeLieAlgebra
import HodgeLean.Blocks.HodgeStructure.ExteriorPower
import HodgeLean.Foundations.Abdulali.QuaternionCentralizerSimple
import HodgeLean.Foundations.HodgeGroupAlgebraicGkLie
import HodgeLean.Foundations.HodgeGroupTransport
import HodgeLean.Foundations.Library.Lie.ExponentialOrbitSpan
import HodgeLean.Foundations.Program.PeriodFibreMarkingProofs
import HodgeLean.Foundations.Program.G32Native.PELAnalyticFamilySelection
import HodgeLean.Foundations.Program.G32Native.PELGenericTangentBaseChange
import HodgeLean.Foundations.Program.G32Native.TypeIIIEndomorphisms
import HodgeLean.Foundations.Program.QuaternionicPEL.PELMarkedAction
import HodgeLean.Foundations.WeilPower
import Mathlib.Algebra.Algebra.Rat

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.GeneralTypeIII (markedAction markedAction_apply pelGenericGroup)

namespace HodgeLean.Papers.G34.TypeIIIGenericMemberProofs

open scoped BigOperators

private abbrev quaternionSpace (R : Type*) [CommRing R] :=
  Fin 3 → ℍ[R, -3, 0, -1]

private def quaternionCoefficients {R S : Type*} [CommRing R] [CommRing S]
    (f : R → S) (x : quaternionSpace R) : quaternionSpace S :=
  fun i => ⟨f (x i).re, f (x i).imI, f (x i).imJ, f (x i).imK⟩

private def quaternionCoordinates (R : Type*) [CommRing R] :
    quaternionSpace R ≃ₗ[R] (Fin 3 × Fin 4 → R) :=
  (LinearEquiv.piCongrRight fun _ : Fin 3 => QuaternionAlgebra.linearEquivTuple (-3 : R) 0 (-1)) ≪≫ₗ
    (LinearEquiv.curry R R (Fin 3) (Fin 4)).symm

private noncomputable def quaternionLatticeBasis :
    Module.Basis (Fin 3 × Fin 4) ℤ (quaternionSpace ℤ) :=
  Module.Basis.ofEquivFun (quaternionCoordinates ℤ)

private theorem quaternionLattice_rank : Module.finrank ℤ (quaternionSpace ℤ) = 12 := by
  rw [Module.finrank_eq_card_basis quaternionLatticeBasis]
  decide

private def quaternionJ {R : Type*} [CommRing R] : ℍ[R, -3, 0, -1] := ⟨0, 0, 1, 0⟩

private def quaternionPeriodOperator (R : Type*) [CommRing R] :
    Module.End R (quaternionSpace R) :=
  LinearMap.mulRight R fun _ => quaternionJ

private theorem quaternionPeriodOperator_apply {R : Type*} [CommRing R]
    (x : quaternionSpace R) (i : Fin 3) :
    quaternionPeriodOperator R x i = ⟨-(x i).imJ, -(x i).imK, (x i).re, (x i).imI⟩ := by
  change x i * quaternionJ = _
  ext <;> simp [quaternionJ]

private theorem quaternionCoefficients_periodOperator {R S : Type*} [CommRing R] [CommRing S]
    (f : R → S) (hf : ∀ a, f (-a) = -f a) (x : quaternionSpace R) :
    quaternionCoefficients f (quaternionPeriodOperator R x) =
      quaternionPeriodOperator S (quaternionCoefficients f x) := by
  funext i
  change (⟨f (quaternionPeriodOperator R x i).re, f (quaternionPeriodOperator R x i).imI,
    f (quaternionPeriodOperator R x i).imJ, f (quaternionPeriodOperator R x i).imK⟩ :
      ℍ[S, -3, 0, -1]) = _
  simp only [quaternionPeriodOperator_apply, quaternionCoefficients, hf]

private theorem quaternionPeriodOperator_sq (R : Type*) [CommRing R] :
    quaternionPeriodOperator R * quaternionPeriodOperator R = -1 := by
  have hj : (quaternionJ : ℍ[R, -3, 0, -1]) * quaternionJ = -1 := by
    ext <;> simp [quaternionJ]
  apply LinearMap.ext
  intro x
  funext i
  change (x i * quaternionJ) * quaternionJ = -(x i)
  rw [mul_assoc, hj, mul_neg_one]

/-- The trace form of the diagonal skew-hermitian pairing in Example 5.1.
Source: Abdulali, Internat. J. Math. 10 (1999), Example 5.1. -/
private noncomputable def quaternionTraceForm (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (quaternionSpace R) :=
  ∑ i : Fin 3,
    let re := (QuaternionAlgebra.reₗ (-3 : R) 0 (-1)).comp (LinearMap.proj i)
    let imI := (QuaternionAlgebra.imIₗ (-3 : R) 0 (-1)).comp (LinearMap.proj i)
    let imJ := (QuaternionAlgebra.imJₗ (-3 : R) 0 (-1)).comp (LinearMap.proj i)
    let imK := (QuaternionAlgebra.imKₗ (-3 : R) 0 (-1)).comp (LinearMap.proj i)
    let mul := LinearMap.mul R R
    (2 : R) • (LinearMap.BilinForm.comp mul re imJ - LinearMap.BilinForm.comp mul imJ re +
      (3 : R) • (LinearMap.BilinForm.comp mul imI imK - LinearMap.BilinForm.comp mul imK imI))

private theorem quaternionTraceForm_apply {R : Type*} [CommRing R]
    (x y : quaternionSpace R) :
    quaternionTraceForm R x y = ∑ i : Fin 3, 2 * ((x i).re * (y i).imJ -
      (x i).imJ * (y i).re + 3 * ((x i).imI * (y i).imK - (x i).imK * (y i).imI)) := by
  simp only [quaternionTraceForm, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.BilinForm.comp_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, QuaternionAlgebra.reₗ_apply,
    QuaternionAlgebra.imIₗ_apply, QuaternionAlgebra.imJₗ_apply, QuaternionAlgebra.imKₗ_apply,
    LinearMap.mul_apply', smul_eq_mul]

private theorem quaternionTraceForm_alt {R : Type*} [CommRing R] (x : quaternionSpace R) :
    quaternionTraceForm R x x = 0 := by
  rw [quaternionTraceForm_apply]
  apply Finset.sum_eq_zero
  intro i _
  ring

private theorem quaternionTraceForm_adjoint {R : Type*} [CommRing R]
    (q : ℍ[R, -3, 0, -1]) (x y : quaternionSpace R) :
    quaternionTraceForm R (fun i => q * x i) y =
      quaternionTraceForm R x (fun i => star q * y i) := by
  simp only [quaternionTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
  ring

private theorem quaternionPeriodOperator_preserves_form {R : Type*} [CommRing R]
    (x y : quaternionSpace R) :
    quaternionTraceForm R (quaternionPeriodOperator R x) (quaternionPeriodOperator R y) =
      quaternionTraceForm R x y := by
  simp only [quaternionTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  change 2 * ((x i * quaternionJ).re * (y i * quaternionJ).imJ -
      (x i * quaternionJ).imJ * (y i * quaternionJ).re +
      3 * ((x i * quaternionJ).imI * (y i * quaternionJ).imK -
        (x i * quaternionJ).imK * (y i * quaternionJ).imI)) = _
  simp only [quaternionJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

private theorem quaternionTraceForm_positive {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (x : quaternionSpace R) (hx : x ≠ 0) :
    0 < quaternionTraceForm R x (quaternionPeriodOperator R x) := by
  rw [quaternionTraceForm_apply]
  have hTerm (i : Fin 3) :
      2 * ((x i).re * (quaternionPeriodOperator R x i).imJ -
        (x i).imJ * (quaternionPeriodOperator R x i).re +
        3 * ((x i).imI * (quaternionPeriodOperator R x i).imK -
          (x i).imK * (quaternionPeriodOperator R x i).imI)) =
      2 * ((x i).re ^ 2 + (x i).imJ ^ 2 + 3 * ((x i).imI ^ 2 + (x i).imK ^ 2)) := by
    change 2 * ((x i).re * (x i * quaternionJ).imJ - (x i).imJ * (x i * quaternionJ).re +
      3 * ((x i).imI * (x i * quaternionJ).imK - (x i).imK * (x i * quaternionJ).imI)) = _
    simp only [quaternionJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  simp only [hTerm]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, ?_⟩
  by_contra! h
  have hzero (a : R) (ha : a ^ 2 ≤
      2 * ((x i).re ^ 2 + (x i).imJ ^ 2 + 3 * ((x i).imI ^ 2 + (x i).imK ^ 2))) :
      a = 0 := by
    by_contra ha0
    exact (not_lt_of_ge (ha.trans h)) (sq_pos_of_ne_zero ha0)
  apply hi
  apply QuaternionAlgebra.ext <;> apply hzero <;>
    nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).imJ,
      sq_nonneg (x i).imI, sq_nonneg (x i).imK]

private noncomputable def quaternionScalars (R : Type*) [CommRing R] :
    (R ⊗[ℤ] quaternionSpace ℤ) ≃ₗ[R] quaternionSpace R :=
  (quaternionCoordinates ℤ).baseChange ℤ R _ _ ≪≫ₗ
    TensorProduct.piScalarRight ℤ R R (Fin 3 × Fin 4) ≪≫ₗ (quaternionCoordinates R).symm

private theorem quaternionScalars_tmul {R : Type*} [CommRing R] (a : R) (x : quaternionSpace ℤ) :
    quaternionScalars R (a ⊗ₜ[ℤ] x) = quaternionCoefficients (· • a) x := by
  simp only [quaternionScalars, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  rfl

private theorem quaternionTraceForm_baseChange {R : Type*} [CommRing R]
    (x y : R ⊗[ℤ] quaternionSpace ℤ) :
    (quaternionTraceForm ℤ).baseChange R x y =
      quaternionTraceForm R (quaternionScalars R x) (quaternionScalars R y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [LinearMap.BilinForm.baseChange_tmul, quaternionScalars_tmul, quaternionCoefficients,
        quaternionTraceForm_apply, zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_add,
        Int.cast_sub, Int.cast_ofNat, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

private theorem quaternionScalars_conj (x : ℂ ⊗[ℤ] quaternionSpace ℤ) :
    quaternionScalars ℂ (b2_conj (quaternionSpace ℤ) x) =
      quaternionCoefficients (starRingEnd ℂ) (quaternionScalars ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [b2a_conj_tmul, quaternionScalars_tmul, quaternionScalars_tmul]
    funext i
    apply QuaternionAlgebra.ext <;> exact (map_zsmul (starRingEnd ℂ) _ _).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    funext i
    apply QuaternionAlgebra.ext <;> exact (map_add (starRingEnd ℂ) _ _).symm

private theorem quaternionTraceForm_conj_positive (x : quaternionSpace ℂ) (hx : x ≠ 0)
    (hEig : quaternionPeriodOperator ℂ x = (-Complex.I) • x) :
    0 < (Complex.I * quaternionTraceForm ℂ x
      (quaternionCoefficients (starRingEnd ℂ) x)).re := by
  have hParts : quaternionPeriodOperator ℝ (quaternionCoefficients Complex.re x) =
      quaternionCoefficients Complex.im x := by
    have h := congrArg (quaternionCoefficients Complex.re) hEig
    rw [quaternionCoefficients_periodOperator Complex.re Complex.neg_re] at h
    refine h.trans ?_
    funext i
    apply QuaternionAlgebra.ext <;> change (-Complex.I * _).re = _ <;>
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg, quaternionCoefficients]
  have hReal : quaternionCoefficients Complex.re x ≠ 0 := by
    intro hr
    have hi : quaternionCoefficients Complex.im x = 0 := by rw [← hParts, hr, map_zero]
    apply hx
    funext i
    apply QuaternionAlgebra.ext <;> apply Complex.ext <;>
      first
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).re) hr
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).imI) hr
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).imJ) hr
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).imK) hr
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).re) hi
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).imI) hi
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).imJ) hi
      | exact congrArg (fun z : quaternionSpace ℝ => (z i).imK) hi
  have h := quaternionTraceForm_positive _ hReal
  rw [hParts] at h
  have hValue :
      (Complex.I * quaternionTraceForm ℂ x (quaternionCoefficients (starRingEnd ℂ) x)).re =
      2 * quaternionTraceForm ℝ (quaternionCoefficients Complex.re x)
        (quaternionCoefficients Complex.im x) := by
    simp only [quaternionTraceForm_apply, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [quaternionCoefficients, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hValue]
  positivity

private noncomputable def quaternionTensorOperator : Module.End ℂ (ℂ ⊗[ℤ] quaternionSpace ℤ) :=
  (quaternionPeriodOperator ℤ).baseChange ℂ

private theorem quaternionScalars_periodOperator {R : Type*} [CommRing R]
    (x : R ⊗[ℤ] quaternionSpace ℤ) :
    quaternionScalars R ((quaternionPeriodOperator ℤ).baseChange R x) =
      quaternionPeriodOperator R (quaternionScalars R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, quaternionScalars_tmul, quaternionScalars_tmul]
    exact quaternionCoefficients_periodOperator (· • a) (fun _ => neg_smul _ _) x
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def quaternionPeriod : Submodule ℂ (ℂ ⊗[ℤ] quaternionSpace ℤ) :=
  Module.End.eigenspace quaternionTensorOperator (-Complex.I)

private theorem quaternionPeriod_weightOne : b2_IsWeightOne (quaternionSpace ℤ) quaternionPeriod := by
  have hConj (v : ℂ ⊗[ℤ] quaternionSpace ℤ) :
      quaternionTensorOperator (b2_conj (quaternionSpace ℤ) v) =
        b2_conj (quaternionSpace ℤ) (quaternionTensorOperator v) := by
    change b2_cplxMap (quaternionPeriodOperator ℤ).toAddMonoidHom
      (b2_conj (quaternionSpace ℤ) v) = _
    exact (b63g_conj_cplxMap (quaternionPeriodOperator ℤ).toAddMonoidHom v).symm
  have hC (v : ℂ ⊗[ℤ] quaternionSpace ℤ) (z : ℂ)
      (h : quaternionTensorOperator v = z • v) :
      quaternionTensorOperator (b2_conj (quaternionSpace ℤ) v) =
        (starRingEnd ℂ z) • b2_conj (quaternionSpace ℤ) v := by
    rw [hConj, h, b2a_conj_smul]
  have hOpp :
      b2_conjSubmodule (quaternionSpace ℤ) quaternionPeriod =
        Module.End.eigenspace quaternionTensorOperator Complex.I := by
    ext v
    rw [b2a_mem_conjSubmodule, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h := hC w (-Complex.I) (Module.End.mem_eigenspace_iff.mp hw)
      simpa only [map_neg, Complex.conj_I, neg_neg] using h
    · intro hv
      refine ⟨b2_conj (quaternionSpace ℤ) v, Module.End.mem_eigenspace_iff.mpr ?_,
        b2a_conj_conj v⟩
      simpa only [Complex.conj_I] using hC v Complex.I hv
  change IsCompl quaternionPeriod (b2_conjSubmodule (quaternionSpace ℤ) quaternionPeriod)
  rw [hOpp, quaternionPeriod]
  have hPair := HodgeLean.Foundations.WeilPower.isCompl_eigenspaces
    (J := quaternionTensorOperator) Complex.I_ne_zero (by
      intro v
      apply (quaternionScalars ℂ).injective
      change quaternionScalars ℂ
        ((quaternionPeriodOperator ℤ).baseChange ℂ ((quaternionPeriodOperator ℤ).baseChange ℂ v)) =
        quaternionScalars ℂ (Complex.I ^ 2 • v)
      rw [quaternionScalars_periodOperator, quaternionScalars_periodOperator,
        map_smul, pow_two, Complex.I_mul_I]
      simpa only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply, neg_one_smul]
        using DFunLike.congr_fun (quaternionPeriodOperator_sq ℂ) (quaternionScalars ℂ v))
  exact hPair.symm

private theorem quaternionPeriod_riemann :
    b2_IsRiemannForm (quaternionSpace ℤ) quaternionPeriod (quaternionTraceForm ℤ) where
  alt := quaternionTraceForm_alt
  isotropic x hx y hy := by
    have hEigen (v : ℂ ⊗[ℤ] quaternionSpace ℤ) (hv : v ∈ quaternionPeriod) :
        quaternionPeriodOperator ℂ (quaternionScalars ℂ v) =
          (-Complex.I) • quaternionScalars ℂ v := by
      rw [← quaternionScalars_periodOperator]
      change quaternionScalars ℂ (quaternionTensorOperator v) = _
      rw [Module.End.mem_eigenspace_iff.mp hv, map_smul]
    rw [quaternionTraceForm_baseChange]
    let form := quaternionTraceForm ℂ
    let u := quaternionScalars ℂ x
    let v := quaternionScalars ℂ y
    have h := quaternionPeriodOperator_preserves_form u v
    change form (quaternionPeriodOperator ℂ u) (quaternionPeriodOperator ℂ v) = form u v at h
    rw [hEigen x hx, hEigen y hy, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, ← mul_assoc, neg_mul_neg, Complex.I_mul_I,
      neg_one_mul] at h
    change form u v = 0
    linear_combination -h / 2
  positive x hx hn := by
    rw [quaternionTraceForm_baseChange, quaternionScalars_conj]
    apply quaternionTraceForm_conj_positive _
    · simpa only [map_zero] using (quaternionScalars ℂ).injective.ne hn
    · rw [← quaternionScalars_periodOperator]
      change quaternionScalars ℂ (quaternionTensorOperator x) = _
      rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]

private theorem markedFibre_of_period
    (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (hRank : Module.finrank ℤ L = 12)
    (F : Submodule ℂ (ℂ ⊗[ℤ] L)) (hF : b2_IsWeightOne L F)
    (Q : LinearMap.BilinForm ℤ L) (hQ : b2_IsRiemannForm L F Q) :
    let A := b5_model L F hF Q
    letI := b5_groupObj L F hF Q hQ
    letI : IsIntegral A.left := b5_integral L F hF Q hQ
    letI : Smooth A.hom := b5_smooth L F hF Q hQ
    letI : IsProjective A.hom := b5_projective L F hF Q hQ
    let pol := b63g_modelClass L F hF Q hQ
    ∃ (hpol : Symplectic.IsNondegenerate
        (polarizationVec (torusCohomology_cupProductOf A) pol))
      (e : ℚ ⊗[ℤ] L ≃ₗ[ℚ] HQ A 1),
      TopologicalSpace.dim A.left = 6 ∧
      PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
        (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol ∧
      (∀ x y, polarizationForm (torusCohomology_cupProductOf A) hpol (e x) (e y) =
        Q.baseChange ℚ x y) ∧
      (F.comap (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ L).toLinearMap).map
        (e.toLinearMap.baseChange ℂ) = cohomologyHodgePiece A 1 (1, 0) := by
  dsimp only
  let A := b5_model L F hF Q
  letI := b5_groupObj L F hF Q hQ
  letI : IsIntegral A.left := b5_integral L F hF Q hQ
  letI : Smooth A.hom := b5_smooth L F hF Q hQ
  letI : IsProjective A.hom := b5_projective L F hF Q hQ
  let carriedForm := b63g_modelForm L F hF Q hQ
  have hCarried := b63g_modelForm_riemann L F hF Q hQ
  have hDim : TopologicalSpace.dim A.left = 6 := by
    have h := b63g_model_finrank L F hF Q hQ
    change Module.finrank ℤ L = 2 * TopologicalSpace.dim A.left at h
    omega
  refine ⟨b2_abelian_nondegenerate A carriedForm hCarried,
    b64e_model_rational L F hF Q hQ, hDim,
    b63g4_abelian_positive A carriedForm hCarried, b64e_model_rational_form L F hF Q hQ, ?_⟩
  change (F.comap _).map (LinearEquiv.baseChange ℚ ℂ _ _
    (b64e_model_rational L F hF Q hQ)).toLinearMap = _
  rw [b64e_model_rational_extension]
  change (F.comap _).map ((b64d_model_homologyCohomology L F hF Q hQ).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ L).toLinearMap) = _
  rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ L).surjective]
  exact b64d_model_homologyCohomology_F L F hF Q hQ

private theorem algebraize_marked_quaternion_action (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (action : ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] (Module.End ℚ (HQ A 1))ᵐᵒᵖ)
    (hAction : ∀ d, (complexHolomorphicH1 A).map ((action d).unop.baseChange ℂ) ≤
      complexHolomorphicH1 A) :
    ∃ rho : ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] AbelianEnd0 A,
      (abelianEnd0Action A).comp rho = action := by
  let representation := abelianEnd0Action A
  have hRange : ∀ d, action d ∈ representation.range := by
    intro d
    obtain ⟨N, hN, f, hf⟩ :=
      gagaw_spec_exists_abelianEnd_of_hodge A (action d).unop (hAction d)
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    refine ⟨((N : ℚ)⁻¹) ⊗ₜ[ℤ] f, ?_⟩
    change abelianEnd0Action A _ = action d
    rw [spec_g4_abelianEnd0Action_tmul, hf, smul_smul, inv_mul_cancel₀ hNq,
      one_smul, MulOpposite.op_unop]
  let e := AlgEquiv.ofInjective representation (spec_g4_abelianEnd0Action_injective A)
  refine ⟨e.symm.toAlgHom.comp (action.codRestrict representation.range hRange), ?_⟩
  apply AlgHom.ext
  intro d
  exact congrArg Subtype.val (e.apply_symm_apply ⟨action d, hRange d⟩)

private noncomputable def quaternionLeftAction :
    ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] quaternionSpace ℤ) :=
  ((quaternionScalars ℚ).symm.conjAlgEquiv ℚ).toAlgHom.comp
    (Algebra.lsmul ℚ ℚ (quaternionSpace ℚ))

private theorem quaternionScalars_leftAction (d : ℍ[ℚ, -3, 0, -1])
    (x : ℚ ⊗[ℤ] quaternionSpace ℤ) :
    quaternionScalars ℚ (quaternionLeftAction d x) = fun i => d * quaternionScalars ℚ x i := by
  change quaternionScalars ℚ ((quaternionScalars ℚ).symm (d • quaternionScalars ℚ x)) = _
  exact (quaternionScalars ℚ).apply_symm_apply _

private noncomputable def quaternionLatticeAction :
    ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] (Module.End ℚ (ℚ ⊗[ℤ] quaternionSpace ℤ))ᵐᵒᵖ :=
  let involution : ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] ℍ[ℚ, -3, 0, -1]ᵐᵒᵖ :=
    { (starRingEquiv : ℍ[ℚ, -3, 0, -1] ≃+* ℍ[ℚ, -3, 0, -1]ᵐᵒᵖ).toRingHom with
      commutes' := fun r => congrArg MulOpposite.op (QuaternionAlgebra.star_coe r) }
  quaternionLeftAction.op.comp involution

private theorem quaternionLatticeAction_adjoint (d : ℍ[ℚ, -3, 0, -1])
    (x y : ℚ ⊗[ℤ] quaternionSpace ℤ) :
    (quaternionTraceForm ℤ).baseChange ℚ ((quaternionLatticeAction d).unop x) y =
      (quaternionTraceForm ℤ).baseChange ℚ x ((quaternionLatticeAction (star d)).unop y) := by
  rw [quaternionTraceForm_baseChange, quaternionTraceForm_baseChange]
  change quaternionTraceForm ℚ (quaternionScalars ℚ (quaternionLeftAction (star d) x))
    (quaternionScalars ℚ y) = quaternionTraceForm ℚ (quaternionScalars ℚ x)
      (quaternionScalars ℚ (quaternionLeftAction (star (star d)) y))
  rw [quaternionScalars_leftAction, quaternionScalars_leftAction]
  exact quaternionTraceForm_adjoint (star d) _ _

private noncomputable def quaternionRationalBasis :
    Module.Basis (Fin 12) ℚ (ℚ ⊗[ℤ] quaternionSpace ℤ) :=
  (Algebra.TensorProduct.basis ℚ quaternionLatticeBasis).reindex finProdFinEquiv

private theorem quaternionRationalRotation_commutes (d : ℍ[ℚ, -3, 0, -1]) :
    ((quaternionPeriodOperator ℤ).baseChange ℚ).comp (quaternionLatticeAction d).unop =
      (quaternionLatticeAction d).unop.comp ((quaternionPeriodOperator ℤ).baseChange ℚ) := by
  apply LinearMap.ext
  intro x
  apply (quaternionScalars ℚ).injective
  change quaternionScalars ℚ
    ((quaternionPeriodOperator ℤ).baseChange ℚ (quaternionLeftAction (star d) x)) =
    quaternionScalars ℚ (quaternionLeftAction (star d) ((quaternionPeriodOperator ℤ).baseChange ℚ x))
  rw [quaternionScalars_leftAction, quaternionScalars_periodOperator,
    quaternionScalars_periodOperator, quaternionScalars_leftAction]
  funext i
  exact mul_assoc _ _ _

private theorem quaternionRationalRotation_sq :
    ((quaternionPeriodOperator ℤ).baseChange ℚ) * ((quaternionPeriodOperator ℤ).baseChange ℚ) = -1 := by
  let extend := Module.End.baseChangeHom ℤ ℚ (quaternionSpace ℤ)
  change extend (quaternionPeriodOperator ℤ) * extend (quaternionPeriodOperator ℤ) = -1
  rw [← map_mul, quaternionPeriodOperator_sq, map_neg, map_one]

private theorem quaternionRationalRotation_ne_zero :
    (quaternionPeriodOperator ℤ).baseChange ℚ ≠ 0 := by
  intro h
  have hSq := quaternionRationalRotation_sq
  rw [h, zero_mul] at hSq
  have hVector := DFunLike.congr_fun hSq (quaternionRationalBasis 0)
  change 0 = -(quaternionRationalBasis 0) at hVector
  exact quaternionRationalBasis.ne_zero 0 (neg_eq_zero.mp hVector.symm)

private theorem quaternionRationalForm_nondegenerate :
    ((quaternionTraceForm ℤ).baseChange ℚ).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  by_contra hne
  have h := hx ((quaternionPeriodOperator ℤ).baseChange ℚ x)
  rw [quaternionTraceForm_baseChange, quaternionScalars_periodOperator] at h
  exact (quaternionTraceForm_positive (quaternionScalars ℚ x)
    (by simpa only [map_zero] using (quaternionScalars ℚ).injective.ne hne)).ne' h

private theorem quaternionRationalRotation_skew (x y : ℚ ⊗[ℤ] quaternionSpace ℤ) :
    (quaternionTraceForm ℤ).baseChange ℚ ((quaternionPeriodOperator ℤ).baseChange ℚ x) y +
      (quaternionTraceForm ℤ).baseChange ℚ x ((quaternionPeriodOperator ℤ).baseChange ℚ y) = 0 := by
  have hSq : quaternionPeriodOperator ℚ (quaternionPeriodOperator ℚ (quaternionScalars ℚ y)) =
      -quaternionScalars ℚ y := DFunLike.congr_fun (quaternionPeriodOperator_sq ℚ) _
  have h := quaternionPeriodOperator_preserves_form (quaternionScalars ℚ x)
    (quaternionPeriodOperator ℚ (quaternionScalars ℚ y))
  rw [hSq, map_neg] at h
  rw [quaternionTraceForm_baseChange, quaternionTraceForm_baseChange,
    quaternionScalars_periodOperator, quaternionScalars_periodOperator]
  rw [← h, add_neg_cancel]

private theorem quaternionPeriod_comap :
    quaternionPeriod.comap
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)).toLinearMap =
      Module.End.eigenspace (((quaternionPeriodOperator ℤ).baseChange ℚ).baseChange ℂ)
        (-Complex.I) := by
  let J := (quaternionPeriodOperator ℤ).baseChange ℚ
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  have hCancel (x : ℂ ⊗[ℚ] (ℚ ⊗[ℤ] quaternionSpace ℤ)) :
      c (J.baseChange ℂ x) = quaternionTensorOperator (c x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      rw [LinearMap.baseChange_tmul]
      exact b64b_cancel_action _ (quaternionPeriodOperator ℤ) a y
    | add x y hx hy => simp only [map_add, hx, hy]
  ext x
  change c x ∈ Module.End.eigenspace quaternionTensorOperator (-Complex.I) ↔ _
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, ← hCancel, ← map_smul,
    c.injective.eq_iff]

private theorem quaternionPeriod_stable (d : ℍ[ℚ, -3, 0, -1]) :
    let P := quaternionPeriod.comap
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)).toLinearMap
    P.map ((quaternionLatticeAction d).unop.baseChange ℂ) ≤ P := by
  let J := (quaternionPeriodOperator ℤ).baseChange ℚ
  let T := (quaternionLatticeAction d).unop
  have hComm : J.comp T = T.comp J := quaternionRationalRotation_commutes d
  change (quaternionPeriod.comap _).map (T.baseChange ℂ) ≤ _
  rw [quaternionPeriod_comap]
  rintro _ ⟨x, hx, rfl⟩
  have hJx := Module.End.mem_eigenspace_iff.mp
    (show x ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) from hx)
  rw [Module.End.mem_eigenspace_iff]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hComm,
    LinearMap.baseChange_comp, LinearMap.comp_apply, hJx, map_smul]

private theorem quaternionTraceForm_cancel (x y : ℂ ⊗[ℚ] (ℚ ⊗[ℤ] quaternionSpace ℤ)) :
    let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
    (quaternionTraceForm ℤ).baseChange ℂ (c x) (c y) =
      ((quaternionTraceForm ℤ).baseChange ℚ).baseChange ℂ x y := by
  dsimp only
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      rw [b64b_cancel_pairing, LinearMap.BilinForm.baseChange_tmul, Rat.smul_def, mul_comm]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

private theorem quaternionPeriod_transport
    (g : (ℂ ⊗[ℤ] quaternionSpace ℤ) ≃ₗ[ℂ] (ℂ ⊗[ℤ] quaternionSpace ℤ))
    (hConj : ∀ x, b2_conj (quaternionSpace ℤ) (g x) = g (b2_conj (quaternionSpace ℤ) x))
    (hForm : ∀ x y, (quaternionTraceForm ℤ).baseChange ℂ (g x) (g y) =
      (quaternionTraceForm ℤ).baseChange ℂ x y) :
    let F := quaternionPeriod.map g.toLinearMap
    b2_IsWeightOne (quaternionSpace ℤ) F ∧
      b2_IsRiemannForm (quaternionSpace ℤ) F (quaternionTraceForm ℤ) := by
  dsimp only
  refine ⟨?_, ⟨quaternionTraceForm_alt, ?_, ?_⟩⟩
  · have hMap : b2_conjSubmodule (quaternionSpace ℤ) (quaternionPeriod.map g.toLinearMap) =
        (b2_conjSubmodule (quaternionSpace ℤ) quaternionPeriod).map g.toLinearMap := by
      ext x
      rw [b2a_mem_conjSubmodule, Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
        exact ⟨_, b2a_mem_conjSubmodule.mpr ⟨y, hy, rfl⟩, (hConj y).symm.trans h⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := b2a_mem_conjSubmodule.mp hy
        exact ⟨g z, Submodule.mem_map.mpr ⟨z, hz, rfl⟩, hConj z⟩
    change IsCompl (quaternionPeriod.map g.toLinearMap) _
    rw [hMap]
    exact (Submodule.orderIsoMapComap g).isCompl_iff.mp quaternionPeriod_weightOne
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hForm x y).trans (quaternionPeriod_riemann.isotropic x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ hne
    change 0 < (Complex.I * (quaternionTraceForm ℤ).baseChange ℂ (g x)
      (b2_conj (quaternionSpace ℤ) (g x))).re
    rw [hConj, hForm]
    exact quaternionPeriod_riemann.positive x hx (by
      intro h
      apply hne
      change g x = 0
      rw [h, map_zero])

private theorem quaternionPeriod_pullback_transport
    (u : (ℂ ⊗[ℚ] (ℚ ⊗[ℤ] quaternionSpace ℤ)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] (ℚ ⊗[ℤ] quaternionSpace ℤ)))
    (d : ℍ[ℚ, -3, 0, -1])
    (hComm : ∀ x, (quaternionLatticeAction d).unop.baseChange ℂ (u x) =
      u ((quaternionLatticeAction d).unop.baseChange ℂ x)) :
    let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
    let g := c.symm.trans (u.trans c)
    let F := quaternionPeriod.map g.toLinearMap
    (F.comap c.toLinearMap).map ((quaternionLatticeAction d).unop.baseChange ℂ) ≤
      F.comap c.toLinearMap := by
  dsimp only
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  let g := c.symm.trans (u.trans c)
  let T := (quaternionLatticeAction d).unop.baseChange ℂ
  rintro _ ⟨x, hx, rfl⟩
  have hx' : c x ∈ quaternionPeriod.map g.toLinearMap := hx
  obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx'
  have hxu : u (c.symm y) = x := c.injective heq
  have hy' : c.symm y ∈ quaternionPeriod.comap c.toLinearMap := by
    change c (c.symm y) ∈ quaternionPeriod
    rwa [LinearEquiv.apply_symm_apply]
  have hTy : c (T (c.symm y)) ∈ quaternionPeriod :=
    quaternionPeriod_stable d (Submodule.mem_map.mpr ⟨c.symm y, hy', rfl⟩)
  change c (T x) ∈ quaternionPeriod.map g.toLinearMap
  refine Submodule.mem_map.mpr ⟨c (T (c.symm y)), hTy, ?_⟩
  change c (u (c.symm (c (T (c.symm y))))) = c (T x)
  rw [LinearEquiv.symm_apply_apply, ← hComm, hxu]

open HodgeLean.Foundations.Abdulali (skewCentralizerOfFamily mem_skewCentralizerOfFamily)
open HodgeLean.Foundations.Program.GeneralTypeIII (pelGenericGroup_tangent lie_pelGenericGroup)

private abbrev quaternionRationalSpace := ℚ ⊗[ℤ] quaternionSpace ℤ

private noncomputable def quaternionComplexBasis :
    Module.Basis (Fin 12) ℂ (ℂ ⊗[ℚ] quaternionRationalSpace) :=
  Algebra.TensorProduct.basis ℂ quaternionRationalBasis

private noncomputable def quaternionRationalForm : LinearMap.BilinForm ℚ quaternionRationalSpace :=
  (quaternionTraceForm ℤ).baseChange ℚ

private noncomputable def quaternionRationalOperators (i : Fin 4) :
    Module.End ℚ quaternionRationalSpace :=
  (quaternionLatticeAction (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)).unop

private noncomputable def quaternionFormMatrix : Matrix (Fin 12) (Fin 12) ℂ :=
  LinearMap.toMatrix₂ quaternionComplexBasis quaternionComplexBasis
    (quaternionRationalForm.baseChange ℂ)

private noncomputable def quaternionOperatorMatrix (d : ℍ[ℚ, -3, 0, -1]) :
    Matrix (Fin 12) (Fin 12) ℂ :=
  LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis
    ((quaternionLatticeAction d).unop.baseChange ℂ)

private abbrev quaternionDirection :=
  ↥(skewCentralizerOfFamily quaternionRationalForm quaternionRationalOperators)

private noncomputable def quaternionDirectionMatrix (X : quaternionDirection) :
    Matrix (Fin 12) (Fin 12) ℂ :=
  LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis ((X : Module.End ℚ _).baseChange ℂ)

private theorem quaternionDirection_tangent (X : quaternionDirection) :
    quaternionDirectionMatrix X ∈ g1_lieOfSet (pelGenericGroup quaternionFormMatrix
      (Set.range fun i : Fin 4 => quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i))) := by
  change quaternionDirectionMatrix X ∈ g1_lieOfSet (pelGenericGroup
    (LinearMap.toMatrix₂ quaternionComplexBasis quaternionComplexBasis (quaternionRationalForm.baseChange ℂ))
    (Set.range fun i => LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis
      ((quaternionRationalOperators i).baseChange ℂ)))
  unfold quaternionComplexBasis
  rw [pelGenericGroup_tangent quaternionRationalBasis quaternionRationalForm quaternionRationalOperators]
  let Y : Module.End ℂ (ℂ ⊗[ℚ] quaternionRationalSpace) := X.val.baseChange ℂ
  have hY : Y ∈ HodgeLean.Foundations.complexSpan
      (skewCentralizerOfFamily quaternionRationalForm quaternionRationalOperators) := by
    unfold HodgeLean.Foundations.complexSpan
    exact Submodule.subset_span (Set.mem_image_of_mem (fun Z : Module.End ℚ quaternionRationalSpace =>
      Z.baseChange ℂ) X.property)
  exact Submodule.mem_map.mpr ⟨Y, hY, rfl⟩

private noncomputable def quaternionExponential (X : quaternionDirection) (t : ℝ) :
    Matrix.GeneralLinearGroup (Fin 12) ℂ :=
  g2k_expGL (quaternionDirectionMatrix X) (t : ℂ)

private theorem quaternionExponential_real (X : quaternionDirection) (t : ℝ) :
    (quaternionExponential X t : Matrix (Fin 12) (Fin 12) ℂ).map (starRingEnd ℂ) =
      (quaternionExponential X t : Matrix (Fin 12) (Fin 12) ℂ) := by
  let A := (t : ℂ) • quaternionDirectionMatrix X
  have hA : A.map (starRingEnd ℂ) = A := by
    dsimp only [A, quaternionDirectionMatrix, quaternionComplexBasis]
    rw [LinearMap.toMatrix_baseChange]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      RingHom.map_rat_algebraMap]
  rw [quaternionExponential, g2k_coe_expGL]
  change (NormedSpace.exp A).conjTranspose.transpose = NormedSpace.exp A
  rw [← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]
  exact congrArg NormedSpace.exp hA

private noncomputable def quaternionWord (w : List (quaternionDirection × ℝ)) :
    Matrix.GeneralLinearGroup (Fin 12) ℂ :=
  HodgeLean.Foundations.Library.Lie.expWord quaternionDirectionMatrix w

private theorem quaternionWord_cons (X : quaternionDirection) (t : ℝ)
    (w : List (quaternionDirection × ℝ)) :
    quaternionWord ((X, t) :: w) = quaternionExponential X t * quaternionWord w := by
  simp only [quaternionWord, quaternionExponential, HodgeLean.Foundations.Library.Lie.expWord,
    List.map_cons, List.prod_cons]

private theorem quaternionWord_preserves (w : List (quaternionDirection × ℝ)) :
    let M := (quaternionWord w : Matrix (Fin 12) (Fin 12) ℂ)
    M.map (starRingEnd ℂ) = M ∧
      M.transpose * quaternionFormMatrix * M = quaternionFormMatrix ∧
      ∀ i : Fin 4, Commute M (quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i)) := by
  induction w with
  | nil => simp [quaternionWord, HodgeLean.Foundations.Library.Lie.expWord]
  | cons p w ih =>
    obtain ⟨X, t⟩ := p
    obtain ⟨hReal, hForm, hOperators⟩ := ih
    have hT := (lie_pelGenericGroup _ _ _).mp (quaternionDirection_tangent X)
    have hExpForm : (quaternionExponential X t : Matrix (Fin 12) (Fin 12) ℂ).transpose *
        quaternionFormMatrix * (quaternionExponential X t : Matrix (Fin 12) (Fin 12) ℂ) =
        quaternionFormMatrix := by
      rw [quaternionExponential, g2k_coe_expGL]
      exact g2k_exp_isometry _ _ hT.1 _
    have hExpOperators (i : Fin 4) : Commute (quaternionExponential X t : Matrix (Fin 12) (Fin 12) ℂ)
        (quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i)) := by
      rw [quaternionExponential, g2k_coe_expGL]
      exact g2k_exp_commute _ _ (hT.2 _ ⟨i, rfl⟩) _
    simp only [quaternionWord_cons, Matrix.GeneralLinearGroup.coe_mul]
    refine ⟨?_, ?_, fun i => (hExpOperators i).mul_left (hOperators i)⟩
    · rw [Matrix.map_mul, quaternionExponential_real, hReal]
    · let A := (quaternionExponential X t : Matrix (Fin 12) (Fin 12) ℂ)
      let B := (quaternionWord w : Matrix (Fin 12) (Fin 12) ℂ)
      change (A * B).transpose * quaternionFormMatrix * (A * B) = quaternionFormMatrix
      calc
        (A * B).transpose * quaternionFormMatrix * (A * B) =
            B.transpose * (A.transpose * quaternionFormMatrix * A) * B := by
          simp only [Matrix.transpose_mul, mul_assoc]
        _ = quaternionFormMatrix := by rw [hExpForm, hForm]

private noncomputable def quaternionMatrixEquiv (M : Matrix.GeneralLinearGroup (Fin 12) ℂ) :
    (ℂ ⊗[ℚ] quaternionRationalSpace) ≃ₗ[ℂ] (ℂ ⊗[ℚ] quaternionRationalSpace) :=
  Matrix.toLinOfInv quaternionComplexBasis quaternionComplexBasis M.val_inv M.inv_val

private theorem quaternionMatrixEquiv_preserves_form (M : Matrix.GeneralLinearGroup (Fin 12) ℂ)
    (hM : M.val.transpose * quaternionFormMatrix * M.val = quaternionFormMatrix) (x y :
      ℂ ⊗[ℚ] quaternionRationalSpace) :
    quaternionRationalForm.baseChange ℂ (quaternionMatrixEquiv M x) (quaternionMatrixEquiv M y) =
      quaternionRationalForm.baseChange ℂ x y := by
  let E := quaternionRationalForm.baseChange ℂ
  let u := (quaternionMatrixEquiv M).toLinearMap
  have hMatrix : LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis u = M.val :=
    LinearMap.toMatrix_toLin _ _ _
  have hForm : E.compl₁₂ u u = E := by
    apply (LinearMap.toMatrix₂ quaternionComplexBasis quaternionComplexBasis).injective
    rw [LinearMap.toMatrix₂_compl₁₂ quaternionComplexBasis quaternionComplexBasis
      quaternionComplexBasis quaternionComplexBasis, hMatrix]
    exact hM
  exact LinearMap.congr_fun₂ hForm x y

private noncomputable def quaternionRotationDirection : quaternionDirection :=
  ⟨(quaternionPeriodOperator ℤ).baseChange ℚ,
    (mem_skewCentralizerOfFamily _ _ _).2
      ⟨quaternionRationalRotation_skew, fun i => quaternionRationalRotation_commutes
        (QuaternionAlgebra.basisOneIJK _ _ _ i)⟩⟩

private theorem quaternionMatrixEquiv_preserves_conj (M : Matrix.GeneralLinearGroup (Fin 12) ℂ)
    (hM : M.val.map (starRingEnd ℂ) = M.val)
    (x : ℂ ⊗[ℚ] quaternionRationalSpace) :
    let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
    b2_conj (quaternionSpace ℤ) (c (quaternionMatrixEquiv M x)) =
      c (quaternionMatrixEquiv M (c.symm (b2_conj (quaternionSpace ℤ) (c x)))) := by
  dsimp only
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  let u := quaternionMatrixEquiv M
  let b := quaternionComplexBasis
  let conj := b2_conj (quaternionSpace ℤ)
  have hConjSmul (a : ℂ) (y : ℂ ⊗[ℤ] quaternionSpace ℤ) :
      conj (a • y) = starRingEnd ℂ a • conj y := b2a_conj_smul a y
  have hBasis (i : Fin 12) : conj (c (b i)) = c (b i) := by
    change conj (c (Algebra.TensorProduct.basis ℂ quaternionRationalBasis i)) =
      c (Algebra.TensorProduct.basis ℂ quaternionRationalBasis i)
    rw [Algebra.TensorProduct.basis_apply, b64b_cancel_conj, map_one]
  have hU (i : Fin 12) : u (b i) = ∑ j, M.val j i • b j :=
    Matrix.toLin_self b b M.val i
  have hReal (i j : Fin 12) : starRingEnd ℂ (M.val i j) = M.val i j :=
    congrArg (fun A : Matrix (Fin 12) (Fin 12) ℂ => A i j) hM
  have hUConj (i : Fin 12) : conj (c (u (b i))) = c (u (b i)) := by
    rw [hU]
    simp only [map_sum, map_smul, hConjSmul, hBasis, hReal]
  change conj (c (u x)) = c (u (c.symm (conj (c x))))
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, hConjSmul, hUConj, hBasis,
    LinearEquiv.symm_apply_apply]

private theorem quaternionMatrixEquiv_commutes (M : Matrix.GeneralLinearGroup (Fin 12) ℂ)
    (hM : ∀ i : Fin 4, Commute M.val
      (quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i)))
    (d : ℍ[ℚ, -3, 0, -1]) (x : ℂ ⊗[ℚ] quaternionRationalSpace) :
    (quaternionLatticeAction d).unop.baseChange ℂ (quaternionMatrixEquiv M x) =
      quaternionMatrixEquiv M ((quaternionLatticeAction d).unop.baseChange ℂ x) := by
  let b := quaternionComplexBasis
  let D : ℍ[ℚ, -3, 0, -1] →ₗ[ℚ] Matrix (Fin 12) (Fin 12) ℂ :=
    ((LinearMap.toMatrix b b).toLinearMap.restrictScalars ℚ).comp
      ((LinearMap.baseChangeHom ℚ ℂ quaternionRationalSpace quaternionRationalSpace).comp
        (quaternionLeftAction.toLinearMap.comp (starLinearEquiv ℚ).toLinearMap))
  have hD (q : ℍ[ℚ, -3, 0, -1]) : D q = quaternionOperatorMatrix q := rfl
  have hComm : Commute M.val (D d) := by
    rw [← (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1)).sum_repr d, map_sum]
    change M.val * _ = _ * M.val
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.map_smul, Matrix.mul_smul, Matrix.smul_mul, hD, (hM i).eq]
  let u := (quaternionMatrixEquiv M).toLinearMap
  let T := (quaternionLatticeAction d).unop.baseChange ℂ
  have hMatrix : LinearMap.toMatrix b b u = M.val := LinearMap.toMatrix_toLin _ _ _
  have hEq : T * u = u * T := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, hMatrix]
    exact hComm.eq.symm
  exact DFunLike.congr_fun hEq x

private noncomputable def quaternionWordPeriod (w : List (quaternionDirection × ℝ)) :
    Submodule ℂ (ℂ ⊗[ℤ] quaternionSpace ℤ) :=
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  let u := quaternionMatrixEquiv (quaternionWord w)
  quaternionPeriod.map (c.symm.trans (u.trans c)).toLinearMap

private theorem quaternionWordPeriod_data (w : List (quaternionDirection × ℝ)) :
    b2_IsWeightOne (quaternionSpace ℤ) (quaternionWordPeriod w) ∧
      b2_IsRiemannForm (quaternionSpace ℤ) (quaternionWordPeriod w) (quaternionTraceForm ℤ) ∧
      ∀ d,
        let F : Submodule ℂ (ℂ ⊗[ℚ] quaternionRationalSpace) := Submodule.comap
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)).toLinearMap
          (quaternionWordPeriod w)
        F.map ((quaternionLatticeAction d).unop.baseChange ℂ) ≤ F := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  let u := quaternionMatrixEquiv (quaternionWord w)
  let g := c.symm.trans (u.trans c)
  obtain ⟨hReal, hForm, hOperators⟩ := quaternionWord_preserves w
  have hConj (x : ℂ ⊗[ℤ] quaternionSpace ℤ) :
      b2_conj (quaternionSpace ℤ) (g x) = g (b2_conj (quaternionSpace ℤ) x) := by
    obtain ⟨x, rfl⟩ := c.surjective x
    simpa only [g, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
      quaternionMatrixEquiv_preserves_conj (quaternionWord w) hReal x
  have hIsometry (x y : ℂ ⊗[ℤ] quaternionSpace ℤ) :
      (quaternionTraceForm ℤ).baseChange ℂ (g x) (g y) =
        (quaternionTraceForm ℤ).baseChange ℂ x y := by
    obtain ⟨x, rfl⟩ := c.surjective x
    obtain ⟨y, rfl⟩ := c.surjective y
    change (quaternionTraceForm ℤ).baseChange ℂ (c (u (c.symm (c x))))
      (c (u (c.symm (c y)))) = (quaternionTraceForm ℤ).baseChange ℂ (c x) (c y)
    simpa only [LinearEquiv.symm_apply_apply] using
      (quaternionTraceForm_cancel (u x) (u y)).trans
        ((quaternionMatrixEquiv_preserves_form (quaternionWord w) hForm x y).trans
          (quaternionTraceForm_cancel x y).symm)
  exact ⟨(quaternionPeriod_transport g hConj hIsometry).1,
    (quaternionPeriod_transport g hConj hIsometry).2, fun d =>
      quaternionPeriod_pullback_transport u d
        (quaternionMatrixEquiv_commutes (quaternionWord w) hOperators d)⟩

private noncomputable def quaternionWordHodge (w : List (quaternionDirection × ℝ)) :
    ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] quaternionRationalSpace) :=
  fun k => (complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0 k).map
    (quaternionMatrixEquiv (quaternionWord w)).toLinearMap

private theorem quaternionWordHodge_internal (w : List (quaternionDirection × ℝ)) :
    DirectSum.IsInternal (quaternionWordHodge w) := by
  let J := ((quaternionPeriodOperator ℤ).baseChange ℚ).baseChange ℂ
  let u := quaternionMatrixEquiv (quaternionWord w)
  have hPair := (Submodule.orderIsoMapComap u).isCompl_iff.mp
    (isCompl_eigenspace_of_sq quaternionRationalRotation_sq)
  have hPieces : quaternionWordHodge w = fun k =>
      if k = (1, 0) then (Module.End.eigenspace J (-Complex.I)).map u.toLinearMap
      else if k = (0, 1) then (Module.End.eigenspace J Complex.I).map u.toLinearMap else ⊥ := by
    funext k
    simp only [quaternionWordHodge, complexStructureHodge, J, u]
    split_ifs <;> simp only [Submodule.map_bot]
  rw [hPieces]
  exact isInternal_pair hPair (by decide : ((1, 0) : ℤ × ℤ) ≠ (0, 1))

private theorem markedQuaternionFibre_of_period
    (F : Submodule ℂ (ℂ ⊗[ℤ] quaternionSpace ℤ))
    (hF : b2_IsWeightOne (quaternionSpace ℤ) F)
    (hQ : b2_IsRiemannForm (quaternionSpace ℤ) F (quaternionTraceForm ℤ))
    (hStable : ∀ d,
      (F.comap (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ
        (quaternionSpace ℤ)).toLinearMap).map ((quaternionLatticeAction d).unop.baseChange ℂ) ≤
      F.comap (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ
        (quaternionSpace ℤ)).toLinearMap) :
    let L := quaternionSpace ℤ
    let Q := quaternionTraceForm ℤ
    let A := b5_model L F hF Q
    letI := b5_groupObj L F hF Q hQ
    letI := b5_commutative_aux L F hF Q hQ
    letI : IsIntegral A.left := b5_integral L F hF Q hQ
    letI : Smooth A.hom := b5_smooth L F hF Q hQ
    letI : IsProjective A.hom := b5_projective L F hF Q hQ
    let pol := b63g_modelClass L F hF Q hQ
    ∃ (hpol : Symplectic.IsNondegenerate
        (polarizationVec (torusCohomology_cupProductOf A) pol))
      (e : ℚ ⊗[ℤ] L ≃ₗ[ℚ] HQ A 1) (rho : ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] AbelianEnd0 A),
      TopologicalSpace.dim A.left = 6 ∧
      PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
        (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol ∧
      (∀ x y, polarizationForm (torusCohomology_cupProductOf A) hpol (e x) (e y) =
        Q.baseChange ℚ x y) ∧
      (F.comap (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ L).toLinearMap).map
        (e.toLinearMap.baseChange ℂ) = cohomologyHodgePiece A 1 (1, 0) ∧
      (abelianEnd0Action A).comp rho = markedAction quaternionLatticeAction e ∧
      (∀ d x y, polarizationForm (torusCohomology_cupProductOf A) hpol
          ((abelianEnd0Action A (rho d)).unop x) y =
        polarizationForm (torusCohomology_cupProductOf A) hpol x
          ((abelianEnd0Action A (rho (star d))).unop y)) := by
  dsimp only
  let L := quaternionSpace ℤ
  let Q := quaternionTraceForm ℤ
  let A := b5_model L F hF Q
  letI := b5_groupObj L F hF Q hQ
  letI := b5_commutative_aux L F hF Q hQ
  letI : IsIntegral A.left := b5_integral L F hF Q hQ
  letI : Smooth A.hom := b5_smooth L F hF Q hQ
  letI : IsProjective A.hom := b5_projective L F hF Q hQ
  obtain ⟨hpol, e, hDim, hPos, hForm, hFiltration⟩ :=
    markedFibre_of_period L quaternionLattice_rank F hF Q hQ
  have hHolomorphic : cohomologyHodgePiece A 1 (1, 0) = complexHolomorphicH1 A := by
    rw [spec_g4_cohomologyHodgePiece_one_eq]
    simp only [latticeHodgePieces, ite_true]
  have hStableMarked (d : ℍ[ℚ, -3, 0, -1]) :
      (complexHolomorphicH1 A).map
        ((markedAction quaternionLatticeAction e d).unop.baseChange ℂ) ≤
        complexHolomorphicH1 A := by
    rw [← hHolomorphic, ← hFiltration]
    have hComm (x : ℂ ⊗[ℚ] (ℚ ⊗[ℤ] L)) :
        ((markedAction quaternionLatticeAction e d).unop.baseChange ℂ)
          ((e.toLinearMap.baseChange ℂ) x) =
        e.toLinearMap.baseChange ℂ ((quaternionLatticeAction d).unop.baseChange ℂ x) := by
      induction x using TensorProduct.inductionOn with
      | tmul c x =>
        simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, markedAction_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_map.mpr ⟨_, ?_, (hComm x).symm⟩
    exact hStable d (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  obtain ⟨rho, hRho⟩ :=
    algebraize_marked_quaternion_action A (markedAction quaternionLatticeAction e) hStableMarked
  refine ⟨hpol, e, rho, hDim, hPos, hForm, hFiltration, hRho, ?_⟩
  intro d x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  have hAction (q : ℍ[ℚ, -3, 0, -1]) :
      abelianEnd0Action A (rho q) = markedAction quaternionLatticeAction e q :=
    DFunLike.congr_fun hRho q
  rw [hAction, hAction, markedAction_apply, markedAction_apply, hForm, hForm]
  exact quaternionLatticeAction_adjoint d x y

private noncomputable def quaternionSkewSpan :
    Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] quaternionRationalSpace)) :=
  HodgeLean.Foundations.complexSpan
    (skewCentralizerOfFamily quaternionRationalForm quaternionRationalOperators)

private noncomputable def quaternionSkewMatrices : Submodule ℂ (Matrix (Fin 12) (Fin 12) ℂ) :=
  quaternionSkewSpan.map
    (LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis).toLinearMap

private theorem quaternionDirectionMatrix_span :
    Submodule.span ℂ (Set.range quaternionDirectionMatrix) = quaternionSkewMatrices := by
  rw [quaternionSkewMatrices, quaternionSkewSpan, HodgeLean.Foundations.complexSpan,
    Submodule.map_span]
  congr 1
  ext A
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨_, ⟨X.val, X.property, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨⟨X, hX⟩, rfl⟩

private theorem mem_quaternionSkewMatrices_iff (A : Matrix (Fin 12) (Fin 12) ℂ) :
    A ∈ quaternionSkewMatrices ↔
      A.transpose * quaternionFormMatrix + quaternionFormMatrix * A = 0 ∧
        ∀ i : Fin 4, A * quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i) =
          quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i) * A := by
  have hTangent : quaternionSkewMatrices = g1_lieOfSet (pelGenericGroup quaternionFormMatrix
      (Set.range fun i : Fin 4 =>
        quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i))) :=
    (pelGenericGroup_tangent quaternionRationalBasis quaternionRationalForm
      quaternionRationalOperators).symm
  rw [hTangent, lie_pelGenericGroup, Set.forall_mem_range]

/-- Supplies `hAd` of the exponential chart statement. -/
private theorem quaternionSkewMatrices_conj (X : quaternionDirection) (t : ℝ)
    (A : Matrix (Fin 12) (Fin 12) ℂ) (hA : A ∈ quaternionSkewMatrices) :
    (g2k_expGL (quaternionDirectionMatrix X) (t : ℂ)).val * A *
      (g2k_expGL (quaternionDirectionMatrix X) (t : ℂ))⁻¹.val ∈ quaternionSkewMatrices := by
  have hWord : quaternionWord [(X, t)] = g2k_expGL (quaternionDirectionMatrix X) (t : ℂ) := by
    simp only [quaternionWord, HodgeLean.Foundations.Library.Lie.expWord, List.map_cons,
      List.map_nil, List.prod_singleton]
  obtain ⟨-, hForm, hOperators⟩ := quaternionWord_preserves [(X, t)]
  rw [hWord] at hForm hOperators
  obtain ⟨hSkew, hComm⟩ := (mem_quaternionSkewMatrices_iff A).mp hA
  generalize g2k_expGL (quaternionDirectionMatrix X) (t : ℂ) = g at hForm hOperators ⊢
  have hRight : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hLeft : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hLeftT : g⁻¹.val.transpose * g.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, hRight, Matrix.transpose_one]
  have hFormRight : g.val.transpose * quaternionFormMatrix = quaternionFormMatrix * g⁻¹.val := by
    calc
      _ = g.val.transpose * quaternionFormMatrix * (g.val * g⁻¹.val) := by rw [hRight, mul_one]
      _ = g.val.transpose * quaternionFormMatrix * g.val * g⁻¹.val := by rw [← mul_assoc]
      _ = _ := by rw [hForm]
  have hFormLeft : quaternionFormMatrix * g.val = g⁻¹.val.transpose * quaternionFormMatrix := by
    calc
      _ = g⁻¹.val.transpose * g.val.transpose * (quaternionFormMatrix * g.val) := by
        rw [hLeftT, one_mul]
      _ = g⁻¹.val.transpose * (g.val.transpose * quaternionFormMatrix * g.val) := by
        simp only [mul_assoc]
      _ = _ := by rw [hForm]
  refine (mem_quaternionSkewMatrices_iff _).mpr ⟨?_, fun i => ?_⟩
  · calc
      _ = g⁻¹.val.transpose * A.transpose * (g.val.transpose * quaternionFormMatrix) +
          quaternionFormMatrix * g.val * A * g⁻¹.val := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = g⁻¹.val.transpose *
          (A.transpose * quaternionFormMatrix + quaternionFormMatrix * A) * g⁻¹.val := by
        rw [hFormRight, hFormLeft]
        simp only [mul_add, add_mul, mul_assoc]
      _ = 0 := by rw [hSkew, mul_zero, zero_mul]
  · let T := quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK _ _ _ i)
    have hT : g.val * T = T * g.val := (hOperators i).eq
    have hInv : g⁻¹.val * T = T * g⁻¹.val := by
      calc
        _ = g⁻¹.val * T * (g.val * g⁻¹.val) := by rw [hRight, mul_one]
        _ = g⁻¹.val * (T * g.val) * g⁻¹.val := by simp only [mul_assoc]
        _ = g⁻¹.val * g.val * T * g⁻¹.val := by rw [← hT]; simp only [mul_assoc]
        _ = _ := by rw [hLeft, one_mul]
    change g.val * A * g⁻¹.val * T = T * (g.val * A * g⁻¹.val)
    calc
      _ = g.val * (A * T) * g⁻¹.val := by rw [mul_assoc, hInv]; simp only [mul_assoc]
      _ = g.val * T * A * g⁻¹.val := by rw [hComm i]; simp only [mul_assoc, T]
      _ = _ := by rw [hT]; simp only [mul_assoc]

private theorem quaternionRationalOperators_eq (i : Fin 4) :
    let q := QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i
    quaternionRationalOperators i = quaternionLeftAction q ∨
      quaternionRationalOperators i = -quaternionLeftAction q := by
  intro q
  have hStar : star q = q ∨ star q = -q := by
    have hq : q = (QuaternionAlgebra.equivTuple (-3 : ℚ) 0 (-1)).symm (Pi.single i 1) :=
      congrFun (Module.Basis.coe_ofEquivFun
        (QuaternionAlgebra.linearEquivTuple (-3 : ℚ) 0 (-1))) i
    rw [hq]
    fin_cases i
    · left; ext <;> decide +kernel
    all_goals right; ext <;> decide +kernel
  change quaternionLeftAction (star q) = _ ∨ quaternionLeftAction (star q) = _
  rcases hStar with h | h
  · exact .inl (congrArg quaternionLeftAction h)
  · exact .inr ((congrArg quaternionLeftAction h).trans (map_neg _ _))

/-- Supplies `hSimple` of the exponential chart statement from the ideal statement. -/
private theorem quaternionSkewMatrices_ideal (I : Submodule ℂ (Matrix (Fin 12) (Fin 12) ℂ))
    (hI : I ≤ quaternionSkewMatrices)
    (hBracket : ∀ A ∈ quaternionSkewMatrices, ∀ B ∈ I, A * B - B * A ∈ I) :
    I = ⊥ ∨ I = quaternionSkewMatrices := by
  let M := LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis
  let left := fun i : Fin 4 =>
    quaternionLeftAction (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)
  have hFamily : skewCentralizerOfFamily quaternionRationalForm left =
      skewCentralizerOfFamily quaternionRationalForm quaternionRationalOperators := by
    ext X
    rw [mem_skewCentralizerOfFamily, mem_skewCentralizerOfFamily]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rcases quaternionRationalOperators_eq i with h | h
    · rw [h]
    · rw [h, mul_neg, neg_mul, neg_inj]
  have hSpan : HodgeLean.Foundations.complexSpan
      (skewCentralizerOfFamily quaternionRationalForm left) = quaternionSkewSpan :=
    congrArg HodgeLean.Foundations.complexSpan hFamily
  have hDim : Module.finrank ℚ quaternionRationalSpace = 12 := by
    rw [Module.finrank_eq_card_basis quaternionRationalBasis, Fintype.card_fin]
  have hAlt : quaternionRationalForm.IsAlt := fun x =>
    (quaternionTraceForm_baseChange x x).trans (quaternionTraceForm_alt _)
  have hAdj (q : ℍ[ℚ, -3, 0, -1]) (x y : quaternionRationalSpace) :
      quaternionRationalForm (quaternionLeftAction q x) y =
        quaternionRationalForm x (quaternionLeftAction (star q) y) := by
    have h := quaternionLatticeAction_adjoint (star q) x y
    change quaternionRationalForm (quaternionLeftAction (star (star q)) x) y =
      quaternionRationalForm x (quaternionLeftAction (star (star (star q))) y) at h
    simpa only [star_star] using h
  have hMul (X Y : Module.End ℂ (ℂ ⊗[ℚ] quaternionRationalSpace)) :
      M (X * Y - Y * X) = M X * M Y - M Y * M X := by
    rw [map_sub, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
  have hIdeal := HodgeLean.Foundations.Abdulali.rational_quaternion_skew_centralizer_ideal
    hDim (-1) (by norm_num) quaternionLeftAction quaternionRationalForm hAlt
    quaternionRationalForm_nondegenerate hAdj (I.comap M.toLinearMap)
    (by
      change I.comap M.toLinearMap ≤ HodgeLean.Foundations.complexSpan
        (skewCentralizerOfFamily quaternionRationalForm left)
      rw [hSpan]
      intro X hX
      obtain ⟨Y, hY, hYX⟩ := Submodule.mem_map.mp (hI hX)
      exact M.injective hYX ▸ hY)
    (by
      change ∀ X ∈ HodgeLean.Foundations.complexSpan
        (skewCentralizerOfFamily quaternionRationalForm left), _
      rw [hSpan]
      intro X hX Y hY
      change M (X * Y - Y * X) ∈ I
      rw [hMul]
      exact hBracket _ (Submodule.mem_map_of_mem hX) _ hY)
  have hImage : (I.comap M.toLinearMap).map M.toLinearMap = I :=
    Submodule.map_comap_eq_of_surjective M.surjective I
  rcases hIdeal with h | h
  · left
    rw [← hImage, h, Submodule.map_bot]
  · right
    rw [← hImage, h]
    exact congrArg (Submodule.map M.toLinearMap) hSpan

private noncomputable def quaternionInitialGrading :
    Module.End ℂ (ℂ ⊗[ℚ] quaternionRationalSpace) :=
  gradingOperator (complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0)
    (isInternal_complexStructureHodge quaternionRationalRotation_sq (by decide))

private noncomputable def quaternionInitialMatrix : Matrix (Fin 12) (Fin 12) ℂ :=
  LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis quaternionInitialGrading

private theorem quaternionInitialGrading_eq :
    quaternionInitialGrading =
      (-(((1 : ℤ) : ℂ) - ((0 : ℤ) : ℂ))) •
        ((quaternionPeriodOperator ℤ).baseChange ℚ).baseChange ℂ :=
  gradingOperator_complexStructureHodge quaternionRationalRotation_sq (by decide)

/-- Supplies `hY` of the exponential chart statement. -/
private theorem quaternionInitialMatrix_mem :
    quaternionInitialMatrix ∈ quaternionSkewMatrices := by
  refine Submodule.mem_map_of_mem ?_
  rw [quaternionInitialGrading_eq]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, quaternionRotationDirection.property, rfl⟩)

/-- Supplies `hY0` of the exponential chart statement. -/
private theorem quaternionInitialMatrix_ne_zero : quaternionInitialMatrix ≠ 0 := by
  intro h
  have hZero : quaternionInitialGrading = 0 :=
    (LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis).map_eq_zero_iff.mp h
  rw [quaternionInitialGrading_eq] at hZero
  have hJ : ((quaternionPeriodOperator ℤ).baseChange ℚ).baseChange ℂ = 0 :=
    (smul_eq_zero.mp hZero).resolve_left (by norm_num)
  have hSq := baseChange_baseChange_of_sq quaternionRationalRotation_sq (quaternionComplexBasis 0)
  rw [hJ, LinearMap.zero_apply] at hSq
  exact quaternionComplexBasis.ne_zero 0 (neg_eq_zero.mp hSq.symm)

private theorem toMatrix_conj_of_matrix {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin n) ℂ V) (u : V ≃ₗ[ℂ] V) (W : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hu : LinearMap.toMatrix b b u.toLinearMap = W.val) (C : Module.End ℂ V) :
    LinearMap.toMatrix b b (u.conj C) = W.val * LinearMap.toMatrix b b C * W⁻¹.val := by
  have hComp : u.conj C * u.toLinearMap = u.toLinearMap * C := by
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  have h := congrArg (LinearMap.toMatrix b b) hComp
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, hu] at h
  rw [← h, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

private theorem toMatrix_grading_of_map {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin n) ℂ (ℂ ⊗[ℚ] V)) (H H' : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hH : DirectSum.IsInternal H) (hH' : DirectSum.IsInternal H')
    (u : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (W : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hu : LinearMap.toMatrix b b u.toLinearMap = W.val)
    (hPieces : ∀ pq, H' pq = (H pq).map u.toLinearMap) :
    LinearMap.toMatrix b b (gradingOperator H' hH') =
      W.val * LinearMap.toMatrix b b (gradingOperator H hH) * W⁻¹.val := by
  rw [gradingOperator_map_equiv H hH H' hH' u hPieces]
  exact toMatrix_conj_of_matrix b u W hu _

private theorem toMatrix_circle_of_map {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin n) ℂ (ℂ ⊗[ℚ] V)) (H H' : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hH : DirectSum.IsInternal H) (hH' : DirectSum.IsInternal H')
    (u : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (W : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hu : LinearMap.toMatrix b b u.toLinearMap = W.val)
    (hPieces : ∀ pq, H' pq = (H pq).map u.toLinearMap) (z : Circle) :
    LinearMap.toMatrix b b (g2_circleAction H' hH' z) =
      W.val * LinearMap.toMatrix b b (g2_circleAction H hH z) * W⁻¹.val := by
  rw [circleAction_map_equiv H hH H' hH' u hPieces]
  exact toMatrix_conj_of_matrix b u W hu _

private theorem toMatrix_quaternionMatrixEquiv (W : Matrix.GeneralLinearGroup (Fin 12) ℂ) :
    LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis
      (quaternionMatrixEquiv W).toLinearMap = W.val :=
  LinearMap.toMatrix_toLin _ _ _

private theorem quaternionWordHodge_grading (w : List (quaternionDirection × ℝ)) :
    LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis
        (gradingOperator (quaternionWordHodge w) (quaternionWordHodge_internal w)) =
      (quaternionWord w).val * quaternionInitialMatrix * (quaternionWord w)⁻¹.val := by
  rw [quaternionInitialMatrix, quaternionInitialGrading]
  exact toMatrix_grading_of_map _ _ _ _ _ (quaternionMatrixEquiv (quaternionWord w)) _
    (toMatrix_quaternionMatrixEquiv _) (fun _ => rfl)

private theorem quaternionWordHodge_circle (w : List (quaternionDirection × ℝ)) (z : Circle) :
    (g2h_circleMat (quaternionWordHodge w) (quaternionWordHodge_internal w)
        quaternionRationalBasis z).val =
      (quaternionWord w).val *
        LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis
          (g2_circleAction _ (isInternal_complexStructureHodge quaternionRationalRotation_sq
            (by decide : (1 : ℤ) ≠ 0)) z) * (quaternionWord w)⁻¹.val :=
  toMatrix_circle_of_map quaternionComplexBasis _ _ _ (quaternionWordHodge_internal w)
    (quaternionMatrixEquiv (quaternionWord w)) _ (toMatrix_quaternionMatrixEquiv _)
    (fun _ => rfl) z

private theorem quaternionInitialHodge_cases (pq : ℤ × ℤ)
    (x : ℂ ⊗[ℚ] quaternionRationalSpace)
    (hx : x ∈ complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0 pq) :
    let J := ((quaternionPeriodOperator ℤ).baseChange ℚ).baseChange ℂ
    (pq = (1, 0) ∧ x ∈ Module.End.eigenspace J (-Complex.I)) ∨
      (pq = (0, 1) ∧ x ∈ Module.End.eigenspace J Complex.I) ∨ x = 0 := by
  simp only [complexStructureHodge] at hx
  split_ifs at hx with h₁ h₂
  · exact .inl ⟨h₁, hx⟩
  · exact .inr (.inl ⟨h₂, hx⟩)
  · exact .inr (.inr ((Submodule.mem_bot ℂ).mp hx))

/-- Supplies `hE` of the selection statement. -/
private theorem quaternionWordHodge_orthogonal (w : List (quaternionDirection × ℝ)) (p q r s : ℤ)
    (x : ℂ ⊗[ℚ] quaternionRationalSpace) (hx : x ∈ quaternionWordHodge w (p, q))
    (y : ℂ ⊗[ℚ] quaternionRationalSpace) (hy : y ∈ quaternionWordHodge w (r, s))
    (hne : p - q + (r - s) ≠ 0) :
    quaternionRationalForm.baseChange ℂ x y = 0 := by
  obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.mp hy
  refine (quaternionMatrixEquiv_preserves_form (quaternionWord w)
    (quaternionWord_preserves w).2.1 x₀ y₀).trans ?_
  have hSkew := WeilPower.skew_baseChange quaternionRationalForm
    ((quaternionPeriodOperator ℤ).baseChange ℚ)
    fun x y => eq_neg_of_add_eq_zero_left (quaternionRationalRotation_skew x y)
  rcases quaternionInitialHodge_cases _ x₀ hx₀ with ⟨h₁, hx₁⟩ | ⟨h₁, hx₁⟩ | rfl
  · rcases quaternionInitialHodge_cases _ y₀ hy₀ with ⟨h₂, hy₁⟩ | ⟨h₂, hy₁⟩ | rfl
    · exact WeilPower.eigenspaces_orthogonal _ _ hSkew (by simp [← two_mul, ← neg_add]) hx₁ hy₁
    · simp only [Prod.mk.injEq] at h₁ h₂
      omega
    · rw [map_zero]
  · rcases quaternionInitialHodge_cases _ y₀ hy₀ with ⟨h₂, hy₁⟩ | ⟨h₂, hy₁⟩ | rfl
    · simp only [Prod.mk.injEq] at h₁ h₂
      omega
    · exact WeilPower.eigenspaces_orthogonal _ _ hSkew (by simp [← two_mul]) hx₁ hy₁
    · rw [map_zero]
  · rw [map_zero, LinearMap.zero_apply]

/-- Supplies `hF` of the selection statement. -/
private theorem quaternionWordHodge_operators (w : List (quaternionDirection × ℝ)) (i : Fin 4)
    (pq : ℤ × ℤ) (x : ℂ ⊗[ℚ] quaternionRationalSpace) (hx : x ∈ quaternionWordHodge w pq) :
    (quaternionRationalOperators i).baseChange ℂ x ∈ quaternionWordHodge w pq := by
  let J := (quaternionPeriodOperator ℤ).baseChange ℚ
  let T := quaternionRationalOperators i
  obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.mp hx
  have hComm (y : ℂ ⊗[ℚ] quaternionRationalSpace) :
      J.baseChange ℂ (T.baseChange ℂ y) = T.baseChange ℂ (J.baseChange ℂ y) := by
    have h : J.comp T = T.comp J := quaternionRationalRotation_commutes _
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp,
      LinearMap.comp_apply]
  have hEigen (a : ℂ) (y : ℂ ⊗[ℚ] quaternionRationalSpace)
      (hy : y ∈ Module.End.eigenspace (J.baseChange ℂ) a) :
      T.baseChange ℂ y ∈ Module.End.eigenspace (J.baseChange ℂ) a := by
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [hComm, hy, map_smul]
  have hImage : T.baseChange ℂ ((quaternionMatrixEquiv (quaternionWord w)).toLinearMap x₀) =
      (quaternionMatrixEquiv (quaternionWord w)).toLinearMap (T.baseChange ℂ x₀) := by
    rw [LinearEquiv.coe_coe]
    exact quaternionMatrixEquiv_commutes (quaternionWord w) (quaternionWord_preserves w).2.2
      (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i) x₀
  refine Submodule.mem_map.mpr ⟨T.baseChange ℂ x₀, ?_, hImage.symm⟩
  change x₀ ∈ complexStructureHodge J 1 0 pq at hx₀
  change _ ∈ complexStructureHodge J 1 0 pq
  simp only [complexStructureHodge] at hx₀ ⊢
  split_ifs at hx₀ ⊢
  · exact hEigen _ x₀ hx₀
  · exact hEigen _ x₀ hx₀
  · rw [(Submodule.mem_bot ℂ).mp hx₀, map_zero]
    exact Submodule.zero_mem _

/-- Along some finite chart of words the circle matrices are analytic, and the grading operators
span the complexified skew centralizer. These are `hAn` and `hSpan` of the selection statement.
Source: bookkeeping: shown here. -/
private theorem exists_quaternionWord_chart :
    ∃ (m : ℕ) (d : Fin m → quaternionDirection),
      (∀ (z : Circle) (i j : Fin 12), AnalyticOnNhd ℝ (fun t : Fin m → ℝ =>
        (g2h_circleMat (quaternionWordHodge (List.ofFn fun a => (d a, t a)))
          (quaternionWordHodge_internal (List.ofFn fun a => (d a, t a)))
          quaternionRationalBasis z).val i j) Set.univ) ∧
      quaternionSkewSpan ≤ Submodule.span ℂ (Set.range fun t : Fin m → ℝ =>
        gradingOperator (quaternionWordHodge (List.ofFn fun a => (d a, t a)))
          (quaternionWordHodge_internal (List.ofFn fun a => (d a, t a)))) := by
  obtain ⟨m, d, hd⟩ := HodgeLean.Foundations.Library.Lie.exists_expWord_chart_span_eq
    quaternionSkewMatrices quaternionDirectionMatrix quaternionDirectionMatrix_span
    quaternionSkewMatrices_conj quaternionSkewMatrices_ideal quaternionInitialMatrix
    quaternionInitialMatrix_mem quaternionInitialMatrix_ne_zero
  refine ⟨m, d, fun z i j => ?_, ?_⟩
  · have hEntries (i j : Fin 12) := HodgeLean.Foundations.Library.Lie.expWord_chart_analytic
      quaternionDirectionMatrix d i j
    simp only [quaternionWordHodge_circle, Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun a _ =>
      (Finset.analyticOnNhd_fun_sum _ fun c _ =>
        (hEntries i c).1.mul analyticOnNhd_const).mul (hEntries a j).2
  · refine (Submodule.map_le_map_iff_of_injective
      (LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis).injective _ _).mp ?_
    change quaternionSkewMatrices ≤ _
    rw [← hd, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨t, rfl⟩,
      quaternionWordHodge_grading (List.ofFn fun a => (d a, t a))⟩

/-- Some exponential word in the quaternionic directions has the connected PEL group of the form
and the four operator matrices as its Hodge group, in the rational basis of the lattice.
Source: Abdulali, Internat. J. Math. 10 (1999), §§2.5 and 4. -/
private theorem exists_quaternionWord_generic :
    ∃ w : List (quaternionDirection × ℝ),
      g2_hodgeGroup (quaternionWordHodge w) (quaternionWordHodge_internal w)
          quaternionRationalBasis =
        pelGenericGroup quaternionFormMatrix (Set.range fun i : Fin 4 =>
          quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)) := by
  obtain ⟨m, d, hAnalytic, hSpan⟩ := exists_quaternionWord_chart
  let word := fun t : Fin m → ℝ => List.ofFn fun a => (d a, t a)
  obtain ⟨t, ht⟩ :=
    HodgeLean.Foundations.Program.GeneralTypeIII.exists_hodgeGroup_eq_pelGenericGroup
      quaternionRationalBasis quaternionRationalForm quaternionRationalOperators
      (fun t => quaternionWordHodge (word t)) (fun t => quaternionWordHodge_internal (word t))
      hAnalytic (fun t => quaternionWordHodge_orthogonal (word t))
      (fun t => quaternionWordHodge_operators (word t)) hSpan
  exact ⟨word t, ht⟩

/-- First identity of unit U5: the marked period of a word, read in the rational space, is the
`(1, 0)` piece of the moved complex structure.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, §1.2. -/
private theorem quaternionWordPeriod_comap (w : List (quaternionDirection × ℝ)) :
    (quaternionWordPeriod w).comap
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)).toLinearMap =
      quaternionWordHodge w (1, 0) := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  let u := quaternionMatrixEquiv (quaternionWord w)
  have hInitial : complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0 (1, 0) =
      quaternionPeriod.comap c.toLinearMap := by
    rw [quaternionPeriod_comap]
    exact if_pos rfl
  change (quaternionPeriod.map (c.symm.trans (u.trans c)).toLinearMap).comap c.toLinearMap =
    (complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0 (1, 0)).map u.toLinearMap
  rw [hInitial]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp
      (show c x ∈ quaternionPeriod.map (c.symm.trans (u.trans c)).toLinearMap from hx)
    refine Submodule.mem_map.mpr ⟨c.symm y, ?_, c.injective heq⟩
    change c (c.symm y) ∈ quaternionPeriod
    rwa [LinearEquiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    refine Submodule.mem_map.mpr ⟨c y, hy, ?_⟩
    change c (u (c.symm (c y))) = c (u y)
    rw [LinearEquiv.symm_apply_apply]

/-- Second identity of unit U5: lattice conjugation is rational conjugation after cancelling the
intermediate scalars.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, §1.2. -/
private theorem quaternion_cancel_conj (x : ℂ ⊗[ℚ] quaternionRationalSpace) :
    b2_conj (quaternionSpace ℤ)
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ) x) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
        (complexConj quaternionRationalSpace x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y => rw [b64b_cancel_conj, complexConj_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The moved complex structure is a real Hodge structure.
Source: bookkeeping: shown here from `complexStructureHodge_conj`. -/
private theorem quaternionWordHodge_conj (w : List (quaternionDirection × ℝ)) (p q : ℤ)
    (x : ℂ ⊗[ℚ] quaternionRationalSpace) (hx : x ∈ quaternionWordHodge w (p, q)) :
    complexConj quaternionRationalSpace x ∈ quaternionWordHodge w (q, p) := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ (quaternionSpace ℤ)
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  refine Submodule.mem_map.mpr ⟨complexConj quaternionRationalSpace y,
    complexStructureHodge_conj (by decide) p q y hy, c.injective ?_⟩
  have h := quaternionMatrixEquiv_preserves_conj (quaternionWord w) (quaternionWord_preserves w).1 y
  dsimp only at h
  rw [quaternion_cancel_conj, quaternion_cancel_conj, LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- A rational marking that carries the `(1, 0)` piece of a real weight-one structure onto the
holomorphic piece of an abelian variety carries every piece.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, §1.2 and Theorem 1.4.1. -/
private theorem cohomologyHodgePiece_eq_map_marking (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    {V : Type*} [AddCommGroup V] [Module ℚ V] (e : V ≃ₗ[ℚ] HQ A 1)
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hConj : ∀ p q, ∀ x ∈ H (p, q), complexConj V x ∈ H (q, p))
    (hZero : ∀ pq, pq ≠ (1, 0) → pq ≠ (0, 1) → H pq = ⊥)
    (hHol : (H (1, 0)).map (e.toLinearMap.baseChange ℂ) = cohomologyHodgePiece A 1 (1, 0))
    (pq : ℤ × ℤ) :
    cohomologyHodgePiece A 1 pq = (H pq).map (e.toLinearMap.baseChange ℂ) := by
  have hSigma (x : ℂ ⊗[ℚ] V) : HodgeBlocks.sigmaQ V x = complexConj V x :=
    LinearMap.congr_fun sigmaQR_eq_complexConj x
  by_cases h₁ : pq = (1, 0)
  · rw [h₁, hHol]
  by_cases h₂ : pq = (0, 1)
  · rw [h₂, ← cohomologyHodgePiece_map_sigmaQ A 1 1 0, ← hHol]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine Submodule.mem_map.mpr ⟨complexConj V x, hConj 1 0 x hx, ?_⟩
      rw [← hSigma]
      exact (HodgeBlocks.sigmaQ_baseChange e.toLinearMap x).symm
    · rintro ⟨x, hx, rfl⟩
      refine Submodule.mem_map.mpr ⟨_, Submodule.mem_map.mpr
        ⟨complexConj V x, hConj 0 1 x hx, rfl⟩, ?_⟩
      rw [← hSigma]
      exact (HodgeBlocks.sigmaQ_baseChange e.toLinearMap _).trans
        (congrArg _ (HodgeBlocks.sigmaQ_involutive V x))
  · rw [hZero pq h₁ h₂, Submodule.map_bot, spec_g4_cohomologyHodgePiece_one_eq]
    exact (if_neg h₁).trans (if_neg h₂)

private theorem quaternionWordHodge_eq_bot (w : List (quaternionDirection × ℝ)) (pq : ℤ × ℤ)
    (h₁ : pq ≠ (1, 0)) (h₂ : pq ≠ (0, 1)) : quaternionWordHodge w pq = ⊥ := by
  have h : complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0 pq = ⊥ :=
    (if_neg h₁).trans (if_neg h₂)
  rw [quaternionWordHodge, h, Submodule.map_bot]

private theorem toMatrix₂_baseChange_of_marking {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (b : Module.Basis (Fin n) ℚ V) (e : V ≃ₗ[ℚ] V')
    (E : LinearMap.BilinForm ℚ V) (E' : LinearMap.BilinForm ℚ V')
    (h : ∀ x y, E' (e x) (e y) = E x y) :
    LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ (b.map e))
        (Algebra.TensorProduct.basis ℂ (b.map e)) (E'.baseChange ℂ) =
      LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b) (Algebra.TensorProduct.basis ℂ b)
        (E.baseChange ℂ) := by
  ext i j
  simp only [LinearMap.toMatrix₂_apply, Algebra.TensorProduct.basis_apply, Module.Basis.map_apply,
    LinearMap.BilinForm.baseChange_tmul, h]

private theorem toMatrix_baseChange_of_marking {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (b : Module.Basis (Fin n) ℚ V) (e : V ≃ₗ[ℚ] V')
    (T : Module.End ℚ V) (T' : Module.End ℚ V') (h : ∀ x, T' (e x) = e (T x)) :
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ (b.map e))
        (Algebra.TensorProduct.basis ℂ (b.map e)) (T'.baseChange ℂ) =
      LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b) (Algebra.TensorProduct.basis ℂ b)
        (T.baseChange ℂ) := by
  have hRational : LinearMap.toMatrix (b.map e) (b.map e) T' = LinearMap.toMatrix b b T := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply, h,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange, hRational]

/-- The word packaging over an abstract marked variety: the marking carries the selected Hodge
group, the form and the operators, and the generic group fixes the endomorphism algebra.
Source: Abdulali, Internat. J. Math. 10 (1999), §2.5 and Example 5.1;
G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX lines 633 and 639. -/
private theorem polarizedSixfold_of_markedWord (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (w : List (quaternionDirection × ℝ))
    (hw : g2_hodgeGroup (quaternionWordHodge w) (quaternionWordHodge_internal w)
        quaternionRationalBasis =
      pelGenericGroup quaternionFormMatrix (Set.range fun i : Fin 4 =>
        quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)))
    (pol : HQ A 2)
    (hpol : Symplectic.IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (e : quaternionRationalSpace ≃ₗ[ℚ] HQ A 1) (rho : ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] AbelianEnd0 A)
    (hDim : TopologicalSpace.dim A.left = 6)
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol)
    (hForm : ∀ x y, polarizationForm (torusCohomology_cupProductOf A) hpol (e x) (e y) =
      (quaternionTraceForm ℤ).baseChange ℚ x y)
    (hHol : (quaternionWordHodge w (1, 0)).map (e.toLinearMap.baseChange ℂ) =
      cohomologyHodgePiece A 1 (1, 0))
    (hRho : (abelianEnd0Action A).comp rho = markedAction quaternionLatticeAction e)
    (hAdj : ∀ d x y, polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y)) :
    letI := (torusCohomology_cupProductOf A).finite
    ∃ (G : TypeIIIPolarizedSixfold A pol) (n : ℕ) (basis : Module.Basis (Fin n) ℚ (HQ A 1)),
      g2_hodgeGroup
        (abelianVarietyCohomologyOf (finiteBetti_abelian A)
          (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
          (torusCohomology_cupProductOf A)).weight1.H
        (abelianVarietyCohomologyOf (finiteBetti_abelian A)
          (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
          (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (G.endomorphisms.toAlgHom
                (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 G.b i))).unop.baseChange ℂ)) := by
  letI := (torusCohomology_cupProductOf A).finite
  let S := (abelianVarietyCohomologyOf (finiteBetti_abelian A)
    (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
    (torusCohomology_cupProductOf A)).weight1
  have hPieces : ∀ pq, S.H pq = (quaternionWordHodge w pq).map (e.toLinearMap.baseChange ℂ) :=
    cohomologyHodgePiece_eq_map_marking A e (quaternionWordHodge w) (quaternionWordHodge_conj w)
      (quaternionWordHodge_eq_bot w) hHol
  have hFormMatrix : LinearMap.toMatrix₂
      (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
      (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
      ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ) =
        quaternionFormMatrix :=
    toMatrix₂_baseChange_of_marking quaternionRationalBasis e quaternionRationalForm _ hForm
  have hOperatorMatrix (d : ℍ[ℚ, -3, 0, -1]) : LinearMap.toMatrix
      (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
      (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
      ((abelianEnd0Action A (rho d)).unop.baseChange ℂ) = quaternionOperatorMatrix d := by
    refine toMatrix_baseChange_of_marking quaternionRationalBasis e
      (quaternionLatticeAction d).unop _ fun x => ?_
    have hAction : abelianEnd0Action A (rho d) = markedAction quaternionLatticeAction e d :=
      DFunLike.congr_fun hRho d
    rw [hAction, markedAction_apply]
  have hGroup : g2_hodgeGroup S.H S.isInternal (quaternionRationalBasis.map e) =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
          (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
            (Algebra.TensorProduct.basis ℂ (quaternionRationalBasis.map e))
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i))).unop.baseChange ℂ)) := by
    rw [hodgeGroup_map_basis (quaternionWordHodge w) (quaternionWordHodge_internal w)
      S.H S.isInternal e quaternionRationalBasis hPieces, hw, hFormMatrix]
    simp only [hOperatorMatrix]
  have hBijective : Function.Bijective rho :=
    HodgeLean.Foundations.Program.GeneralTypeIII.typeIII_end0_of_generic_group A pol hDim hpol
      (-1) (by norm_num) rho hAdj (quaternionRationalBasis.map e) hGroup
  exact ⟨{ b := -1
           b_neg := by norm_num
           endomorphisms := AlgEquiv.ofBijective rho hBijective
           dim_eq := hDim
           nondegenerate := hpol
           positive := hPos }, 12, quaternionRationalBasis.map e, hGroup⟩

/-- Unit U5: a word whose Hodge group is the connected PEL group gives the
geometric member. The conclusion is that of `typeIII_generic_member_exists_aux`.
Source: Abdulali, Internat. J. Math. 10 (1999), §2.5 and Example 5.1;
G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX lines 633 and 639. -/
private theorem member_of_quaternionWord (w : List (quaternionDirection × ℝ))
    (hw : g2_hodgeGroup (quaternionWordHodge w) (quaternionWordHodge_internal w)
        quaternionRationalBasis =
      pelGenericGroup quaternionFormMatrix (Set.range fun i : Fin 4 =>
        quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i))) :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        letI := (torusCohomology_cupProductOf A).finite
        ∃ (pol : HQ A 2) (G : TypeIIIPolarizedSixfold A pol)
          (n : ℕ) (basis : Module.Basis (Fin n) ℚ (HQ A 1)),
          g2_hodgeGroup
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.H
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.isInternal basis =
          pelGenericGroup
            (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
              (Algebra.TensorProduct.basis ℂ basis)
              ((polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate).baseChange ℂ))
            (Set.range fun i : Fin 4 =>
              LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
                (Algebra.TensorProduct.basis ℂ basis)
                ((abelianEnd0Action A
                  (G.endomorphisms.toAlgHom
                    (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 G.b i))).unop.baseChange ℂ)) := by
  obtain ⟨hWeight, hRiemann, hStable⟩ := quaternionWordPeriod_data w
  let F := quaternionWordPeriod w
  let L := quaternionSpace ℤ
  let Q := quaternionTraceForm ℤ
  let A := b5_model L F hWeight Q
  letI group : GrpObj A := b5_groupObj L F hWeight Q hRiemann
  letI comm : IsCommMonObj A := b5_commutative_aux L F hWeight Q hRiemann
  letI integral : IsIntegral A.left := b5_integral L F hWeight Q hRiemann
  letI smooth : Smooth A.hom := b5_smooth L F hWeight Q hRiemann
  letI projective : IsProjective A.hom := b5_projective L F hWeight Q hRiemann
  obtain ⟨hpol, e, rho, hDim, hPos, hForm, hHol, hRho, hAdj⟩ :=
    markedQuaternionFibre_of_period F hWeight hRiemann hStable
  rw [quaternionWordPeriod_comap] at hHol
  exact ⟨A, group, comm, integral, smooth, projective, b63g_modelClass L F hWeight Q hRiemann,
    polarizedSixfold_of_markedWord A w hw _ hpol e rho hDim hPos hForm hHol hRho hAdj⟩

/-- Right multiplication by the period quaternion on the first coordinate only. It is a direction
of the family that is not a multiple of the initial complex structure.
Source: Abdulali, Internat. J. Math. 10 (1999), Example 5.1. -/
private noncomputable def quaternionFirstRotation : Module.End ℚ quaternionRationalSpace :=
  (quaternionScalars ℚ).symm.conj
    (LinearMap.mulRight ℚ fun i : Fin 3 => ⟨0, 0, if i = 0 then 1 else 0, 0⟩)

private theorem quaternionScalars_firstRotation (x : quaternionRationalSpace) :
    quaternionScalars ℚ (quaternionFirstRotation x) =
      fun i => quaternionScalars ℚ x i * ⟨0, 0, if i = 0 then 1 else 0, 0⟩ := by
  rw [quaternionFirstRotation, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply]
  rfl

private theorem quaternionFirstRotation_commutes (q : ℍ[ℚ, -3, 0, -1]) :
    quaternionFirstRotation * quaternionLeftAction q =
      quaternionLeftAction q * quaternionFirstRotation := by
  apply LinearMap.ext
  intro x
  apply (quaternionScalars ℚ).injective
  rw [Module.End.mul_apply, Module.End.mul_apply, quaternionScalars_firstRotation,
    quaternionScalars_leftAction, quaternionScalars_leftAction, quaternionScalars_firstRotation]
  funext i
  exact mul_assoc _ _ _

private theorem quaternionFirstRotation_mem : quaternionFirstRotation ∈
    skewCentralizerOfFamily quaternionRationalForm quaternionRationalOperators := by
  refine (mem_skewCentralizerOfFamily _ _ _).2 ⟨fun x y => ?_, fun i => ?_⟩
  · change (quaternionTraceForm ℤ).baseChange ℚ (quaternionFirstRotation x) y +
      (quaternionTraceForm ℤ).baseChange ℚ x (quaternionFirstRotation y) = 0
    rw [quaternionTraceForm_baseChange, quaternionTraceForm_baseChange,
      quaternionScalars_firstRotation, quaternionScalars_firstRotation,
      quaternionTraceForm_apply, quaternionTraceForm_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  · exact quaternionFirstRotation_commutes
      (star (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i))

private theorem smul_baseChange_coefficient {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (S T : Module.End ℚ V) (c : ℂ) (h : c • S.baseChange ℂ = T.baseChange ℂ)
    (v : V) : c * (f (S v) : ℂ) = (f (T v) : ℂ) := by
  have hv := congrArg (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ)
    (congrArg (f.baseChange ℂ) (DFunLike.congr_fun h ((1 : ℂ) ⊗ₜ[ℚ] v)))
  simpa only [LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul,
    TensorProduct.AlgebraTensorModule.rid_tmul, Rat.smul_def, mul_one, smul_eq_mul] using hv

private theorem exists_quaternionCoordinate (i : Fin 3) :
    ∃ f : quaternionRationalSpace →ₗ[ℚ] ℚ, ∀ y, f y = (quaternionScalars ℚ y i).imJ :=
  ⟨(QuaternionAlgebra.imJₗ (-3 : ℚ) 0 (-1)).comp
    ((LinearMap.proj i).comp (quaternionScalars ℚ).toLinearMap), fun y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
        QuaternionAlgebra.imJₗ_apply]⟩

private theorem quaternionUnit_periodOperator (i : Fin 3) :
    (quaternionScalars ℚ ((quaternionPeriodOperator ℤ).baseChange ℚ
      ((quaternionScalars ℚ).symm fun _ => 1)) i).imJ = 1 := by
  simp only [quaternionScalars_periodOperator, LinearEquiv.apply_symm_apply,
    quaternionPeriodOperator_apply, one_mul, quaternionJ, QuaternionAlgebra.re_one]

private theorem quaternionUnit_firstRotation (i : Fin 3) :
    (quaternionScalars ℚ (quaternionFirstRotation
      ((quaternionScalars ℚ).symm fun _ => 1)) i).imJ = if i = 0 then 1 else 0 := by
  simp only [quaternionScalars_firstRotation, LinearEquiv.apply_symm_apply, one_mul]

private theorem quaternionFirstRotation_not_multiple (c : ℂ) :
    c • ((quaternionPeriodOperator ℤ).baseChange ℚ).baseChange ℂ ≠
      quaternionFirstRotation.baseChange ℂ := by
  intro hc
  have hCoordinate (i : Fin 3) : c = ((if i = 0 then 1 else 0 : ℚ) : ℂ) := by
    obtain ⟨f, hf⟩ := exists_quaternionCoordinate i
    have h := smul_baseChange_coefficient f ((quaternionPeriodOperator ℤ).baseChange ℚ)
      quaternionFirstRotation c hc ((quaternionScalars ℚ).symm fun _ => 1)
    rwa [hf, hf, quaternionUnit_periodOperator, quaternionUnit_firstRotation, Rat.cast_one,
      mul_one] at h
  have h₀ := hCoordinate 0
  have h₁ := hCoordinate 1
  rw [if_pos rfl, Rat.cast_one] at h₀
  rw [if_neg (by decide), Rat.cast_zero, h₀] at h₁
  exact one_ne_zero h₁

private theorem complexSpan_line_le {V : Type*} [AddCommGroup V] [Module ℚ V]
    (J : Module.End ℚ V) :
    HodgeLean.Foundations.complexSpan (ℚ ∙ J) ≤ ℂ ∙ J.baseChange ℂ := by
  rw [HodgeLean.Foundations.complexSpan, Submodule.span_le]
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hY
  change (q • J).baseChange ℂ ∈ ℂ ∙ J.baseChange ℂ
  rw [LinearMap.baseChange_smul]
  exact Submodule.smul_of_tower_mem _ q (Submodule.mem_span_singleton_self _)

private theorem quaternionWordHodge_nil :
    quaternionWordHodge [] =
      complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0 := by
  have hWord : (quaternionWord []).val = 1 := by
    simp only [quaternionWord, HodgeLean.Foundations.Library.Lie.expWord, List.map_nil,
      List.prod_nil, Units.val_one]
  have hId : (quaternionMatrixEquiv (quaternionWord [])).toLinearMap = LinearMap.id := by
    apply (LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis).injective
    rw [toMatrix_quaternionMatrixEquiv, LinearMap.toMatrix_id, hWord]
  funext pq
  rw [quaternionWordHodge, hId, Submodule.map_id]

private theorem quaternionEmptyWord_hodgeLie :
    (hodgeLieAlgebra (quaternionWordHodge []) (quaternionWordHodge_internal [])).toSubmodule =
      ℚ ∙ (quaternionPeriodOperator ℤ).baseChange ℚ := by
  haveI : Nontrivial quaternionRationalSpace :=
    ⟨⟨quaternionRationalBasis 0, 0, quaternionRationalBasis.ne_zero 0⟩⟩
  have hEq (K : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] quaternionRationalSpace))
      (hK : DirectSum.IsInternal K)
      (h : K = complexStructureHodge ((quaternionPeriodOperator ℤ).baseChange ℚ) 1 0) :
      (hodgeLieAlgebra K hK).toSubmodule = ℚ ∙ (quaternionPeriodOperator ℤ).baseChange ℚ := by
    subst h
    exact hodgeLieAlgebra_complexStructureHodge quaternionRationalRotation_sq (by decide)
  exact hEq _ _ quaternionWordHodge_nil

/-- Check for unit U5: the hypothesis on the word fails at the empty word. That member keeps the
initial complex structure, so its Hodge Lie algebra is one line, while the PEL group has a second
independent direction.
Source: Abdulali, Internat. J. Math. 10 (1999), §4, p. 673 and Example 5.1. -/
private theorem quaternionEmptyWord_not_generic :
    g2_hodgeGroup (quaternionWordHodge []) (quaternionWordHodge_internal [])
        quaternionRationalBasis ≠
      pelGenericGroup quaternionFormMatrix (Set.range fun i : Fin 4 =>
        quaternionOperatorMatrix (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)) := by
  intro hGroup
  have hMem := quaternionDirection_tangent ⟨quaternionFirstRotation, quaternionFirstRotation_mem⟩
  rw [← hGroup, g2_lie_hodgeGroup, quaternionEmptyWord_hodgeLie] at hMem
  obtain ⟨X, hX, hMatrix⟩ := Submodule.mem_map.mp hMem
  have hXD : X = quaternionFirstRotation.baseChange ℂ :=
    (LinearMap.toMatrix quaternionComplexBasis quaternionComplexBasis).injective hMatrix
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (complexSpan_line_le _ hX)
  exact quaternionFirstRotation_not_multiple c (hc.trans hXD)

/-- Existence of the geometric fibre with the generic group in its own basis.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX lines 632–639;
Abdulali, Internat. J. Math. 10 (1999), §§2.5 and 4 and Example 5.1. -/
theorem typeIII_generic_member_exists_aux :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        letI := (torusCohomology_cupProductOf A).finite
        ∃ (pol : HQ A 2) (G : TypeIIIPolarizedSixfold A pol)
          (n : ℕ) (basis : Module.Basis (Fin n) ℚ (HQ A 1)),
          g2_hodgeGroup
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.H
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.isInternal basis =
          pelGenericGroup
            (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
              (Algebra.TensorProduct.basis ℂ basis)
              ((polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate).baseChange ℂ))
            (Set.range fun i : Fin 4 =>
              LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
                (Algebra.TensorProduct.basis ℂ basis)
                ((abelianEnd0Action A
                  (G.endomorphisms.toAlgHom
                    (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 G.b i))).unop.baseChange ℂ)) := by
  obtain ⟨w, hw⟩ := exists_quaternionWord_generic
  exact member_of_quaternionWord w hw

#print axioms typeIII_generic_member_exists_aux

end HodgeLean.Papers.G34.TypeIIIGenericMemberProofs
