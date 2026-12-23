module

public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs
public import HodgeLean.Foundations.Library.Families.RelativeProductMarkingBase
import HodgeLean.Foundations.Library.Families.RelativeChernInputs
import HodgeLean.Foundations.Library.ChernWhitney.LineChernEvaluatedFrameCoreProofs
import HodgeLean.Foundations.Library.ChernWhitney.LineChernFamily
import Mathlib.Topology.Instances.Matrix

/-! # Proof targets for continuity in an integral product marking -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations (isZLattice_complexExponentialLattice)
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear)
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

private theorem continuous_markedBasis_repr {U V : Type}
    [TopologicalSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (b₀ : U) (basis : U → Module.Basis (Fin n) ℝ V)
    (hbasis : ∀ j, Continuous (fun b ↦ basis b j))
    (f : U → V) (hf : Continuous f) :
    Continuous (fun b ↦ (basis b).equivFun (f b)) := by
  let M (b : U) : Matrix (Fin n) (Fin n) ℝ := (basis b₀).toMatrix (basis b)
  have hM : Continuous M := continuous_pi fun i ↦ continuous_pi fun j ↦
    ((basis b₀).coord i).continuous_of_finiteDimensional.comp (hbasis j)
  have hdet (b : U) : (M b).det ≠ 0 := by
    have hm : M b * (basis b).toMatrix (basis b₀) = 1 :=
      ((basis b₀).toMatrix_mul_toMatrix (basis b) (basis b₀)).trans (basis b₀).toMatrix_self
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact left_ne_zero_of_mul_eq_one hd
  have hinv : Continuous (fun b ↦ (M b)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    apply (continuousAt_matrix_inv _ ?_).comp hM.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet b)
  have hf' : Continuous (fun b ↦ (basis b₀).equivFun (f b)) :=
    (basis b₀).equivFun.toLinearMap.continuous_of_finiteDimensional.comp hf
  have hc : Continuous (fun b ↦ ((M b)⁻¹).mulVec ((basis b₀).equivFun (f b))) := by
    unfold Matrix.mulVec dotProduct
    exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hinv)).mul
        ((continuous_apply j).comp hf')
  refine hc.congr (fun b ↦ ?_)
  change ((M b)⁻¹).mulVec ((basis b₀).repr (f b)) = (basis b).repr (f b)
  have hrepr := (basis b).toMatrix_mulVec_repr (basis b₀) (f b)
  calc
    _ = ((M b)⁻¹).mulVec ((M b).mulVec ((basis b).repr (f b))) :=
      congrArg (fun w : Fin n → ℝ ↦ ((M b)⁻¹).mulVec w) hrepr.symm
    _ = _ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet b)),
        Matrix.one_mulVec]

/-- A continuous real basis of marked periods in a fixed complex frame gives continuous
real coefficients for the imaginary multiple of any continuously framed period.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Proposition 1.1.2,
and `Module.Basis.toMatrix_mulVec_repr`. -/
private theorem exists_imaginaryCoefficients_of_continuousBasis {U V : Type}
    [TopologicalSpace U] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (b₀ : U) (basis : U → Module.Basis (Fin n) ℝ V)
    (hbasis : ∀ j, Continuous (fun b ↦ basis b j)) (f : U → V) (hf : Continuous f) :
    ∃ a : Fin n → U → ℝ, (∀ j, Continuous (a j)) ∧
      ∀ b, Complex.I • f b = ∑ j, (a j b : ℂ) • basis b j := by
  let g (b : U) : V := Complex.I • f b
  have hg : Continuous g := continuous_const.smul hf
  have hrepr := continuous_markedBasis_repr b₀ basis hbasis g hg
  refine ⟨fun j b ↦ (basis b).repr (g b) j, fun j ↦ (continuous_apply j).comp hrepr, ?_⟩
  intro b
  simpa only [Complex.coe_smul] using ((basis b).sum_repr (g b)).symm

/-- Continuous framed periods give the required imaginary-period coefficients in the marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Proposition 1.1.2. -/
theorem exists_markedImaginaryPeriodCoefficients_of_continuousPeriods
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) (v : abelianPeriodLattice X)
    (U : TopologicalSpace.Opens B) (b₀ : U) (r : ℕ) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∀ (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ]
      (Fin (TopologicalSpace.dim (b1_complexFiber A (q b)).total.left) → ℂ)),
    let period (b : U) (w : abelianPeriodLattice X) := (mark.lattice b w).val
    (∀ w, Continuous (fun b : U ↦ (frame b).symm (period b w))) →
    ∃ (n : ℕ) (p : Fin n → abelianPeriodLattice X) (a : Fin n → U → ℝ),
      (∀ j, Continuous (a j)) ∧
        ∀ b : U, Complex.I • period b v = ∑ j, (a j b : ℂ) • period b (p j) := by
  intro frame period hperiod
  letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
  letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
    fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
  let p := abelianLatticeBasis X
  let basis (b : U) : Module.Basis (Fin (2 * TopologicalSpace.dim X.left)) ℝ (Fin r → ℂ) := by
    let Y := (b1_complexFiber A (q b)).total
    letI : IsCommMonObj Y := (b1_complexFiber A (q b)).commutative
    letI : IsZLattice ℝ (abelianPeriodLattice Y) :=
      isZLattice_complexExponentialLattice Y (TopologicalSpace.dim Y.left)
    exact ((p.map (mark.lattice b).toIntLinearEquiv).ofZLatticeBasis ℝ
      (abelianPeriodLattice Y)).map ((frame b).symm.restrictScalars ℝ)
  have hbasis (j) (b : U) : basis b j = (frame b).symm (period b (p j)) := by
    dsimp only [basis]
    rw [Module.Basis.map_apply, Module.Basis.ofZLatticeBasis_apply, Module.Basis.map_apply] <;> rfl
  obtain ⟨a, ha, he⟩ := exists_imaginaryCoefficients_of_continuousBasis b₀ basis
    (fun j ↦ (hperiod (p j)).congr (fun b ↦ (hbasis j b).symm)) _ (hperiod v)
  refine ⟨_, p, a, ha, fun b ↦ ?_⟩
  have he' := congrArg (frame b) (he b)
  simpa only [map_smul, map_sum, hbasis, LinearEquiv.apply_symm_apply] using he'

#print axioms exists_markedImaginaryPeriodCoefficients_of_continuousPeriods

open HodgeLean.Foundations.Library.ChernWhitney in
theorem isLocallyConstant_markedFibreChernClass_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) :
    IsLocallyConstant (fun b ↦
      sheafPullbackLinear (TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩) 2
        (fibreChernClass A L (q b) (hP b))) := by
  have : CompactSpace (ComplexPoint X) := Foundations.compactSpace_complexPoint_of_projective X
  have : T2Space (ComplexPoint X) := Foundations.Analytic.f4_t2Space X
  let Z : Over (Spec ↧ℂ) := Over.mk (A.total.hom ≫ M.hom)
  let c := L.frameCover.cocycle
  -- The marked fibre inclusions, jointly in the parameter and the reference point.
  let a (p : B × ComplexPoint X) : ComplexPoint Z :=
    relTorus_fibreIncl M A (q p.1) (mark.fibre p.1 p.2)
  have ha : Continuous a := by
    have h : a = fun p ↦ (mark.product p).1.2 :=
      funext fun p ↦ (congrArg Prod.snd (mark.on_fibre p.1 p.2)).symm
    rw [h]
    exact continuous_snd.comp (continuous_subtype_val.comp mark.product.continuous)
  let aB (b : B) : C(ComplexPoint X, ComplexPoint Z) :=
    ⟨fun y ↦ a (b, y), ha.comp (continuous_const.prodMk continuous_id)⟩
  choose core hbase hcoord using fun b ↦
    LineChernEvaluatedFrameCoreProofs.exists_evaluatedFrameCore c (aB b)
  have hcompare (b : B) :=
    markedSlice_lineFirstChern_eq_fibreChernClass M A q L hP X mark b
      (core b) (hbase b) (fun i j y _ _ ↦ hcoord b i j y)
  have hlocal : IsLocallyConstant (fun b ↦ lineFirstChern (lineOfCore (core b))) := by
    refine isLocallyConstant_lineFirstChern_of_continuousCores core (fun i ↦ ?_)
      (fun i j ↦ ?_)
    · have hset : {p : B × ComplexPoint X | p.2 ∈ (core p.1).baseSet i} =
          a ⁻¹' Point.overOpen (c.opens i) := by
        ext p
        rw [Set.mem_setOf_eq, hbase p.1 i]
        rfl
      rw [hset]
      exact (Point.isOpen_overOpen (c.opens i)).preimage ha
    · let U : Z.left.Opens := c.opens i ⊓ c.opens j
      let s : Γ(A.total.left, U) := c.value i j U inf_le_left inf_le_right
      have he : ContinuousOn (Point.evaluate (X := Z) U s) (Point.overOpen (X := Z) U) :=
        (continuousOn_open_iff (Point.isOpen_overOpen (X := Z) U)).2
          (Point.isOpen_overOpen_inter_preimage (X := Z) U s)
      have hmaps : Set.MapsTo a
          {p : B × ComplexPoint X | p.2 ∈ (core p.1).baseSet i ∩ (core p.1).baseSet j}
          (Point.overOpen U) := by
        intro p hp
        rw [Set.mem_setOf_eq, hbase p.1 i, hbase p.1 j] at hp
        exact hp
      refine ((he.comp ha.continuousOn hmaps).smul
        (continuousOn_const (c := ContinuousLinearMap.id ℂ (Fin 1 → ℂ)))).congr ?_
      intro p _
      exact hcoord p.1 i j p.2
  simpa only [Function.comp_def, hcompare, LinearEquiv.symm_apply_apply]
    using hlocal.comp (cupComparison X 2).symm

theorem exists_markedImaginaryPeriodCoefficients_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) (v : abelianPeriodLattice X) (b₀ : B) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    let period (b : B) (w : abelianPeriodLattice X) := (mark.lattice b w).val
    ∃ (U : TopologicalSpace.Opens B), b₀ ∈ U ∧
      ∃ (n : ℕ) (p : Fin n → abelianPeriodLattice X) (a : Fin n → U → ℝ),
        (∀ j, Continuous (a j)) ∧
          ∀ b : U, Complex.I • period b v = ∑ j, (a j b : ℂ) • period b (p j) := by
  obtain ⟨U, hb₀, r, frame, hperiod⟩ :=
    exists_continuous_markedPeriodFrames M A q hP X mark b₀
  exact ⟨U, hb₀, exists_markedImaginaryPeriodCoefficients_of_continuousPeriods
    M A q hP X mark v U ⟨b₀, hb₀⟩ r frame hperiod⟩

#print axioms isLocallyConstant_markedFibreChernClass_aux
#print axioms exists_markedImaginaryPeriodCoefficients_aux

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
