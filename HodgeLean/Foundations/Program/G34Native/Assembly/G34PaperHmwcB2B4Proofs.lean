module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointed
import HodgeLean.Foundations.Library.Families.FlatLineCoordinates
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4SplitSteps

/-! # Proofs for the cubic pairing and normalized sign detection -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB2B4Proofs

open BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

theorem graphLine_trivial_of_chern_zero_and_signs_aux (m : B) :
    let X := ((F).univ m).X
    ∀ (L : Line X.left)
      (N : NormalizedInversion L ι[X].left η[X].left),
      rationalChernClass X
        (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0 →
      GraphSignValues m L N (fun _ : Λ ↦ (1 : ℂ)) →
      Nonempty (L.module ≅ unit X.left) := by
  exact G34PaperHmwcB4SplitSteps.graphLine_trivial_of_chern_zero_and_signs m

private theorem exists_cubicFactor_log
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q) :
    ∃ f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      (∀ j z, b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q j z ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I * f j z)) ∧
      (∀ j, Continuous (f j)) ∧
      ∀ j k, f k (b5_lattice (Fin u.rank → ℤ) u.filtration j) + f j 0 -
        f j (b5_lattice (Fin u.rank → ℤ) u.filtration k) - f k 0 = -(3 * (Q j k : ℂ)) := by
  let period := b5_lattice (Fin u.rank → ℤ) u.filtration
  let H (j : Fin u.rank → ℤ) : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] ℂ :=
    { toFun := b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q (period j)
      map_add' := b5_H_add_right _ _ _ _ _
      map_smul' := by
        intro c z
        simp only [b5_H, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hH (j : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      H j z = b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q (period j) z := rfl
  let f (j : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) : ℂ :=
    (b5_refinement (Fin u.rank → ℤ) Q j : ℂ) / 2 +
      (H j z + H j (period j) / 2) * (-Complex.I / 2)
  have cancel (w : ℂ) : 2 * Complex.I * (w * (-Complex.I / 2)) = w := by
    calc
      _ = -(Complex.I * Complex.I) * w := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨fun j z ↦ 3 * f j z, ?_, ?_, ?_⟩
  · intro j z
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * f j z =
        (Real.pi : ℂ) * (b5_refinement (Fin u.rank → ℤ) Q j : ℂ) * Complex.I +
          ((Real.pi : ℂ) * H j z + ((Real.pi : ℂ) / 2) * H j (period j)) := by
      dsimp only [f]
      calc
        _ = (Real.pi : ℂ) * (b5_refinement (Fin u.rank → ℤ) Q j : ℂ) * Complex.I +
            (Real.pi : ℂ) * (2 * Complex.I * ((H j z + H j (period j) / 2) *
              (-Complex.I / 2))) := by ring
        _ = _ := by rw [cancel]; ring
    calc
      _ = Complex.exp (2 * Real.pi * Complex.I * f j z) ^ 3 := by
        rw [hexp, Complex.exp_add, b5_factor, b5_chi, Circle.coe_exp, Complex.ofReal_mul,
          Complex.ofReal_intCast, hH, hH]
      _ = _ := by
        rw [← Complex.exp_nat_mul _ 3]
        congr 1
        change (3 : ℂ) * (2 * Real.pi * Complex.I * f j z) =
          2 * Real.pi * Complex.I * (3 * f j z)
        ring
  · intro j
    change Continuous (fun z ↦ 3 * f j z)
    have hcont : Continuous (fun z ↦ H j z) := (H j).toContinuousLinearMap.continuous
    exact (continuous_const.add ((hcont.add continuous_const).mul continuous_const)).const_mul _
  · intro j k
    have hstar : H k (period j) = star (H j (period k)) :=
      (b5_hermitian _ u.filtration u.weightOne Q hQ (period k) (period j)).symm
    have him : (H j (period k)).im = (Q j k : ℝ) :=
      b5_imaginary_lattice _ u.filtration u.weightOne Q hQ j k
    have hdiff : H k (period j) - H j (period k) =
        -((2 * (Q j k : ℝ) : ℝ) : ℂ) * Complex.I := by
      calc
        _ = -(H j (period k) - star (H j (period k))) := by rw [hstar, neg_sub]
        _ = _ := by
          change -(H j (period k) - (starRingEnd ℂ) (H j (period k))) = _
          rw [Complex.sub_conj, him, neg_mul]
    calc
      _ = 3 * ((H k (period j) - H j (period k)) * (-Complex.I / 2)) := by
        dsimp only [f]
        simp only [map_zero]
        ring
      _ = _ := by
        rw [hdiff, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
        linear_combination (3 * (Q j k : ℂ)) * Complex.I_mul_I

theorem chernPairing_of_cubicFactorCoordinates_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ (l : abelianPeriodLattice X) (r : ℝ),
      u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) =
        abelianLatticeLoop X l (r : UnitAddCircle))
    (hfactor : HasFactorCoordinates X L.module u Q 3 0)
    (l v : abelianPeriodLattice X) :
    bh4_periodPair X l v
        (rationalChernClass X
          (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)))) =
      3 * (Q (ν l) (ν v) : ℚ) := by
  haveI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  obtain ⟨c, hcover, hperiod⟩ :=
    FLTComplexAdaptersPointed.exists_pointedCoverEquiv_of_latticeLoops X u ν hloop
  have hmem (j : Fin u.rank → ℤ) :
      c (b5_lattice (Fin u.rank → ℤ) u.filtration j) ∈ abelianPeriodLattice X := by
    rw [← ν.apply_symm_apply j, hperiod]
    exact (ν.symm j).property
  have hmarked (p : abelianPeriodLattice X) :
      (⟨c (b5_lattice (Fin u.rank → ℤ) u.filtration (ν p)), hmem (ν p)⟩ :
        abelianPeriodLattice X) = p :=
    Subtype.ext (hperiod p)
  let e (j : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :=
    b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q j z ^ 3
  have coords : HasCocycleCoordinates X L.module u e :=
    { sections := hfactor.sections, restrict := hfactor.restrict, smul := hfactor.smul }
  have he (j : Fin u.rank → ℤ) : Differentiable ℂ (e j) :=
    (b5_factor_holomorphic _ u.filtration u.weightOne Q hQ j).pow 3
  obtain ⟨f, hlog, hf, halt⟩ := exists_cubicFactor_log u Q hQ
  have hchern := FlatLineCoordinates.logAlternation_eq_neg_integralChernPeriod X L u c 0
    (fun z ↦ by rw [add_zero]; exact hcover z) hmem he coords f hlog hf (ν l) (ν v)
  rw [hmarked l, hmarked v, halt] at hchern
  exact_mod_cast (neg_inj.mp hchern).symm

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB2B4Proofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB2B4Proofs.graphLine_trivial_of_chern_zero_and_signs_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB2B4Proofs.chernPairing_of_cubicFactorCoordinates_aux
