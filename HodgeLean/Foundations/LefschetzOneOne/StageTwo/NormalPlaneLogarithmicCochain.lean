module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalTriangleLogarithmicBoundary
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.StandardNormalBoundaryCycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneCochain

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The punctured real normal plane as an actual open, with its retained coordinate order.
Source: HodgeConjecture puncturedPair and standardComplexRealPairIso. -/
def normalPlanePuncturedOpen : Opens (TopCat.of (Fin 2 → ℝ)) :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The complex normal coordinate on the actual punctured real normal plane.
Source: HodgeConjecture standardComplexRealPairIso, consecutive real and imaginary coordinates. -/
def normalPlaneCoordinate : C(normalPlanePuncturedOpen, {z : ℂ // z ≠ 0}) where
  toFun t := ⟨(t.val 0 : ℂ) + (t.val 1 : ℂ) * Complex.I, by
    intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.zero_re, Complex.add_im, Complex.mul_im, mul_one, Complex.zero_im,
      zero_add] at h0 h1
    apply t.property
    change t.val = 0
    ext j
    fin_cases j <;> assumption⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)).mul
        continuous_const)

/-- The actual raw logarithmic cochain evaluates to one on the retained punctured normal boundary chain.
Source: Voisin I, Theorem 11.31; normalTriangle_logarithmic_boundary. -/
theorem normalPlane_logarithmic_cochain_boundary :
    logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ)) normalPlanePuncturedOpen
      normalPlaneCoordinate ((standardNormalBoundaryChain ℚ 1).hom 1) = 1 := by
  let f : Module.Dual ℚ (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).left.X 1) :=
    logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ)) normalPlanePuncturedOpen
    normalPlaneCoordinate
  have h (i : Fin 3) : f ((standardSubspaceFaceChain ℚ 1 i).hom 1) =
      logarithmicSimplexValue (normalTriangleFace i) (ContinuousMap.id _) := by
    have he := logarithmicRawOneCochain_eval (TopCat.of (Fin 2 → ℝ))
      normalPlanePuncturedOpen normalPlaneCoordinate (standardFaceSimplex 1 i)
    exact he
  change f ((standardNormalBoundaryChain ℚ 1).hom 1) = 1
  have hb : standardNormalBoundaryChain ℚ 1 =
      standardSubspaceFaceChain ℚ 1 0 - standardSubspaceFaceChain ℚ 1 1 +
        standardSubspaceFaceChain ℚ 1 2 := by
    change (∑ i : Fin 3, (-1 : ℤ) ^ i.val • standardSubspaceFaceChain ℚ 1 i) = _
    rw [Fin.sum_univ_three]
    simp [sub_eq_add_neg]
  rw [hb]
  simp only [ModuleCat.hom_add, ModuleCat.hom_sub, LinearMap.add_apply,
    LinearMap.sub_apply, map_add, map_sub]
  rw [h 0, h 1, h 2]
  exact normalTriangle_logarithmic_boundary

#print axioms normalPlane_logarithmic_cochain_boundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
