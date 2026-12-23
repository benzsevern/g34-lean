module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralKernelPrimitives
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallLocalZero
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallRestrictionZero
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralOpenCochainRestriction

@[expose] public section

/-! Primitives retaining literal integral local vanishing. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A locally zero integral cocycle has a primitive zero along the same covering sieve.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem exists_topOpenLocallyZero_primitive (X : TopCat.{0})
    (S : (Opens.grothendieckTopology X).Cover (⊤ : Opens X)) (n : ℕ)
    (φ : (TopOpenSingularChainComplex ℤ X).linearDualCochainComplex.X n)
    (hlocal : ∀ I : S.Arrow, (singularCochainPresheaf ℤ X n).map I.f.op φ = 0)
    (hclosed : ((TopOpenSingularChainComplex ℤ X).linearDualCochainComplex.sc n).g φ = 0) :
    ∃ ψ : (TopOpenSingularChainComplex ℤ X).linearDualCochainComplex.X
        ((ComplexShape.up ℕ).prev n),
      ((TopOpenSingularChainComplex ℤ X).linearDualCochainComplex.sc n).f ψ = φ ∧
        ∀ I : S.Arrow, (singularCochainPresheaf ℤ X ((ComplexShape.up ℕ).prev n)).map I.f.op ψ = 0 := by
  let A := (SingularChainComplex ℤ X).linearDualCochainComplex
  let B := (TopOpenSingularChainComplex ℤ X).linearDualCochainComplex
  let e := singularCochainComplexIsoTopOpen ℤ X
  let φ' : A.X n := e.inv.f n φ
  have heφ : e.hom.f n φ' = φ := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.inv_hom_id n) φ
    simpa only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      HomologicalComplex.id_f, ConcreteCategory.id_apply, φ'] using h
  have hsmall : (smallCochainRestriction X (coveringSieveOpenFamily X S)).f n φ' = 0 := by
    apply smallRestriction_zero_of_member_zero
    intro I
    exact (openCochainRestriction X I.f n φ').symm.trans
      ((congrArg ((singularCochainPresheaf ℤ X n).map I.f.op) heφ).trans (hlocal I))
  have hd : (A.sc n).g φ' = 0 := by
    have h := ConcreteCategory.congr_hom (e.inv.comm n ((ComplexShape.up ℕ).next n)) φ
    calc
      _ = e.inv.f ((ComplexShape.up ℕ).next n) ((B.sc n).g φ) := h
      _ = 0 := by rw [hclosed, map_zero]
  obtain ⟨ψ, hψ, hzψ⟩ := exists_kernel_primitive
    (smallCochainRestriction X (coveringSieveOpenFamily X S))
    (smallCochainKernel_acyclic X (coveringSieveOpenFamily X S)
      (coveringSieveOpenFamily_isOpen X S) (coveringSieveOpenFamily_iUnion X S)) n φ' hsmall hd
  refine ⟨e.hom.f ((ComplexShape.up ℕ).prev n) ψ, ?_, ?_⟩
  · calc
      _ = e.hom.f n ((A.sc n).f ψ) :=
        ConcreteCategory.congr_hom (e.hom.comm ((ComplexShape.up ℕ).prev n) n) ψ
      _ = φ := (congrArg (e.hom.f n) hψ).trans heφ
  · intro I
    rw [openCochainRestriction]
    exact member_zero_of_smallRestriction_zero X (coveringSieveOpenFamily X S)
      ((ComplexShape.up ℕ).prev n) ψ hzψ I

#print axioms exists_topOpenLocallyZero_primitive
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
