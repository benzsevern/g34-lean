module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralLocallyZeroPrimitives
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralKernelElements
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralRawDifferential

@[expose] public section

/-! Acyclicity of integral cochains killed by first-plus sheafification. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Integral cochains killed by first-plus sheafification form an acyclic complex.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem topOpenPlusKernel_acyclic (X : TopCat.{0}) :
    (kernel (topOpenToGlobalSingularCochainPlusComplex ℤ X)).Acyclic := by
  let C := globalRawSingularCochainComplex ℤ X
  let f := topOpenToGlobalSingularCochainPlusComplex ℤ X
  let K := kernel f
  intro n
  rw [K.exactAt_iff, ShortComplex.ab_exact_iff]
  intro z hz
  let φ : OpenCochains ℤ X (op ⊤) n := (kernel.ι f).f n z
  have hφplus : f.f n φ = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kernel.condition f) n) z
  obtain ⟨S, hφlocal⟩ := (singularCochain_toPlus_eq_zero_iff ℤ X ⊤ n φ).mp hφplus
  have hφclosed : ((TopOpenSingularChainComplex ℤ X).linearDualCochainComplex.sc n).g φ = 0 := by
    calc
      _ = C.d n ((ComplexShape.up ℕ).next n) φ :=
        (rawDifferential_apply X n ((ComplexShape.up ℕ).next n) φ).symm
      _ = (kernel.ι f).f ((ComplexShape.up ℕ).next n) ((K.sc n).g z) :=
        ConcreteCategory.congr_hom ((kernel.ι f).comm n ((ComplexShape.up ℕ).next n)) z
      _ = 0 := by rw [hz, map_zero]
  obtain ⟨ψ, hψ, hψlocal⟩ := exists_topOpenLocallyZero_primitive X S n φ hφlocal hφclosed
  have hψplus : f.f ((ComplexShape.up ℕ).prev n) ψ = 0 :=
    (singularCochain_toPlus_eq_zero_iff ℤ X ⊤ ((ComplexShape.up ℕ).prev n) ψ).mpr ⟨S, hψlocal⟩
  let p := kernelElement f ((ComplexShape.up ℕ).prev n) ψ hψplus
  have hp : (kernel.ι f).f ((ComplexShape.up ℕ).prev n) p = ψ :=
    kernelElement_map f ((ComplexShape.up ℕ).prev n) ψ hψplus
  refine ⟨p, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective ((kernel.ι f).f n)).mp inferInstance
  calc
    _ = C.d ((ComplexShape.up ℕ).prev n) n
        ((kernel.ι f).f ((ComplexShape.up ℕ).prev n) p) :=
      (ConcreteCategory.congr_hom ((kernel.ι f).comm ((ComplexShape.up ℕ).prev n) n) p).symm
    _ = C.d ((ComplexShape.up ℕ).prev n) n ψ := congrArg _ hp
    _ = (topOpenForgottenSingularCochainComplex ℤ X).d ((ComplexShape.up ℕ).prev n) n ψ :=
      rawDifferential_apply X ((ComplexShape.up ℕ).prev n) n ψ
    _ = φ := hψ
    _ = (kernel.ι f).f n z := rfl

#print axioms topOpenPlusKernel_acyclic
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
