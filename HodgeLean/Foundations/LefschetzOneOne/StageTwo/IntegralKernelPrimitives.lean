module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallCochainKernel
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralGlobalComparison

@[expose] public section

/-! Concrete primitives in acyclic integral cochain kernels. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A cocycle in an acyclic kernel has a primitive in the same kernel.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem exists_kernel_primitive {F G : CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (q : F ⟶ G) (hq : (kernel q).Acyclic) (n : ℕ) (φ : F.X n)
    (hφq : q.f n φ = 0) (hφd : (F.sc n).g φ = 0) :
    ∃ ψ : F.X ((ComplexShape.up ℕ).prev n),
      (F.sc n).f ψ = φ ∧ q.f ((ComplexShape.up ℕ).prev n) ψ = 0 := by
  let K := kernel q
  let ev := HomologicalComplex.eval (ModuleCat ℤ) (.up ℕ) n
  letI : Module ℤ (q.f n).hom.ker := (q.f n).hom.ker.module
  let E : K.X n ≅ ModuleCat.of ℤ (q.f n).hom.ker :=
    asIso (kernelComparison q ev) ≪≫ ModuleCat.kernelIsoKer (q.f n)
  let z : K.X n := E.inv ⟨φ, hφq⟩
  have hzmap : (kernel.ι q).f n z = φ := by
    have hc := ConcreteCategory.congr_hom (kernelComparison_comp_ι q ev) z
    have hk := ModuleCat.kernelIsoKer_hom_ker_subtype_apply
      (q.f n) ((kernelComparison q ev) z)
    have hE : E.hom z = (⟨φ, hφq⟩ : (q.f n).hom.ker) := by simp [z]
    calc
      _ = kernel.ι (ev.map q) ((kernelComparison q ev) z) := hc.symm
      _ = ((ModuleCat.kernelIsoKer (q.f n)).hom ((kernelComparison q ev) z)).val := hk.symm
      _ = φ := congrArg Subtype.val hE
  have hz : (K.sc n).g z = 0 := by
    apply (ModuleCat.mono_iff_injective
      ((kernel.ι q).f ((ComplexShape.up ℕ).next n))).mp inferInstance
    rw [map_zero]
    change (K.d n ((ComplexShape.up ℕ).next n) ≫
      (kernel.ι q).f ((ComplexShape.up ℕ).next n)) z = 0
    rw [← (kernel.ι q).comm]
    change (F.sc n).g ((kernel.ι q).f n z) = 0
    rw [hzmap]
    exact hφd
  obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff (K.sc n)).mp (hq n) z hz
  refine ⟨(kernel.ι q).f ((ComplexShape.up ℕ).prev n) p, ?_, ?_⟩
  · calc
      _ = (kernel.ι q).f n ((K.sc n).f p) := by
        exact ConcreteCategory.congr_hom
          ((kernel.ι q).comm ((ComplexShape.up ℕ).prev n) n) p
      _ = φ := by rw [hp, hzmap]
  · exact ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (kernel.condition q) ((ComplexShape.up ℕ).prev n)) p

#print axioms exists_kernel_primitive
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
