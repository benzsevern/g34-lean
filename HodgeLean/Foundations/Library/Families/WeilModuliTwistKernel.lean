module

public import HodgeLean.Foundations.Library.Families.WeilModuliTwistKernelProofs

/-! # Paired graph coordinates of the common PEL twist kernel

The comparison uses two distinct quadratic characters of equal multiplicity
and the conjugate intertwining induced by the polarization.
-/

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel

/-- The matching-character tensor blocks with vanishing wedge give paired graphs, naturally in the
square-zero coefficient module. Source: G34 v1.5 §2.1 (checked against source) (matching characters
and the mixed wedge calculation). -/
theorem weilTwistCommonKernel_equiv_pairedGraphs
    {W L : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [AddCommGroup L] [Module ℂ L] {sig : ℕ}
    (U : W →ₗ[ℂ] W) (D : L →ₗ[ℂ] L) (κ : L ≃ₗ[ℂ] W) (leftRoot rightRoot : ℂ)
    (hroots : leftRoot ≠ rightRoot)
    (hquad : ∀ w, U (U w) = (leftRoot + rightRoot) • U w - (leftRoot * rightRoot) • w)
    (hleft : Module.finrank ℂ (Module.End.eigenspace U leftRoot) = sig)
    (hright : Module.finrank ℂ (Module.End.eigenspace U rightRoot) = sig)
    (hκ : ∀ v, U (κ v) = (leftRoot + rightRoot) • κ v - κ (D v)) :
    WeilTwistGraphComparison sig U D κ :=
  weilTwistCommonKernel_equiv_pairedGraphs_aux U D κ leftRoot rightRoot hroots hquad hleft hright hκ

#print axioms weilTwistCommonKernel_equiv_pairedGraphs

end HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel
