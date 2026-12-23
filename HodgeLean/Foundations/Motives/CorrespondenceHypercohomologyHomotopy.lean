module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Homotopic actual maps induce the same additive hypercohomology map. -/
theorem hypercohomologyMap_eq_of_homotopy (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (AnalyticAdditiveSheaf X) ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) (n : ℤ) :
    hypercohomologyMap X f n = hypercohomologyMap X g n := by
  letI := HasDerivedCategory.standard (AnalyticAdditiveSheaf X)
  apply AddMonoidHom.ext
  intro α
  apply (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q).injective
  change (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q)
    (α.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) 0 rfl f)
      (zero_add n)) =
    (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q)
      (α.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) 0 rfl g)
        (zero_add n))
  simp only [Localization.SmallShiftedHom.equiv_comp,
    Localization.SmallShiftedHom.equiv_mk₀, ShiftedHom.map,
    DerivedCategory.Q_map_eq_of_homotopy (AnalyticAdditiveSheaf X) h]

end HodgeLean.Foundations.Motives
