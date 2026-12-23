module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantSingleNormalization

@[expose] public section

/-! # Normalizing localized shifted morphisms by actual isomorphisms
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Source and target isomorphisms normalize localized shifted morphisms by literal derived composition. -/
theorem localizedIso_normalization (X : Over (Spec ↧ℂ))
    {A B C D : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (i : A ≅ B) (j : C ≅ D) (n : ℤ)
    (α : Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X) A C n) :
    Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (((Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X)
        (0 : ℤ) rfl i.hom ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)).comp
          α (add_zero n)).comp
        (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl j.hom)
          (zero_add n)) =
      DerivedCategory.Q.map i.inv ≫
        Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q α ≫
          (DerivedCategory.Q.map j.hom)⟦n⟧' := by
  have hqi : analyticQuasiIsomorphisms X i.hom :=
    (HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance
  have hm : DerivedCategory.Q.map i.hom ≫ DerivedCategory.Q.map i.inv = 𝟙 _ :=
    (DerivedCategory.Q.map_comp i.hom i.inv).symm.trans
      ((congrArg DerivedCategory.Q.map i.hom_inv_id).trans (DerivedCategory.Q.map_id _))
  have hi : (Localization.isoOfHom DerivedCategory.Q (analyticQuasiIsomorphisms X) i.hom hqi).inv =
      DerivedCategory.Q.map i.inv := by
    apply (cancel_epi (DerivedCategory.Q.map i.hom)).mp
    exact (Localization.isoOfHom DerivedCategory.Q (analyticQuasiIsomorphisms X) i.hom hqi).hom_inv_id.trans hm.symm
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_comp,
    Localization.SmallShiftedHom.equiv_mk₀Inv, Localization.SmallShiftedHom.equiv_mk₀,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, hi, Category.assoc]

end HodgeLean.Foundations.Motives
