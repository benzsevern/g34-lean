module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnConeComponents

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CochainComplex
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  {B D : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  [B.HasTotal (ComplexShape.up ℤ)] [D.HasTotal (ComplexShape.up ℤ)] (φ : B ⟶ D)

/-- The signed forward and inverse comparisons recover the original total column cone. -/
theorem totalColumnConeForward_inverse (n : ℤ) :
    totalColumnConeForward φ n ≫ totalColumnConeInverse φ n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  have hb : b = n - a := by change a + b = n at hab; omega
  subst b
  simp only [totalColumnConeForward, HomologicalComplex₂.ι_totalDesc_assoc,
    totalColumnConeForwardSummand, totalColumnConeInverse,
    Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
    mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
    Limits.comp_zero, Limits.zero_comp, smul_zero, zero_add, add_zero,
    totalColumnConeSourceInverse, totalColumnConeTargetInverse,
    HomologicalComplex₂.ι_totalDesc, HomologicalComplex₂.ι_totalDesc_assoc,
    smul_smul, Int.units_mul_self, one_smul, Category.comp_id]
  have h := congrArg
    (fun f : (mappingCone (φ.f a)).X (n - a) ⟶ (mappingCone (φ.f a)).X (n - a) =>
      f ≫ (columnMappingConeBicomplex φ).ιTotal (ComplexShape.up ℤ) a (n - a) n hab)
    (mappingCone.id_X (φ.f a) (n - a) (n + 1 - a) (by omega))
  simpa only [Preadditive.add_comp, Category.assoc, Category.id_comp] using h

/-- The signed inverse and forward comparisons recover the original cone of the total map. -/
theorem totalColumnConeInverse_forward (n : ℤ) :
    totalColumnConeInverse φ n ≫ totalColumnConeForward φ n = 𝟙 _ := by
  apply mappingCone.ext_from _ (n + 1) n rfl
  · simp only [totalColumnConeInverse, Preadditive.comp_add, Category.assoc,
      mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
      Limits.zero_comp, add_zero]
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    have hb : b = n + 1 - a := by change a + b = n + 1 at hab; omega
    subst b
    simp [totalColumnConeSourceInverse, totalColumnConeForward,
      totalColumnConeForwardSummand, Category.assoc, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul, Int.units_mul_self]
  · simp only [totalColumnConeInverse, Preadditive.comp_add, Category.assoc,
      mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      Limits.zero_comp, zero_add]
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    simp [totalColumnConeTargetInverse, totalColumnConeForward,
      totalColumnConeForwardSummand, Category.assoc, Linear.units_smul_comp,
      Linear.comp_units_smul]

/-- The actual signed isomorphism in each total degree.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6. -/
def totalColumnConeXIso (n : ℤ) :
    ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).X n ≅
      (mappingCone (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).X n where
  hom := totalColumnConeForward φ n
  inv := totalColumnConeInverse φ n
  hom_inv_id := totalColumnConeForward_inverse φ n
  inv_hom_id := totalColumnConeInverse_forward φ n

#print axioms totalColumnConeForward_inverse
#print axioms totalColumnConeInverse_forward
#print axioms totalColumnConeXIso
end HodgeLean.Foundations.Library.BaseChange
