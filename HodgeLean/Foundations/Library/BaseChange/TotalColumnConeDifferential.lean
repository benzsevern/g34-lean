module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnConeInverse

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CochainComplex
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]

/-- The total differential on an original summand, with its vertical sign. -/
@[reassoc]
theorem totalSummand_d
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [B.HasTotal (ComplexShape.up ℤ)] (a b n : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) :
    B.ιTotal (ComplexShape.up ℤ) a b n hab ≫
      (B.total (ComplexShape.up ℤ)).d n (n + 1) =
    (B.d a (a + 1)).f b ≫ B.ιTotal (ComplexShape.up ℤ) (a + 1) b (n + 1)
      (by change a + b = n at hab; change a + 1 + b = n + 1; omega) +
    a.negOnePow • ((B.X a).d b (b + 1) ≫
      B.ιTotal (ComplexShape.up ℤ) a (b + 1) (n + 1)
        (by change a + b = n at hab; change a + (b + 1) = n + 1; omega)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    B.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl)
      b (n + 1) (by change a + b = n at hab; change a + 1 + b = n + 1; omega),
    B.d₂_eq (ComplexShape.up ℤ) a (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl)
      (n + 1) (by change a + b = n at hab; change a + (b + 1) = n + 1; omega)]
  change (1 : ℤˣ) • _ + _ = _
  rw [one_smul]
  rfl

/-- The source inclusion formula with all three cone degrees specified. -/
@[reassoc]
theorem mappingCone_inl_d_next
    {F G : CochainComplex (ModuleCat.{u} R) ℤ} (f : F ⟶ G) (b : ℤ) :
    (mappingCone.inl f).v (b + 1) b (by omega) ≫ (mappingCone f).d b (b + 1) =
      f.f (b + 1) ≫ (mappingCone.inr f).f (b + 1) -
        F.d (b + 1) (b + 1 + 1) ≫
          (mappingCone.inl f).v (b + 1 + 1) (b + 1) (by omega) :=
  mappingCone.inl_v_d f (b + 1) b (b + 1 + 1) (by omega) (by omega)

/-- Cancel a cone inclusion and projection before fixing the dependent target degree. -/
theorem mappingCone_inl_fst_tail
    {F G : CochainComplex (ModuleCat.{u} R) ℤ} (f : F ⟶ G)
    (b r : ℤ) (hr : b + 1 = r) {Z : ModuleCat.{u} R}
    (g : ∀ j (hj : b + 1 = j), F.X j ⟶ Z) :
    (mappingCone.inl f).v (b + 1) b (by omega) ≫
      (mappingCone.fst f).1.v b r hr ≫ g r hr = g (b + 1) rfl := by
  subst r
  simp only [mappingCone.inl_v_fst_v_assoc]

variable (B D : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)] [D.HasTotal (ComplexShape.up ℤ)] (φ : B ⟶ D)

/-- The signed total/cone comparison respects the actual differentials.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6. -/
theorem totalColumnConeForward_d (n : ℤ) :
    totalColumnConeForward φ n ≫
      (mappingCone (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).d n (n + 1) =
    ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).d n (n + 1) ≫
      totalColumnConeForward φ (n + 1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  have hn : n = a + b := by change a + b = n at hab; omega
  subst n
  simp only [← Category.assoc]
  rw [totalSummand_d]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
    totalColumnConeForward, HomologicalComplex₂.ι_totalDesc,
    HomologicalComplex₂.ι_totalDesc_assoc]
  apply mappingCone.ext_from _ (b + 1) b rfl
  all_goals
    simp [totalColumnConeForwardSummand, columnMappingConeBicomplex,
      columnMappingConeMap, mappingCone.map, Category.assoc,
      Preadditive.comp_add, Preadditive.add_comp,
      Linear.units_smul_comp, Linear.comp_units_smul,
      mappingCone_inl_d_next, mappingCone_inl_d_next_assoc,
      mappingCone.inr_f_d, mappingCone.inr_f_d_assoc,
      totalSummand_d, totalSummand_d_assoc, HomologicalComplex₂.ιTotal_map,
      HomologicalComplex₂.ιTotal_map_assoc,
      Int.negOnePow_succ, smul_add, smul_sub, smul_smul,
      Int.units_mul_self, Preadditive.comp_sub, Preadditive.sub_comp]
  · erw [mappingCone_inl_fst_tail (φ.f a) b _ _ (fun r hr =>
      (φ.f a).f r ≫ D.ιTotal (ComplexShape.up ℤ) a r (a + b + 1)
        (by change a + r = a + b + 1; omega) ≫
      (mappingCone.inr (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).f (a + b + 1))]
    erw [mappingCone_inl_fst_tail (φ.f a) b _ _ (fun r hr =>
      (B.d a (a + 1)).f r ≫ B.ιTotal (ComplexShape.up ℤ) (a + 1) r (a + b + 1 + 1)
        (by change a + 1 + r = a + b + 1 + 1; omega) ≫
      (mappingCone.inl (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).v
        (a + b + 1 + 1) (a + b + 1) (by omega))]
    erw [mappingCone_inl_fst_tail (φ.f a) b _ _ (fun r hr =>
      (B.X a).d r (r + 1) ≫ B.ιTotal (ComplexShape.up ℤ) a (r + 1) (a + b + 1 + 1)
        (by change a + (r + 1) = a + b + 1 + 1; omega) ≫
      (mappingCone.inl (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).v
        (a + b + 1 + 1) (a + b + 1) (by omega))]
    erw [mappingCone_inl_fst_tail (φ.f (a + 1)) b _ _ (fun r hr =>
      B.ιTotal (ComplexShape.up ℤ) (a + 1) r (a + b + 1 + 1)
        (by change a + 1 + r = a + b + 1 + 1; omega) ≫
      (mappingCone.inl (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).v
        (a + b + 1 + 1) (a + b + 1) (by omega))]
    erw [mappingCone_inl_fst_tail (φ.f a) (b + 1) _ _ (fun r hr =>
      B.ιTotal (ComplexShape.up ℤ) a r (a + b + 1 + 1)
        (by change a + r = a + b + 1 + 1; omega) ≫
      (mappingCone.inl (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).v
        (a + b + 1 + 1) (a + b + 1) (by omega))]
    abel

#print axioms totalSummand_d
#print axioms totalColumnConeForward_d
end HodgeLean.Foundations.Library.BaseChange
