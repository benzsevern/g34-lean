module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnProjection

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)]

/-- On the leading column the total differential is the signed vertical
one; higher columns do not contribute to its projection.
Source: Weibel, An Introduction to Homological Algebra, §5.6, column filtration. -/
theorem totalColumnProjection_d_summand (n p a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) (hpa : p ≤ a) :
    B.ιTotal (ComplexShape.up ℤ) a b n hab ≫
      (B.total (ComplexShape.up ℤ)).d n (n + 1) ≫ totalColumnProjection B (n + 1) p =
    B.ιTotal (ComplexShape.up ℤ) a b n hab ≫ totalColumnProjection B n p ≫
      (p.negOnePow • (B.X p).d (n - p) (n + 1 - p)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.add_comp,
    Preadditive.comp_add, HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
  have hh : (ComplexShape.up ℤ).Rel a (a + 1) := rfl
  have hv : (ComplexShape.up ℤ).Rel b (n + 1 - a) := by
    change a + b = n at hab
    change b + 1 = n + 1 - a
    omega
  have hhn : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a + 1, b) = n + 1 := by
    change a + b = n at hab
    change a + 1 + b = n + 1
    omega
  have hvn : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, n + 1 - a) = n + 1 := by
    change a + (n + 1 - a) = n + 1
    omega
  rw [B.d₁_eq (ComplexShape.up ℤ) hh b (n + 1) hhn,
    B.d₂_eq (ComplexShape.up ℤ) a hv (n + 1) hvn]
  rw [Linear.units_smul_comp, Linear.units_smul_comp]
  simp only [Category.assoc]
  rw [totalColumnProjection_other B (n + 1) p (a + 1) b hhn (by omega),
    Limits.comp_zero, smul_zero, zero_add]
  by_cases ha : a = p
  · subst a
    have hb : b = n - p := by change p + b = n at hab; omega
    subst b
    rw [totalColumnProjection_selected, Category.comp_id]
    rw [← Category.assoc (B.ιTotal (ComplexShape.up ℤ) p (n - p) n hab)
      (totalColumnProjection B n p), totalColumnProjection_selected, Category.id_comp]
    rfl
  · rw [totalColumnProjection_other B (n + 1) p a (n + 1 - a) hvn ha,
      Limits.comp_zero, smul_zero]
    rw [← Category.assoc (B.ιTotal (ComplexShape.up ℤ) a b n hab)
      (totalColumnProjection B n p), totalColumnProjection_other B n p a b hab ha,
      Limits.zero_comp]

#print axioms totalColumnProjection_d_summand
end HodgeLean.Foundations.Library.BaseChange
