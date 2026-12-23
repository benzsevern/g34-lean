module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)]

/-- Projection from a total-degree summand to vertical degree zero. -/
def concentratedTotalProjection (n a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) :
    (B.X a).X b ⟶ (B.X n).X 0 :=
  if hb : b = 0 then eqToHom (by
    have ha : a = n := by change a + b = n at hab; omega
    subst a b
    rfl) else 0

/-- A total complex with only one vertical degree has precisely that
horizontal module in each total degree.
Source: Weibel, An Introduction to Homological Algebra, §1.2, total complex. -/
def concentratedTotalXIso
    (hz : ∀ a b : ℤ, b ≠ 0 → Limits.IsZero ((B.X a).X b)) (n : ℤ) :
    (B.X n).X 0 ≅ (B.total (ComplexShape.up ℤ)).X n where
  hom := B.ιTotal (ComplexShape.up ℤ) n 0 n (by change n + 0 = n; omega)
  inv := B.totalDesc (concentratedTotalProjection B n)
  hom_inv_id := by
    rw [HomologicalComplex₂.ι_totalDesc]
    simp only [concentratedTotalProjection, dite_eq_left rfl, eqToHom_refl]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    by_cases hb : b = 0
    · subst b
      have ha : a = n := by change a + 0 = n at hab; omega
      subst a
      simp only [← Category.assoc, HomologicalComplex₂.ι_totalDesc,
        concentratedTotalProjection, dite_eq_left rfl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    · exact (hz a b hb).eq_of_src _ _

/-- The horizontal complex in vertical degree zero. -/
def verticalZeroComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj B

/-- The concentrated-row identification respects the actual total differential.
Source: Weibel, An Introduction to Homological Algebra, §1.2, total complex. -/
def concentratedTotalIso
    (hz : ∀ a b : ℤ, b ≠ 0 → Limits.IsZero ((B.X a).X b)) :
    B.total (ComplexShape.up ℤ) ≅ verticalZeroComplex B :=
  (HomologicalComplex.Hom.isoOfComponents (concentratedTotalXIso B hz) (by
    intro n m hnm
    have hm : m = n + 1 := hnm.symm
    subst m
    change B.ιTotal (ComplexShape.up ℤ) n 0 n _ ≫
        (B.D₁ (ComplexShape.up ℤ) n (n + 1) + B.D₂ (ComplexShape.up ℤ) n (n + 1)) =
      (B.d n (n + 1)).f 0 ≫ B.ιTotal (ComplexShape.up ℤ) (n + 1) 0 (n + 1) _
    rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    have h₁ : B.d₁ (ComplexShape.up ℤ) n 0 (n + 1) =
        (B.d n (n + 1)).f 0 ≫ B.ιTotal (ComplexShape.up ℤ) (n + 1) 0 (n + 1) (by change n + 1 + 0 = n + 1; omega) := by
      rw [B.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)
        0 (n + 1) (by change n + 1 + 0 = n + 1; omega)]
      exact one_smul _ _
    have h₂ : B.d₂ (ComplexShape.up ℤ) n 0 (n + 1) = 0 := by
      rw [B.d₂_eq (ComplexShape.up ℤ) n
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (n + 1)
        (by change n + 1 = n + 1; rfl)]
      have hv : (B.X n).d 0 1 = 0 := (hz n 1 (by omega)).eq_of_tgt _ _
      rw [hv, Limits.zero_comp, smul_zero]
    rw [h₁, h₂, add_zero])).symm

#print axioms concentratedTotalProjection
#print axioms concentratedTotalXIso
#print axioms verticalZeroComplex
#print axioms concentratedTotalIso
end HodgeLean.Foundations.Library.BaseChange
