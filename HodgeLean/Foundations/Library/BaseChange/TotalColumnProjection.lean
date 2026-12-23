module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnFiltration

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)]

/-- The component of the projection to a fixed column on an original total summand. -/
def totalColumnProjectionSummand (n p a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) :
    (B.X a).X b ⟶ (B.X p).X (n - p) :=
  if ha : a = p then eqToHom (by
    have hb : b = n - p := by change a + b = n at hab; omega
    subst a b
    rfl) else 0

/-- The actual projection from a total module onto a specified column.
Source: Weibel, An Introduction to Homological Algebra, §5.6, column filtration. -/
def totalColumnProjection (n p : ℤ) :
    (B.total (ComplexShape.up ℤ)).X n ⟶ (B.X p).X (n - p) :=
  B.totalDesc (totalColumnProjectionSummand B n p)

/-- Projection is the identity on the selected total summand. -/
theorem totalColumnProjection_selected (n p : ℤ) :
    B.ιTotal (ComplexShape.up ℤ) p (n - p) n (by change p + (n - p) = n; omega) ≫
      totalColumnProjection B n p = 𝟙 _ := by
  rw [totalColumnProjection, HomologicalComplex₂.ι_totalDesc]
  simp only [totalColumnProjectionSummand, dite_eq_left rfl, eqToHom_refl]

/-- Projection annihilates every other column. -/
theorem totalColumnProjection_other (n p a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) (ha : a ≠ p) :
    B.ιTotal (ComplexShape.up ℤ) a b n hab ≫ totalColumnProjection B n p = 0 := by
  rw [totalColumnProjection, HomologicalComplex₂.ι_totalDesc]
  exact dite_eq_right ha

/-- Removing the leading column raises the actual column filtration by one.
Source: Weibel, An Introduction to Homological Algebra, §5.6, column filtration. -/
theorem totalColumnFiltration_remove_leading (n : ℤ) (p : ℕ)
    (z : (B.total (ComplexShape.up ℤ)).X n) (hz : z ∈ totalColumnFiltration B n p) :
    z - (B.ιTotal (ComplexShape.up ℤ) (p : ℤ) (n - p) n
      (by change (p : ℤ) + (n - p) = n; omega))
        (totalColumnProjection B n p z) ∈ totalColumnFiltration B n (p + 1) := by
  let ι := B.ιTotal (ComplexShape.up ℤ) (p : ℤ) (n - p) n
    (by change (p : ℤ) + (n - p) = n; omega)
  let r : (B.total (ComplexShape.up ℤ)).X n →ₗ[R] (B.total (ComplexShape.up ℤ)).X n :=
    LinearMap.id - ι.hom.comp (totalColumnProjection B n p).hom
  have hr : totalColumnFiltration B n p ≤
      (totalColumnFiltration B n (p + 1)).comap r := by
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro hab
    apply iSup_le
    intro hpa
    rintro _ ⟨x, rfl⟩
    change (B.ιTotal (ComplexShape.up ℤ) a b n hab) x -
      ι (totalColumnProjection B n p ((B.ιTotal (ComplexShape.up ℤ) a b n hab) x)) ∈ totalColumnFiltration B n (p + 1)
    by_cases ha : a = (p : ℤ)
    · subst a
      have hb : b = n - p := by change (p : ℤ) + b = n at hab; omega
      subst b
      have h := congrArg (fun f : (B.X (p : ℤ)).X (n - p) ⟶
        (B.X (p : ℤ)).X (n - p) => f x) (totalColumnProjection_selected B n p)
      change totalColumnProjection B n p (ι x) = x at h
      rw [h, sub_self]
      exact Submodule.zero_mem _
    · have h := congrArg (fun f : (B.X a).X b ⟶ (B.X (p : ℤ)).X (n - p) => f x)
        (totalColumnProjection_other B n p a b hab ha)
      change totalColumnProjection B n p ((B.ιTotal (ComplexShape.up ℤ) a b n hab) x) = 0 at h
      rw [h, map_zero, sub_zero]
      exact totalColumnFiltration_range_le B n (p + 1) a b hab (by omega) ⟨x, rfl⟩
  exact hr hz

#print axioms totalColumnProjectionSummand
#print axioms totalColumnProjection
#print axioms totalColumnProjection_selected
#print axioms totalColumnProjection_other
#print axioms totalColumnFiltration_remove_leading
end HodgeLean.Foundations.Library.BaseChange
