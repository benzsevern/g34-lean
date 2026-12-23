module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnDifferential

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)]

/-- The projected total differential on a filtered element is the signed
vertical differential of its leading column.
Source: Weibel, An Introduction to Homological Algebra, §5.6, column filtration. -/
theorem totalColumnProjection_d_filtered (n : ℤ) (p : ℕ)
    (z : (B.total (ComplexShape.up ℤ)).X n) (hz : z ∈ totalColumnFiltration B n p) :
    totalColumnProjection B (n + 1) p ((B.total (ComplexShape.up ℤ)).d n (n + 1) z) =
      (p : ℤ).negOnePow •
        ((B.X (p : ℤ)).d (n - p) (n + 1 - p) (totalColumnProjection B n p z)) := by
  let f := (B.total (ComplexShape.up ℤ)).d n (n + 1) ≫ totalColumnProjection B (n + 1) p
  let g := totalColumnProjection B n p ≫
    ((p : ℤ).negOnePow • (B.X (p : ℤ)).d (n - p) (n + 1 - p))
  have hfg : totalColumnFiltration B n p ≤ LinearMap.ker (f.hom - g.hom) := by
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro hab
    apply iSup_le
    intro hpa
    rintro _ ⟨x, rfl⟩
    apply sub_eq_zero.mpr
    exact congrArg (fun k : (B.X a).X b ⟶ (B.X (p : ℤ)).X (n + 1 - p) => k x)
      (totalColumnProjection_d_summand B n p a b hab hpa)
  exact sub_eq_zero.mp (hfg hz)

/-- The leading component of a total cocycle is a vertical cocycle.
Source: Weibel, An Introduction to Homological Algebra, §5.6, column filtration. -/
theorem totalColumnProjection_cocycle (n : ℤ) (p : ℕ)
    (z : (B.total (ComplexShape.up ℤ)).X n) (hz : z ∈ totalColumnFiltration B n p)
    (hcycle : (B.total (ComplexShape.up ℤ)).d n (n + 1) z = 0) :
    (B.X (p : ℤ)).d (n - p) (n + 1 - p) (totalColumnProjection B n p z) = 0 := by
  have h := totalColumnProjection_d_filtered B n p z hz
  rw [hcycle, map_zero] at h
  apply smul_left_cancel (p : ℤ).negOnePow
  rw [smul_zero]
  exact h.symm

#print axioms totalColumnProjection_d_filtered
#print axioms totalColumnProjection_cocycle
end HodgeLean.Foundations.Library.BaseChange
