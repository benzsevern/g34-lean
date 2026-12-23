module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)]

/-- The decreasing column filtration of the actual total module, generated
by the canonical inclusions of columns whose index is at least `p`.
Source: Weibel, An Introduction to Homological Algebra, §5.6, filtration by columns. -/
def totalColumnFiltration (n : ℤ) (p : ℕ) :
    Submodule R ((B.total (ComplexShape.up ℤ)).X n) :=
  ⨆ (a : ℤ) (b : ℤ) (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) (a, b) = n) (hpa : (p : ℤ) ≤ a),
      LinearMap.range (B.ιTotal (ComplexShape.up ℤ) a b n hab).hom

/-- Each eligible original total summand lies in the column filtration. -/
theorem totalColumnFiltration_range_le (n : ℤ) (p : ℕ) (a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) (hpa : (p : ℤ) ≤ a) :
    LinearMap.range (B.ιTotal (ComplexShape.up ℤ) a b n hab).hom ≤
      totalColumnFiltration B n p :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hpa le_rfl)))

/-- Increasing the column cutoff makes the filtration smaller. -/
theorem totalColumnFiltration_antitone (n : ℤ) : Antitone (totalColumnFiltration B n) := by
  intro p q hpq
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  apply iSup_le
  intro hab
  apply iSup_le
  intro hqa
  exact totalColumnFiltration_range_le B n p a b hab (by omega)

/-- In a first-quadrant bicomplex the column filtration is finite in every degree. -/
theorem totalColumnFiltration_eq_bot
    (hB : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((B.X a).X b))
    (n : ℤ) (p : ℕ) (hp : n < (p : ℤ)) :
    totalColumnFiltration B n p = ⊥ := by
  apply le_antisymm
  · apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro hab
    apply iSup_le
    intro hpa
    have hb : b < 0 := by change a + b = n at hab; omega
    have hι : B.ιTotal (ComplexShape.up ℤ) a b n hab = 0 :=
      (hB a b (Or.inr hb)).eq_of_src _ _
    rintro _ ⟨x, rfl⟩
    change (B.ιTotal (ComplexShape.up ℤ) a b n hab).hom x = 0
    rw [hι]
    rfl
  · exact bot_le

/-- Every total summand belongs to cutoff zero, since negative columns vanish. -/
theorem totalColumnFiltration_zero_eq_top
    (hB : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((B.X a).X b)) (n : ℤ) :
    totalColumnFiltration B n 0 = ⊤ := by
  let F := totalColumnFiltration B n 0
  have hq : ModuleCat.ofHom F.mkQ = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    by_cases ha : a < 0
    · exact (hB a b (Or.inl ha)).eq_of_src _ _
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change F.mkQ ((B.ιTotal (ComplexShape.up ℤ) a b n hab).hom x) = 0
      apply (Submodule.Quotient.mk_eq_zero F).mpr
      exact totalColumnFiltration_range_le B n 0 a b hab (by omega) ⟨x, rfl⟩
  apply top_unique
  intro x _
  apply (Submodule.Quotient.mk_eq_zero F).mp
  exact congrArg (fun f : (B.total (ComplexShape.up ℤ)).X n ⟶ ModuleCat.of R (_ ⧸ F) => f x) hq

#print axioms totalColumnFiltration
#print axioms totalColumnFiltration_range_le
#print axioms totalColumnFiltration_antitone
#print axioms totalColumnFiltration_eq_bot
#print axioms totalColumnFiltration_zero_eq_top
end HodgeLean.Foundations.Library.BaseChange
