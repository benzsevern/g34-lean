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

/-- The column filtration terminates for any fixed lower vertical bound,
including the degree minus one appearing in mapping cones. -/
theorem totalColumnFiltration_eq_bot_of_lowerBound (lower : ℤ)
    (hB : ∀ a b, a < 0 ∨ b < lower → Limits.IsZero ((B.X a).X b))
    (n : ℤ) (p : ℕ) (hp : n < (p : ℤ) + lower) :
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
    have hb : b < lower := by change a + b = n at hab; omega
    have hι : B.ιTotal (ComplexShape.up ℤ) a b n hab = 0 :=
      (hB a b (Or.inr hb)).eq_of_src _ _
    rintro _ ⟨x, rfl⟩
    change (B.ιTotal (ComplexShape.up ℤ) a b n hab).hom x = 0
    rw [hι]
    rfl
  · exact bot_le

/-- Cutoff zero contains the whole total module whenever negative horizontal
columns vanish; no vertical bound is needed. -/
theorem totalColumnFiltration_zero_eq_top_of_horizontalBound
    (hB : ∀ a b, a < 0 → Limits.IsZero ((B.X a).X b)) (n : ℤ) :
    totalColumnFiltration B n 0 = ⊤ := by
  let F := totalColumnFiltration B n 0
  have hq : ModuleCat.ofHom F.mkQ = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    by_cases ha : a < 0
    · exact (hB a b ha).eq_of_src _ _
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

#print axioms totalColumnFiltration_eq_bot_of_lowerBound
#print axioms totalColumnFiltration_zero_eq_top_of_horizontalBound
end HodgeLean.Foundations.Library.BaseChange
