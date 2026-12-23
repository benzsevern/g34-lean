module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateLocalization

@[expose] public section

/-! # Section transport along equal coordinate intersections -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The fraction transport changes only the proof of denominator support. -/
def nativeFractionSetEquiv {n : ℕ} (D : GradedModule ℂ n)
    {S T : Finset (Fin (n + 1))} (h : S = T) :
    GradedModule.Frac D S ≃ GradedModule.Frac D T where
  toFun x := ⟨x.denExp, fun j hj => x.hden j (by simpa only [h] using hj), x.num, x.hnum⟩
  invFun x := ⟨x.denExp, fun j hj => x.hden j (by simpa only [h] using hj), x.num, x.hnum⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Checked: equal coordinate intersections have a linear equivalence of
localized section spaces whose numerator and denominator data are unchanged.
Source: Hartshorne II.5, homogeneous localization on coordinate charts. -/
def nativeSectionSetEquiv {n : ℕ} (D : GradedModule ℂ n)
    {S T : Finset (Fin (n + 1))} (h : S = T) :
    GradedModule.sec D S ≃ₗ[ℂ] GradedModule.sec D T where
  toEquiv := Quotient.congr (nativeFractionSetEquiv D h) (by
    intro x y
    constructor
    · rintro ⟨c, hc, heq⟩
      exact ⟨c, fun j hj => hc j (by simpa only [h] using hj), heq⟩
    · rintro ⟨c, hc, heq⟩
      exact ⟨c, fun j hj => hc j (by simpa only [h] using hj), heq⟩)
  map_add' := by rintro ⟨x⟩ ⟨y⟩; rfl
  map_smul' := by rintro c ⟨x⟩; rfl

#print axioms nativeFractionSetEquiv
#print axioms nativeSectionSetEquiv
end HodgeLean.Foundations.Library.Hilbert
