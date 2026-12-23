module

public import HodgeLean.Foundations.Library.BaseChange.LocalizationQuasicoherent

@[expose] public section

/-! # Affine-local localization criterion for native quasicoherence -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules

/-- The actual affine basic-open localization clauses imply native
quasicoherence on a scheme.
Source: Hartshorne, Algebraic Geometry, II.5.1. -/
theorem isQuasicoherent_of_basicOpenLocalization {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ (U : X.affineOpens) (a : Γ(X, U.1)), BasicOpenLocalization M U.1 a) :
    M.IsQuasicoherent := by
  apply isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  apply isQuasicoherent_of_basicOpenLocalization_spec
  intro a
  apply (basicOpenLocalization_restrict_iff M hU.fromSpec ⊤ a).mpr
  have htop : hU.fromSpec ''ᵁ ⊤ = U :=
    hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have hh : ∀ b : Γ(X, hU.fromSpec ''ᵁ ⊤),
      BasicOpenLocalization M (hU.fromSpec ''ᵁ ⊤) b := by
    rw [htop]
    exact h ⟨U, hU⟩
  exact hh _

#print axioms isQuasicoherent_of_basicOpenLocalization
end AlgebraicGeometry.Scheme.Modules
