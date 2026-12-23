module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ScaledProjectorRankProofs

/-! # The rational `H¹` dimension of the image of a scaled projector

Implication from the period lattice to the rational cohomology of an image: for an
endomorphism `f` of an abelian variety `A` whose period map `φ` satisfies `φ² = N φ` with
`N > 0`, the rational `H¹` of the image subvariety `f(A)` has dimension the rank of the
integral image `φ(Λ_A)`. Claimed: this equality of dimensions, for every such `f`. Not claimed:
anything about a group action, characters or a specific variety (the G34 count is
`Library/Curves/CyclotomicNumeratorRank.lean` and `Papers/G34/MarkedPrimitiveImageCount.lean`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.AbelianQuotient

/-- The rational `H¹` of the image of a scaled period projector has dimension the rank of the integral
image of its period map: `dim_ℚ H¹(f(A), ℚ) = rank_ℤ φ(Λ_A)`. The image lattice is `{l | φ l = N • l}`
(`projector_image_inclusion_periods`), which contains `φ(Λ_A)` and is sent into it by multiplication by
`N`, so both have the same rank; and `H¹(B, ℚ) = Hom(Λ_B, ℚ)`. Source: Mumford, *Abelian Varieties*, §1
(`H¹(X, ℤ) = Hom(Λ, ℤ)` for `X = V/Λ`), citation not checked against the text; Birkenhake–Lange, *Complex
Abelian Varieties*, §1.1 and §5.3 (the image of a symmetric idempotent), citation not checked against the
text; for the G34 application, see v1.5, Proposition 4.6, "Spaces, classes and degrees"
(`dim_ℚ H¹(P_i) = φ(m_i) h_i`), checked against source; `projector_image_inclusion_periods` and
`abelianPeriodEquiv`. -/
theorem finrank_HQ_one_imageSubvariety_of_scaled_projector
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l) (hN : 0 < N) :
    Module.finrank ℚ (HQ (imageSubvariety f).B.X 1) =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap φ)) :=
  finrank_HQ_one_imageSubvariety_of_scaled_projector_aux f φ hφ N hsq hN

example
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l) (hN : 0 < N) :
    Module.finrank ℚ (HQ (imageSubvariety f).B.X 1) =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap φ)) :=
  finrank_HQ_one_imageSubvariety_of_scaled_projector f φ hφ N hsq hN

-- Non-vacuity: the hypotheses on the lattice side are satisfiable. The zero period map squares
-- to `N` times itself for every `N`, and its integral image has rank `0`.
example {A : Variety} :
    (∀ l : abelianPeriodLattice A.X,
      (0 : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
        ((0 : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X) l) =
      (1 : ℕ) • (0 : abelianPeriodLattice A.X →+ _) l) ∧
    Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap
      (0 : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X))) = 0 := by
  refine ⟨fun l => by simp, ?_⟩
  rw [show AddMonoidHom.toIntLinearMap (0 : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    = 0 from rfl, LinearMap.range_zero, finrank_bot]

-- The identity period map: the right side is the full rank `2 · dim A` of the period lattice,
-- the value `dim_ℚ H¹(A, ℚ)` that the left side takes when the image is all of `A`.
example {A : Variety} :
    Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap
      (AddMonoidHom.id (abelianPeriodLattice A.X)))) = 2 * TopologicalSpace.dim A.X.left := by
  rw [show AddMonoidHom.toIntLinearMap (AddMonoidHom.id (abelianPeriodLattice A.X)) =
    LinearMap.id from rfl, LinearMap.range_id, finrank_top,
    Module.finrank_eq_card_basis (abelianLatticeBasis A.X), Fintype.card_fin]

#print axioms finrank_HQ_one_imageSubvariety_of_scaled_projector

end HodgeLean.Foundations.AbelianQuotient
