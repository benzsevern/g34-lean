module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteRank
public import HodgeLean.Foundations.Program.SchoenCycleC1AffineSectionPointHelpers

@[expose] public section

/-! # Intrinsic finite etale rank measured by actual complex fibres
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The intrinsic rank of a finite etale map is the cardinality of its actual
complex fibre, retaining the specified complex point rather than only a geometric field.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7;
Mathlib, `Module.rankAtStalk` and finite etale algebras over separably closed fields. -/
theorem finite_etale_rank_eq_complex_fibre_card
    (X Y : Over (Spec ↧ℂ)) [IsAffine X.left] [IsAffine Y.left]
    [IsIntegral Y.left] (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    (y : ComplexPoint Y) :
    f.left.finrank y.underlying = Nat.card ((Point.map f) ⁻¹' {y}) := by
  let R := Γ(Y.left, ⊤)
  let S := Γ(X.left, ⊤)
  letI : Algebra R S := f.left.appTop.hom.toAlgebra
  let P := (isAffineOpen_top Y.left).primeIdealOf ⟨y.underlying, by trivial⟩
  have hW : IsAffineOpen (f.left ⁻¹ᵁ (⊤ : Y.left.Opens)) := by
    simpa only [Scheme.Hom.preimage_top] using isAffineOpen_top X.left
  have hstalk := affineStalkAlgebra_finrank_eq_rankAtStalk f.left ⊤
    (isAffineOpen_top Y.left) hW y.underlying (by trivial) f.left.finite_appTop
  have hrank : f.left.finrank y.underlying = Module.rankAtStalk (R := R) S P :=
    (affine_finrank_eq_affineStalkAlgebra f.left y.underlying).trans hstalk
  have heq : Module.rankAtStalk (R := R) S P = Module.finrank R S := by
    change Module.finrank (Localization.AtPrime P.asIdeal)
      (LocalizedModule P.asIdeal.primeCompl S) = Module.finrank R S
    rw [IsLocalization.finrank_eq (Localization.AtPrime P.asIdeal) P.asIdeal.primeCompl
      P.asIdeal.primeCompl_le_nonZeroDivisors,
      IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap _ S)
        P.asIdeal.primeCompl_le_nonZeroDivisors]
  exact hrank.trans (heq.trans
    (HodgeLean.Foundations.Program.s2e_c1_finite_etale_affine_section_rank_eq_fibre_card X Y f y))

#print axioms finite_etale_rank_eq_complex_fibre_card
end HodgeLean.Foundations.Motives
