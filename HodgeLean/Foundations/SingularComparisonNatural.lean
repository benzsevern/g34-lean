module

public import HodgeLean.Foundations.SingularComparisonNaturalProofs

@[expose] public section

/-!
# The upstream rational comparison is the natural one (P-d unit PD3)

Two statements about the comparison
`comparisonSing X n := (rationalCohomologyLinearEquivSingular X n).symm` from rational singular
cohomology of `X(ℂ)` to rational constant-sheaf cohomology, for an integral smooth projective
complex `X`:

* it is the canonical comparison `RationalSheafComparison.comparison` (for any choice of the
  contractible-basis input, which is a proposition);
* it is natural for every continuous map `X(ℂ) → Y(ℂ)`, homeomorphisms included, algebraic or not,
  with the constant-sheaf pullback `RationalSheafComparison.sheafPullback` on the target side.

Implication from the existing comparison identification
`Program.Q2.comparison_eq_singularToFieldCohomology`, the left-inverse lemma
`Adapters.singularToFieldCohomology_rationalCohomologyLinearEquivSingular` and
`RationalSheafComparison.comparison_naturality`. Nothing is claimed about non-projective `X`,
about cup products, or about supported cohomology.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations

/-- The inverse of the upstream linear equivalence `rationalCohomologyLinearEquivSingular` is the
canonical singular-to-sheaf comparison `RationalSheafComparison.comparison` on an integral smooth
projective `X`.

Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), III.1, Theorem 1.1 (the comparison
`θ`, `μ*` between sheaf and singular cohomology is natural and is an isomorphism on HLC spaces);
checked against source. -/
theorem rationalCohomologyLinearEquivSingular_eq_comparison (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hX : ∀ (x : ComplexPoint X) (U : Opens (ComplexPoint X)), x ∈ U →
      ∃ V : Opens (ComplexPoint X), x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    (rationalCohomologyLinearEquivSingular X n).symm v =
      HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of (ComplexPoint X)) hX n v :=
  rationalCohomologyLinearEquivSingular_eq_comparison_aux X hX n v

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    (rationalCohomologyLinearEquivSingular X n).symm v =
      HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of (ComplexPoint X))
        (ComplexTopology.finiteType_basis X) n v :=
  rationalCohomologyLinearEquivSingular_eq_comparison X _ n v

/-- The comparison `(rationalCohomologyLinearEquivSingular · n).symm` is natural for every
continuous map of complex points (in particular for every homeomorphism, algebraic or not):
singular pullback along `f` corresponds to constant-sheaf pullback along `f`.

Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), III.1, Theorem 1.1 (naturality of `θ`
and `μ*` in the space); checked against source. -/
theorem comparisonSing_natural (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y)) (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) n) :
    (rationalCohomologyLinearEquivSingular X n).symm
        (AlgebraicTopology.Singular.cohomologyMap ℚ n f v) =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback f n
        ((rationalCohomologyLinearEquivSingular Y n).symm v) :=
  comparisonSing_natural_aux X Y f n v

example (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : ComplexPoint X ≃ₜ ComplexPoint Y) (k : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) (2 * k)) :
    (rationalCohomologyLinearEquivSingular X (2 * k)).symm
        (AlgebraicTopology.Singular.cohomologyMap ℚ (2 * k) (TopCat.ofHom ⟨e, e.continuous⟩) v) =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback (TopCat.ofHom ⟨e, e.continuous⟩)
        (2 * k) ((rationalCohomologyLinearEquivSingular Y (2 * k)).symm v) :=
  comparisonSing_natural X Y _ (2 * k) v

end HodgeLean.Foundations

#print axioms HodgeLean.Foundations.rationalCohomologyLinearEquivSingular_eq_comparison
#print axioms HodgeLean.Foundations.comparisonSing_natural
