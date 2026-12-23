module

public import HodgeLean.Foundations.Library.Topology.H1DualMarkProofs

@[expose] public section

/-! # Naturality of the dual-homology mark (Leray chain S, unit L1)

`h1DualMark_homeomorph`: for a homeomorphism `e : X ≃ₜ Y`, the mark of the pullback
`cohomologyMap ℚ 1 e α` is the mark of `α` precomposed with the integral homology equivalence
`b6m_H1Equiv e`. This is the form the cohomology continuation of unit L2
(`cohomologyContinuation_dualIso`) reads along the family moves.

Scope: implication from the universal coefficient theorem (`cohomologyEquivDualHomology`
and its naturality) and the naturality of rational coefficient extension (`coefficient_natural`).
Not claimed here: any local system, any finiteness of `H¹`, anything about a family.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Library.Topology

/-- **Naturality of the dual-homology mark under a homeomorphism.** For `e : X ≃ₜ Y` and
`α ∈ H¹(Y; ℚ)`, `h1DualMark X (e^* α) = h1DualMark Y α ∘ e_*` on `H₁(X; ℤ)`. Source: Hatcher,
*Algebraic Topology*, Cambridge University Press (2002), §3.1, Theorem 3.2 and §3.A, Corollary 3A.4,
naturality of the universal coefficient maps (citation not checked against the text). -/
theorem h1DualMark_homeomorph {X Y : TopCat.{0}} (e : X ≃ₜ Y) (α : Cohomology ℚ Y 1) :
    h1DualMark X (cohomologyMap ℚ 1 (TopCat.ofHom ⟨e, e.continuous⟩) α) =
      (h1DualMark Y α) ∘ₗ (HodgeLean.Foundations.Program.b6m_H1Equiv e).toLinearMap :=
  h1DualMark_homeomorph_aux e α

example (X : TopCat.{0}) (α : Cohomology ℚ X 1) :
    h1DualMark X (cohomologyMap ℚ 1 (TopCat.ofHom ⟨Homeomorph.refl X, (Homeomorph.refl X).continuous⟩) α) =
      (h1DualMark X α) ∘ₗ
        (HodgeLean.Foundations.Program.b6m_H1Equiv (Homeomorph.refl X)).toLinearMap :=
  h1DualMark_homeomorph (Homeomorph.refl X) α

end HodgeLean.Foundations.Library.Topology

#print axioms HodgeLean.Foundations.Library.Topology.h1DualMark
#print axioms HodgeLean.Foundations.Library.Topology.h1DualMark_homeomorph
