module

public import HodgeLean.Foundations.Library.Topology.H1DualMarkDefs

@[expose] public section

/-! # Proof targets for the dual-homology mark (Leray chain S, unit L1)

The evaluation formula `h1DualMark_apply` (in `H1DualMarkDefs`; the mark pairs `α` with the
rational coefficient extension of an integral class), naturality under every continuous map
`H1DualMarkProofs.h1DualMark_natural`, and the target `h1DualMark_homeomorph_aux`.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.Topology

namespace H1DualMarkProofs

/-- Naturality of the dual-homology mark under every continuous map: the mark of `f^* α` is the mark
of `α` precomposed with `f_*` on integral `H₁`. Source: Hatcher, *Algebraic Topology* (2002), §3.1,
Theorem 3.2 and §3.A, naturality of the universal coefficient maps (citation not checked against the
text); `cohomologyEquivDualHomology_cohomologyMap`, `IntegralHomology.coefficient_natural`.

Near-duplicate: `G34Native.singularH1Characters_natural` (`SingularCharactersNaturality.lean`) is
the same naturality for the Program-layer copy `singularH1Characters` (target `→+`). This one is
kept for the Library layer and the `→ₗ[ℤ]` target; neither declaration is removed. -/
theorem h1DualMark_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (α : Cohomology ℚ Y 1) :
    h1DualMark X (cohomologyMap ℚ 1 f α) =
      (h1DualMark Y α) ∘ₗ (homologyMap ℤ 1 f : Homology ℤ X 1 →ₗ[ℤ] Homology ℤ Y 1) := by
  refine LinearMap.ext fun z => ?_
  refine (h1DualMark_apply X _ z).trans ?_
  refine (cohomologyEquivDualHomology_cohomologyMap ℚ 1 f α _).trans ?_
  refine Eq.trans ?_ (h1DualMark_apply Y α (homologyMap ℤ 1 f z)).symm
  exact congrArg (cohomologyEquivDualHomology ℚ Y 1 α)
    (IntegralHomology.coefficient_natural f
      (IntegralHomology.coefficient_chainMap X).choose (IntegralHomology.coefficient_chainMap Y).choose
      (IntegralHomology.coefficient_chainMap X).choose_spec
      (IntegralHomology.coefficient_chainMap Y).choose_spec z).symm

end H1DualMarkProofs

/-- Naturality of the dual-homology mark under a homeomorphism, the target of
`h1DualMark_homeomorph`.
Source: Hatcher, *Algebraic Topology* (2002), §3.1, Theorem 3.2 and §3.A, naturality of the
universal coefficient maps (citation not checked against the text). -/
theorem h1DualMark_homeomorph_aux {X Y : TopCat.{0}} (e : X ≃ₜ Y) (α : Cohomology ℚ Y 1) :
    h1DualMark X (cohomologyMap ℚ 1 (TopCat.ofHom ⟨e, e.continuous⟩) α) =
      (h1DualMark Y α) ∘ₗ (HodgeLean.Foundations.Program.b6m_H1Equiv e).toLinearMap := by
  exact H1DualMarkProofs.h1DualMark_natural (TopCat.ofHom ⟨e, e.continuous⟩) α

end HodgeLean.Foundations.Library.Topology
