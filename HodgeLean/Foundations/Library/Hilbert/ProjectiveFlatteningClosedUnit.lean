module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedUnitProofs

/-! # The kernel of the unit of `a^* ⊣ a_*` along a closed immersion (one-step statement under C2)

Implication from a closed immersion `a`, the base change of a closed immersion `g : S' ⟶ S` into
an affine Noetherian base along `p`, and a coherent module `G` to a statement about the kernel of
the unit `G ⟶ a_* a^* G`:

* `closedImmersion_unit_kernel_generation`: the kernel of the unit is the image of a coherent
  module whose image in `G ⊗ N`, for every invertible `N`, lies in
  `ker(Γ(S) → Γ(S')) • Γ(G ⊗ N)` (sections over `p⁻¹ ⊤`).

It is the open closed-immersion input of the body of
`projectiveFlattening_closedRestriction_kernel_aux` (C2). The other inputs of C1 and C2 are filled:
`ProjectiveFlatteningClosedUnitSteps.closedImmersion_unit_epi_of_isQuasicoherent` (the unit is an
epimorphism) and
`ProjectiveFlatteningClosedUnitSteps.twist_sections_surjective_eventually_of_finite` (the
cohomological input).

Not claimed: anything for a module that is not quasi-coherent, or a description of the kernel
without a base change square.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- For the base change `a` of a closed immersion `g : S' ⟶ S` into an affine Noetherian base,
the kernel of the unit `G ⟶ a_* a^* G` of a coherent `G` is the image of a coherent module (the
sum of copies of `G` indexed by generators `fⱼ` of `I = ker(Γ(S) → Γ(S'))`, mapped by `Σ fⱼ`),
and after tensoring with any invertible `N` that image lands in `I • Γ(G ⊗ N)`: on an affine open
`Spec B` of `X` the unit is `M ⟶ M ⊗_A A/I = M / I M`, `A = Γ(S)`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, Prop. 5.2(e) and Ch. II,
Cor. 5.10, with Atiyah and Macdonald, Introduction to Commutative Algebra (1969), Ch. 2,
Ex. 2.2 (`M ⊗_A A/I ≅ M / I M`), none of these citations checked against the text. -/
theorem closedImmersion_unit_kernel_generation
    {X X' S S' : Scheme.{u}} (a : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    [IsAffine S] [IsLocallyNoetherian S] [IsClosedImmersion g] (hsq : IsPullback a p' p g)
    (G : X.Modules) [G.IsQuasicoherent] [G.IsFiniteType] :
    ∃ (E : X.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
      (φ : E ⟶ kernel ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)),
      Epi φ ∧ ∀ (N : X.Modules), N.IsInvertible → ∀ x : Γ(E ⊗ N, p ⁻¹ᵁ ⊤),
        ((φ ≫ kernel.ι _) ▷ N).app (p ⁻¹ᵁ ⊤) x ∈
          RingHom.ker (g.appLE ⊤ ⊤ g.preimage_top.ge).hom •
            (⊤ : Submodule Γ(S, ⊤) Γ((Scheme.Modules.pushforward p).obj (G ⊗ N), ⊤)) :=
  ProjectiveFlatteningClosedUnitProofs.closedImmersion_unit_kernel_generation_aux a p p' g hsq G

#print axioms closedImmersion_unit_kernel_generation

end HodgeLean.Foundations.Library.Hilbert
