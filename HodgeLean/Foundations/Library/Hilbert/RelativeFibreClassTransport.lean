module

public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassTransportProofs

/-! # Transport of relative fibre classes

Implication from a common Betti class on a space supplied for each path, the endpoint homotopy, and compatibility of the
marking with the induced fibre map. For the geometric application, this space is intended to be the ambient family
pulled back along the path. The geometric construction of the restricting class for a fixed-polynomial family is not
proved in this file. -/

@[expose] public section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Foundations.Singular
open AlgebraicTopology.Singular

namespace HodgeLean.Foundations.Library.Hilbert

/-- Endpoint restrictions of a common class agree under marked transport when
the endpoint maps are homotopic after identifying the ambient fibres.
Source: Hatcher, Algebraic Topology, Theorem 2.10 and §3.1;
`HodgeLean.Adapters.cohomologyMap_eq_of_homotopy`. -/
theorem relativeFibreClass_transport_of_pathPullback
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (cls : ∀ p, L.fiber (π p))
    (hpullback : ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p)) (a : Cohomology ℚ E k),
        Nonempty (TopCat.Homotopy (back ≫ ip) iq) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) ∧
        mark (π p) (cohomologyMap ℚ k ip a) = cls p ∧
        mark (π q) (cohomologyMap ℚ k iq a) = cls q) :
    ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q :=
  relativeFibreClass_transport_of_pathPullback_aux L π hπ Y k mark cls hpullback

example
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (cls : ∀ p, L.fiber (π p))
    (hpullback : ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p)) (a : Cohomology ℚ E k),
        Nonempty (TopCat.Homotopy (back ≫ ip) iq) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) ∧
        mark (π p) (cohomologyMap ℚ k ip a) = cls p ∧
        mark (π q) (cohomologyMap ℚ k iq a) = cls q) :
    ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q :=
  relativeFibreClass_transport_of_pathPullback L π hπ Y k mark cls hpullback

end HodgeLean.Foundations.Library.Hilbert
