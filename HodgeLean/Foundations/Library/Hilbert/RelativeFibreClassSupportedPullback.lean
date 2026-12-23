module

public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassSupportedPullbackProofs

/-! # Common Betti class from a supported class on the parameter family

Implication from a total supported class, its fibre comparison, and path pullback
maps with cylinder and marking comparisons.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Program HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Library.Hilbert

/-- Pull a supported class to the space over a path and forget support there.
The endpoint squares identify its two restrictions, and the cylinder gives the
homotopy for the backward fibre map in the fixed marking.
Source: Hatcher, Algebraic Topology, Theorem 2.10 and §3.1; `AlgebraicGeometry.SingularCycles.pullback_forget`. -/
theorem relativeFibreClass_pathPullback_of_supportedClass
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (cls : ∀ p, L.fiber (π p))
    (T : TopCat.{0}) (S : Set T) (c : CohomologyWithSupport ℚ T S k)
    (j : ∀ p, Y (π p) ⟶ T)
    (hfibre : ∀ p, mark (π p) (forgetSupport ℚ (Y (π p)) ((j p) ⁻¹' S) k
      (cohomologyWithSupportMap ℚ k (j p) S c)) = cls p)
    (hpath : ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (r : E ⟶ T)
        (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p))
        (cylinder : C(unitInterval × Y (π p), E)),
        ip ≫ r = j p ∧ iq ≫ r = j q ∧
        (∀ x : Y (π p), cylinder (0, x) = ip x) ∧
        (∀ x : Y (π q), cylinder (1, back x) = iq x) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v))) :
    ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p)) (a : Cohomology ℚ E k),
        Nonempty (TopCat.Homotopy (back ≫ ip) iq) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) ∧
        mark (π p) (cohomologyMap ℚ k ip a) = cls p ∧
        mark (π q) (cohomologyMap ℚ k iq a) = cls q :=
  relativeFibreClass_pathPullback_of_supportedClass_aux L π hπ Y k mark cls T S c j hfibre hpath

example
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (cls : ∀ p, L.fiber (π p))
    (T : TopCat.{0}) (S : Set T) (c : CohomologyWithSupport ℚ T S k)
    (j : ∀ p, Y (π p) ⟶ T)
    (hfibre : ∀ p, mark (π p) (forgetSupport ℚ (Y (π p)) ((j p) ⁻¹' S) k
      (cohomologyWithSupportMap ℚ k (j p) S c)) = cls p)
    (hpath : ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (r : E ⟶ T)
        (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p))
        (cylinder : C(unitInterval × Y (π p), E)),
        ip ≫ r = j p ∧ iq ≫ r = j q ∧
        (∀ x : Y (π p), cylinder (0, x) = ip x) ∧
        (∀ x : Y (π q), cylinder (1, back x) = iq x) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v))) :
    ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q :=
  relativeFibreClass_transport_of_pathPullback L π hπ Y k mark cls
    (hpullback := relativeFibreClass_pathPullback_of_supportedClass L π hπ Y k mark cls T S c j hfibre hpath)

end HodgeLean.Foundations.Library.Hilbert
