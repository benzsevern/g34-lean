module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassAssemblyProofs

/-! # Supported classes and path cylinders for marked fibres

Implication from finite supported components with prescribed fibre restrictions,
and from product parametrizations with a marking comparison.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Program HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Library.Hilbert

/-- Sum the total supported components with their retained coefficients. Their
fibre comparisons and the prescribed fibre sum give the class comparison for the sum.
Source: `AlgebraicTopology.Singular.SupportedClasses.pullback_weightedSum` and `forget_weightedSum`. -/
theorem exists_supportedClass_of_weighted_components
    {P : Type*} {V : P → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℚ (V p)]
    (Y : P → TopCat.{0}) (k : ℕ) (mark : ∀ p, Cohomology ℚ (Y p) k ≃ₗ[ℚ] V p)
    (cls : ∀ p, V p) (T : TopCat.{0}) (S : Set T) (j : ∀ p, Y p ⟶ T)
    {I : Type*} [Fintype I] (Z : I → Set T) (a : I → ℚ)
    (hZS : ∀ i, a i ≠ 0 → Z i ⊆ S)
    (component : ∀ i, CohomologyWithSupport ℚ T (Z i) k)
    (fibre : ∀ p, I → V p)
    (hcomponent : ∀ p i, a i ≠ 0 →
      mark p (forgetSupport ℚ (Y p) (j p ⁻¹' Z i) k
        (cohomologyWithSupportMap ℚ k (j p) (Z i) (component i))) = fibre p i)
    (hsum : ∀ p, (∑ i, a i • fibre p i) = cls p) :
    ∃ c : CohomologyWithSupport ℚ T S k, ∀ p,
      mark p (forgetSupport ℚ (Y p) (j p ⁻¹' S) k
        (cohomologyWithSupportMap ℚ k (j p) S c)) = cls p :=
  exists_supportedClass_of_weighted_components_aux Y k mark cls T S j Z a hZS component fibre hcomponent hsum

example
    {P : Type*} {V : P → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℚ (V p)]
    (Y : P → TopCat.{0}) (k : ℕ) (mark : ∀ p, Cohomology ℚ (Y p) k ≃ₗ[ℚ] V p)
    (cls : ∀ p, V p) (T : TopCat.{0}) (S : Set T) (j : ∀ p, Y p ⟶ T)
    {I : Type*} [Fintype I] (Z : I → Set T) (a : I → ℚ)
    (hZS : ∀ i, a i ≠ 0 → Z i ⊆ S)
    (component : ∀ i, CohomologyWithSupport ℚ T (Z i) k)
    (fibre : ∀ p, I → V p)
    (hcomponent : ∀ p i, a i ≠ 0 →
      mark p (forgetSupport ℚ (Y p) (j p ⁻¹' Z i) k
        (cohomologyWithSupportMap ℚ k (j p) (Z i) (component i))) = fibre p i)
    (hsum : ∀ p, (∑ i, a i • fibre p i) = cls p) :
    ∃ c : CohomologyWithSupport ℚ T S k, ∀ p,
      mark p (forgetSupport ℚ (Y p) (j p ⁻¹' S) k
        (cohomologyWithSupportMap ℚ k (j p) S c)) = cls p :=
  exists_supportedClass_of_weighted_components Y k mark cls T S j Z a hZS component fibre hcomponent hsum

/-- Take the path space to be the product of the interval with the initial fibre.
The parametrization gives its map to the total space, and the backward fibre map
specifies the endpoint at one.
Source: Hatcher, Algebraic Topology, §0 (homotopies and cylinders). -/
theorem exists_pathCylinder_of_product_parametrization
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (T : TopCat.{0}) (j : ∀ p, Y (π p) ⟶ T)
    (e : ∀ {p q} (_ : Path p q), Y (π q) ⟶ Y (π p))
    (param : ∀ {p q} (_ : Path p q), C(unitInterval × Y (π p), T))
    (hzero : ∀ {p q} (γ : Path p q) (x : Y (π p)), param γ (0, x) = j p x)
    (hone : ∀ {p q} (γ : Path p q) (x : Y (π q)), param γ (1, e γ x) = j q x)
    (hmark : ∀ {p q} (γ : Path p q) (v : Cohomology ℚ (Y (π p)) k),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
        mark (π q) (cohomologyMap ℚ k (e γ) v)) :
    ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (r : E ⟶ T)
        (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p))
        (cylinder : C(unitInterval × Y (π p), E)),
        ip ≫ r = j p ∧ iq ≫ r = j q ∧
        (∀ x : Y (π p), cylinder (0, x) = ip x) ∧
        (∀ x : Y (π q), cylinder (1, back x) = iq x) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) :=
  exists_pathCylinder_of_product_parametrization_aux L π hπ Y k mark T j e param hzero hone hmark

example
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (T : TopCat.{0}) (j : ∀ p, Y (π p) ⟶ T)
    (e : ∀ {p q} (_ : Path p q), Y (π q) ⟶ Y (π p))
    (param : ∀ {p q} (_ : Path p q), C(unitInterval × Y (π p), T))
    (hzero : ∀ {p q} (γ : Path p q) (x : Y (π p)), param γ (0, x) = j p x)
    (hone : ∀ {p q} (γ : Path p q) (x : Y (π q)), param γ (1, e γ x) = j q x)
    (hmark : ∀ {p q} (γ : Path p q) (v : Cohomology ℚ (Y (π p)) k),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
        mark (π q) (cohomologyMap ℚ k (e γ) v)) :
    ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (r : E ⟶ T)
        (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p))
        (cylinder : C(unitInterval × Y (π p), E)),
        ip ≫ r = j p ∧ iq ≫ r = j q ∧
        (∀ x : Y (π p), cylinder (0, x) = ip x) ∧
        (∀ x : Y (π q), cylinder (1, back x) = iq x) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) :=
  exists_pathCylinder_of_product_parametrization L π hπ Y k mark T j e param hzero hone hmark


end HodgeLean.Foundations.Library.Hilbert
