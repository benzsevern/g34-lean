module

public import HodgeLean.Foundations.Library.QuotientDuality.ComparisonAdapterDefs
public import HodgeConjecture.Mathlib.Topology.Category.TopPair
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.CohomologyZero

@[expose] public section

/-! # Actual pair maps for primitive persistence

The subset is the exceptional locus, rather than its complement.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.QuotientDuality

/-- The canonical map from the inverse-image pair to the target pair.
Source: Hatcher, Algebraic Topology, section 2.1, maps of pairs. -/
def persistencePairMap {X Y : TopCat.{0}} (f : X ⟶ Y) (A : Set Y) :
    TopPair.ofSubset (f ⁻¹' A) ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetHom f (fun _ hx => hx)

example (X : TopCat.{0}) (A : Set X) (x : X) :
    TopPair.Hom.fst (persistencePairMap (𝟙 X) A) x = x := rfl

/-- The actual pullback between relative singular groups in a natural degree.
Source: Hatcher, Algebraic Topology, section 3.1, relative cohomology. -/
def persistenceRelativePullback (K : Type) [CommRing K] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (A : Set Y) (n : ℕ) :=
  relativeCohomologyMap K n (persistencePairMap f A)

example (K : Type) [CommRing K] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (A : Set Y) (n : ℕ) : persistenceRelativePullback K f A n 0 = 0 := map_zero _

end HodgeLean.Foundations.QuotientDuality
