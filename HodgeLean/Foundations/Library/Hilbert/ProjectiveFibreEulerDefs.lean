module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibrePolynomialDefs
public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs

/-! # Euler values of the degree twists on fibres of embedded projective families -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The Čech Euler value of the degree twist restricted to the fibre of an embedded
family at a field point, on every ordered affine cover of the fibre. The fibre,
its structure map and the restricted twist are those of `projectiveFibreSectionsMatch`.
Source: Stacks Project (2026), §33.33, Definition 33.33.1 (Euler characteristic over a field). -/
def projectiveFibreEulerValue (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) (d : ℕ) (χ : ℤ) : Prop :=
  let X := degreeProjectiveSpace n
  let J := I.comap (productMap X t)
  let p := J.subschemeι ≫ pullback.snd X.hom s
  let j := J.subschemeι ≫ pullback.fst X.hom s
  ∀ K' : J.subscheme.OrderedAffineCover,
    HasOrderedCechEulerValue p ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)) K' χ

noncomputable example (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) (d : ℕ) : Prop :=
  projectiveFibreEulerValue n I K t d 0

end HodgeLean.Foundations.Library.Hilbert
