module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ScaledProjector
public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers
public import HodgeLean.Foundations.Program.G34Native.SignedComplementOccurrences
public import HodgeLean.Foundations.Program.G34Native.MarkedOccurrenceSupply
public import HodgeLean.Foundations.Library.Curves.JacobianIntegralDeckSum
public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignment
public import HodgeLean.Foundations.Library.Algebra.SignedCopies

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.AbelianQuotient HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedJacobianQuotient

attribute [local instance] Classical.decEq

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

variable (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)

local notation "D" t => markedPlumbingTransportedFamily e he t
local notation "J" t => curveJacobian (GaloisCurveCover.C (D t))
local notation "Copy" => SignedCopies support (Expansion.weight expansion)

set_option maxHeartbeats 400000 in
/-- The algebraic numerator of the selected block on a transported cover.
Source: `curveJacobianIntegralDeckSum` and `cyclotomicCoefficient`. -/
def numerator (t : ↥(Slit e)) (b : support) : Hom (J t) (J t) :=
  let a := cyclotomicCoefficient (expansion.subgroup b.val) (expansion.character b.val)
  let f := curveJacobianIntegralDeckSum (D t).C a
    (curveJacobianAlgebraicDeck (D t).C (D t).holomorphic_action)
  ⟨f.hom, f.isMonHom⟩

example (t : ↥(Slit e)) (k : Copy) : Hom (J t) (J t) := numerator e he t k.1

/-- The fixed order of the signed occurrences.
Source: `signedCopies_ordered_complements` and its finite enumeration. -/
def occurrenceOrder : Fin (Fintype.card Copy) ≃ Copy :=
  (Fintype.equivFin Copy).symm

example : Fin (Fintype.card Copy) ≃ Copy := occurrenceOrder

/-- The complementary embedded factor on the transported Jacobian.
Source: the scheme image of `projectorDifference`. -/
def complement (t : ↥(Slit e)) (k : Copy) : Subvariety (J t) :=
  imageSubvariety (projectorDifference (numerator e he t k.1) (Nat.card (expansion.subgroup k.1.val)))

example (t : ↥(Slit e)) (k : Copy) : Subvariety (J t) := complement e he t k

/-- The ordered projection with the prescribed connected point kernel.
Source: `exists_quotient_geometry`, applied to the complement in signed-copy order. -/
def projection (t : ↥(Slit e)) (j : Fin (Fintype.card Copy)) :
    Projection (complement e he t (occurrenceOrder j)) :=
  latticeQuotientProjection (complement e he t (occurrenceOrder j))

example (t : ↥(Slit e)) (j : Fin (Fintype.card Copy)) : Variety :=
  (projection e he t j).Q


end HodgeLean.Foundations.Program.G34Native.MarkedJacobianQuotient
