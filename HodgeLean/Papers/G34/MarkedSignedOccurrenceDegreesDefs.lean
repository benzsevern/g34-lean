module

public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.Library.Algebra.SignedFamilySpan
public import HodgeLean.Foundations.Library.Curves.CyclotomicNumerator
public import HodgeLean.Foundations.Library.Representation.SupplierStandardCyclicMarking
public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
public import HodgeLean.Foundations.Program.G34Native.OrderedSupplierRank
public import HodgeLean.Foundations.Program.G34Native.PrintedNielsenCounts
public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionFinite
public import HodgeLean.Foundations.Program.G34Native.SignedComplementOccurrences
public import HodgeLean.Foundations.Program.G34Native.SignedOccurrenceInputs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Papers.SkeletonG34FiniteDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedOccurrenceSupply

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers HodgeLean.RealDefs
open scoped BigOperators CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

attribute [local instance] Classical.decEq

namespace OrderedSupplierRank

/-- Marked supplier chart for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def chart (b : support) : SupplierChartData PrintedReflectionGroup where
  H := expansion.subgroup b
  m := orderOf (expansion.character b)
  three_le := ((Finset.mem_filter.mp b.property).2).2.1
  χ := supplierStandardCyclicMarking (expansion.subgroup b) (expansion.character b)
  surjective := supplierStandardCyclicMarking_surjective _ _
  classList := List.ofFn (markedPrintedGeometricPrymFamily.cover printedCoverBase).root

example (b : support) : chart b = chart b := rfl

/-- Marked supplier roots for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def roots (s : PrintedCoverIndex) :=
  List.ofFn (markedPrintedGeometricPrymFamily.cover s).root

example (s : PrintedCoverIndex) : roots s = roots s := rfl

/-- Marked supplier exponents for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def exponents (s : PrintedCoverIndex) (b : support) :=
  papersExpsList (chart b).H (chart b).χ (roots s)

example (s : PrintedCoverIndex) (b : support) : exponents s b = exponents s b := rfl

/-- Marked supplier cosetOrbits for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def cosetOrbits (s : PrintedCoverIndex) (b : support) : ℤ :=
  ((roots s).map fun g => Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g)
    (PrintedReflectionGroup ⧸ (chart b).H)))).sum

example (s : PrintedCoverIndex) (b : support) : cosetOrbits s b = cosetOrbits s b := rfl

/-- Marked supplier idx for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def idx (b : support) : ℕ :=
  Nat.card (PrintedReflectionGroup ⧸ (chart b).H)

example (b : support) : idx b = idx b := rfl

/-- Marked supplier genus for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def genus (s : PrintedCoverIndex) (b : support) : ℕ :=
  skelg34_genus (chart b).H (roots s)

example (s : PrintedCoverIndex) (b : support) : genus s b = genus s b := rfl

/-- Marked supplier slots for the retained rows.
Source: G34 v1.5, §4.1 and Lemma 4.2 (checked against source). -/
def slots (s : PrintedCoverIndex) (b : support) : ℤ :=
  ((roots s).length : ℤ) * (idx b : ℤ)

example (s : PrintedCoverIndex) (b : support) : slots s b = slots s b := rfl

end OrderedSupplierRank

namespace MarkedOccurrenceData
/-- Supplier row on the occurring coordinates.
Source: G34 v1.5, Theorem 5.1 (checked against source). -/
def row (s : PrintedCoverIndex) (b : Fin expansion.size) :=
  papersA
    (fun i : OccurringCharacterIndex (markedPeriodFDRep s).ρ =>
      simpleCharacterRep PrintedReflectionGroup i.val)
    (fun i : OccurringCharacterIndex (markedPeriodFDRep s).ρ =>
      simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate PrintedReflectionGroup i.val))
    (fun j : OccurringQuaternionicIndex (markedPeriodFDRep s).ρ =>
      simpleCharacterRep PrintedReflectionGroup j.val.val)
    (expansion.subgroup b) (expansion.character b)

/-- Determinant target on the occurring coordinates.
Source: G34 v1.5, Proposition 4.6, Step 1 (checked against source). -/
def target (s : PrintedCoverIndex) :=
  supplierIntegralCharacter
    (fun i : OccurringCharacterIndex (markedPeriodFDRep s).ρ =>
      simpleCharacterRep PrintedReflectionGroup i.val)
    (fun i : OccurringCharacterIndex (markedPeriodFDRep s).ρ =>
      simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate PrintedReflectionGroup i.val))
    (fun j : OccurringQuaternionicIndex (markedPeriodFDRep s).ρ =>
      simpleCharacterRep PrintedReflectionGroup j.val.val)
    (FDRep.of printedRepresentation)


example (s : PrintedCoverIndex) (b : Fin expansion.size) : row s b = row s b := rfl

example (s : PrintedCoverIndex) : target s = target s := rfl

/-- The Jacobian of the actual marked cover.
Source: G34 v1.5, Proposition 4.6, Step 2 (checked against source). -/
abbrev jac (s : PrintedCoverIndex) : AbelianQuotient.Variety :=
  curveJacobian (markedPrintedGeometricPrymFamily.cover s).C

example (s : PrintedCoverIndex) :
    jac s = curveJacobian (markedPrintedGeometricPrymFamily.cover s).C := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Integral cyclotomic numerator on the marked Jacobian.
Source: G34 v1.5, Proposition 4.6, Step 2 (checked against source). -/
def numerator (s : PrintedCoverIndex) (b : support) :
    AbelianQuotient.Hom (jac s) (jac s) :=
  (markedPrintedGeometricPrymFamily.cover s).cyclotomicNumerator
    (expansion.subgroup b) (expansion.character b)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (s : PrintedCoverIndex) (b : support) :
    numerator s b = (markedPrintedGeometricPrymFamily.cover s).cyclotomicNumerator
      (expansion.subgroup b) (expansion.character b) := rfl

end MarkedOccurrenceData

/-- Occurrence data on one enumeration of signed copies, with the quotient choice
used by the Lean Milne equivariance check.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees
(checked against source). The quotient-choice field records Lean implementation data. -/
structure SignedOccurrenceDegrees {I B L : Type*} [AddCommGroup L]
    (J : I → AbelianQuotient.Variety) (value : B → L) (target : L)
    (f : ∀ s, B → AbelianQuotient.Hom (J s) (J s))
    (order : B → ℕ) (rank : I → B → ℕ) where
  coeff : B →₀ ℤ
  r : ℕ
  e : Fin r ≃ SignedCopies coeff.support (fun b => coeff b)
  S : ∀ s, coeff.support → AbelianQuotient.Subvariety (J s)
  N : ∀ s, SignedCopies coeff.support (fun b => coeff b) → AbelianQuotient.Subvariety (J s)
  q : ∀ s j, AbelianQuotient.Projection (N s (e j))
  m : I → Fin r → ℕ
  sum_eq : (∑ b ∈ coeff.support, coeff b • value b) = target
  image_eq : ∀ s b, S s b = AbelianQuotient.imageSubvariety (f s b)
  complement : ∀ s k, ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S s k.1) (N s k))
  surjective : ∀ s j, Function.Surjective (Point.map (q s j).map.hom)
  kernel_eq : ∀ s j, {x : ComplexPoint (J s).X | Point.map (q s j).map.hom x = 1} =
    Set.range (Point.map (N s (e j)).inclusion.hom)
  degree_eq : ∀ s j, m s j = ((order (e j).1).totient - 1) * rank s (e j).1
  degree_le : ∀ s j, m s j ≤ 2 * TopologicalSpace.dim (q s j).Q.X.left
  even : ∀ s, (∑ j, m s j) % 2 = 0
  quotient_eq : q = (ordered_complement_quotients_of_subvarieties J (fun s j => N s (e j))).choose

example {I B L : Type*} [AddCommGroup L] {J : I → AbelianQuotient.Variety}
    {value : B → L} {target : L} {f order rank}
    (data : SignedOccurrenceDegrees J value target f order rank) (s : I) :
    (∑ j, data.m s j) % 2 = 0 := data.even s

end HodgeLean.Papers.G34
