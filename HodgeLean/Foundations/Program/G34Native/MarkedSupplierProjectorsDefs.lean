module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.OccurringBrauerCoordinates
public import HodgeLean.Foundations.Library.Representation.SupplierBrauerInduction
public import HodgeLean.Foundations.Library.Representation.SupplierIrreducibleSimple
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveProjector
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

noncomputable section
open CategoryTheory HodgeLean.Papers
open scoped TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

attribute [local instance] Classical.decEq Fintype.ofFinite

/-- An integral Brauer expansion of the printed reflection character.
Source: Serre, Linear Representations of Finite Groups, §10.5, Theorem 20. -/
structure Expansion where
  size : ℕ
  subgroup : Fin size → Subgroup PrintedReflectionGroup
  character : (b : Fin size) → subgroup b →* ℂˣ
  weight : Fin size → ℤ
  identity : ∀ g, (FDRep.of printedRepresentation).character g =
    ∑ b, (weight b : ℂ) * papersIndCF (subgroup b) (papersLinChar (character b)) g

/-- Select the expansion of the actual printed character once for the whole family.
Source: `supplier_brauer_decomposition_aux` and `printedRepresentation_irreducible`. -/
def expansion : Expansion := by
  have hex : Nonempty Expansion := by
    obtain ⟨N, H, χ, n, _, h⟩ := supplier_brauer_decomposition_aux
      (FDRep.of printedRepresentation)
      (supplier_simple_of_irreducible _ printedRepresentation_irreducible)
    exact ⟨⟨N, H, χ, n, h⟩⟩
  exact Classical.choice hex

example (g : PrintedReflectionGroup) :
    (FDRep.of printedRepresentation).character g =
      ∑ b, (expansion.weight b : ℂ) *
        papersIndCF (expansion.subgroup b) (papersLinChar (expansion.character b)) g :=
  expansion.identity g

/-- The complexified action on the integral periods of a retained cover.
Source: `curvePeriodAction` and tensor extension of the action. -/
def periodRep {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) :
    Representation ℂ G (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C) where
  toFun := b4_cplxAct ℂ
  map_one' := by
    change b2_cplxMap (b4_latticeAct ℂ (C := D.C) 1) = LinearMap.id
    rw [b4_latticeAct_one D.holomorphic_action, b2_cplxMap_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul c x =>
      change c ⊗ₜ[ℤ] b4_latticeAct ℂ (g * h) x =
        c ⊗ₜ[ℤ] b4_latticeAct ℂ g (b4_latticeAct ℂ h x)
      rw [b4_latticeAct_mul D.holomorphic_action]
      rfl
    | add x y hx hy => simp only [map_add, Module.End.mul_apply, hx, hy]

example {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) (g : G) :
    periodRep D g = b4_cplxAct ℂ (C := D.C) g := rfl

/-- The actual period representation at a marked cover, as a finite-dimensional object.
Source: `b3_periodLattice_finite` and `periodRep`. -/
def markedPeriodFDRep (s : PrintedCoverIndex) : FDRep ℂ PrintedReflectionGroup :=
  let D := markedPrintedGeometricPrymFamily.cover s
  letI : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
  FDRep.of (periodRep D)

example (s : PrintedCoverIndex) (g : PrintedReflectionGroup) :
    (markedPeriodFDRep s).ρ g =
      b4_cplxAct ℂ (C := (markedPrintedGeometricPrymFamily.cover s).C) g := rfl

/-- The actual subgroup-character multiplicity on the marked cover.
Source: `papersMult` and `markedPrintedGeometricPrymFamily_cover`. -/
def rank (s : PrintedCoverIndex) (b : Fin expansion.size) : ℕ :=
  papersMult (expansion.subgroup b) (markedPeriodFDRep s) (expansion.character b)

example (s : PrintedCoverIndex) (b : Fin expansion.size) :
    rank s b = Module.finrank ℂ
      (papersLinRep (expansion.character b) ⟶
        papersResRep (expansion.subgroup b) (markedPeriodFDRep s)) := rfl

/-- The nonzero signed terms with nonreal order and positive reference rank.
Source: G34 v1.5, Theorem 5.1, removal of terms of order at most two and zero multiplicity. -/
def support : Finset (Fin expansion.size) :=
  Finset.univ.filter fun b =>
    expansion.weight b ≠ 0 ∧ 3 ≤ orderOf (expansion.character b) ∧ 0 < rank printedCoverBase b

example (b : Fin expansion.size) (hb : b ∈ support) : 0 < rank printedCoverBase b :=
  ((Finset.mem_filter.mp hb).2).2.2

/-- The numerator of the primitive cyclic projector, extended by zero off the subgroup.
Source: Serre, Linear Representations of Finite Groups, §6, central idempotents;
Ramanujan's divisor formula for the sum of primitive roots. -/
def cyclotomicCoefficient {G : Type*} [Group G] (H : Subgroup G)
    (χ : H →* ℂˣ) (g : G) : ℤ := by
  classical
  exact if hg : g ∈ H then
    let m := orderOf χ
    ∑ d ∈ m.divisors, if χ ⟨g, hg⟩ ^ (m / d) = 1 then
      (d : ℤ) * ArithmeticFunction.moebius (m / d) else 0
  else 0

example {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ)
    (g : G) (hg : g ∉ H) : cyclotomicCoefficient H χ g = 0 := by
  simp only [cyclotomicCoefficient, dif_neg hg]

/-- The identity in the occurring integral and mod-two coordinates.
The free coordinates record both orientations of each conjugate pair.
Source: G34 v1.5, Theorem 5.1; `supplier_integral_brauer` and `supplier_positive_certificate`. -/
def RetainedIdentity (s : PrintedCoverIndex) : Prop :=
  let W := markedPeriodFDRep s
  let τ (i : OccurringCharacterIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup i.val
  let τbar (i : OccurringCharacterIndex W.ρ) :=
    simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate PrintedReflectionGroup i.val)
  let η (j : OccurringQuaternionicIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup j.val.val
  supplierIntegralCharacter τ τbar η (FDRep.of printedRepresentation) =
    ∑ b ∈ support, expansion.weight b • papersA τ τbar η
      (expansion.subgroup b) (expansion.character b)

example (s : PrintedCoverIndex) (h : RetainedIdentity s) :
    let W := markedPeriodFDRep s
    let τ (i : OccurringCharacterIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup i.val
    let τbar (i : OccurringCharacterIndex W.ρ) :=
      simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate PrintedReflectionGroup i.val)
    let η (j : OccurringQuaternionicIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup j.val.val
    supplierIntegralCharacter τ τbar η (FDRep.of printedRepresentation) =
      ∑ b ∈ support, expansion.weight b • papersA τ τbar η
        (expansion.subgroup b) (expansion.character b) :=
  h

end HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
