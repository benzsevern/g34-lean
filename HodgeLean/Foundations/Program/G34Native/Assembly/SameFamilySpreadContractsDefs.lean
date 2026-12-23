module

public import HodgeLean.Foundations.Program.G34Native.Assembly.Top
public import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilySpread
/-! # Same-family incidence and retained transport contracts

Implication from a relative Hilbert realization and the marked retained return.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold BigOperators UpperHalfPlane
open Filter Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local macro "V(" m:term ")" : term => `(HQ ((F).univ $m).X (2 * f1_weilDegree ((F).univ $m)))
local macro "D(" m:term ")" : term => `(f1_weilDegree ((F).univ $m))
local notation "Polys" => {p : Polynomial ℚ // Polynomial.natDegree p = 4}

local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- Forward coverage by a resolved word over the same base point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ResolvedClassCoverage {S W Index : Type} {N : Index → Type}
    (effective : S → Set W) (projection : ∀ i, N i → S) (label : ∀ i, N i → W) : Prop :=
  ∀ m v, v ∈ effective m → ∃ i, ∃ p : N i, projection i p = m ∧ label i p = v

example : Spread.ResolvedClassCoverage (fun _ : Unit ↦ ({0} : Set ℚ))
    (fun _ : Unit ↦ id (α := Unit)) (fun _ (_ : Unit) ↦ 0) :=
  fun _ _ hv ↦ ⟨(), (), rfl, (Set.mem_singleton_iff.mp hv).symm⟩

/-- The class of a restricted Hilbert word at the chosen origin is the indicated nonzero label.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.NonzeroRestrictedWordLabel {W : Type} [Zero W] (computed label : W) : Prop :=
  label = computed ∧ label ≠ 0

example : Spread.NonzeroRestrictedWordLabel (1 : ℚ) 1 :=
  ⟨rfl, one_ne_zero⟩

/-- Data common to the actual boundary incidence supplier and its consumer.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
structure Spread.ActualIncidenceData where
  localSystem : d1_LocalSystem B
  marking : ∀ m, V(m) ≃ₗ[ℚ] localSystem.fiber m
  originPath : ∀ m, Path.Homotopic.Quotient m origin
  moduli : Over (Spec ↧ℂ)
  relativeA : RelativeAbelianScheme moduli.left
  q : B → ComplexPoint moduli
  fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X
  hilbertSpace : ∀ P : Polynomial ℚ, P.natDegree = 4 → Over moduli.left
  universalIdeal : ∀ P hP, (pullback relativeA.total.hom (hilbertSpace P hP).hom).IdealSheafData
  index : Type
  countableIndex : Countable index
  resolution : index → Type
  projection : ∀ i, resolution i → B
  label : ∀ i, resolution i → localSystem.fiber origin
  length : index → ℕ
  polynomial : ∀ i, Fin (length i) → Polys
  resolvedSource : index → Over (Spec ↧ℂ)
  resolvedProjection : ∀ i, resolvedSource i ⟶ moduli
  resolvedPoint : ∀ i, resolution i → ComplexPoint (resolvedSource i)
  slot : ∀ i j, (resolvedSource i).left ⟶
    (hilbertSpace (polynomial i j).val (polynomial i j).property).left
  pointOverOrbit : ∀ i p, Point.map (resolvedProjection i) (resolvedPoint i p) = q (projection i p)
  slotOverBase : ∀ i j, slot i j ≫ (hilbertSpace (polynomial i j).val (polynomial i j).property).hom =
    (resolvedProjection i).left

/-- Read a class in the frame obtained from the selected paths to the actual origin.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ActualIncidenceData.frame (A : Spread.ActualIncidenceData) (m : B) :
    V(m) ≃ₗ[ℚ] A.localSystem.fiber origin :=
  (A.marking m).trans (A.localSystem.transport (A.originPath m))

example (A : Spread.ActualIncidenceData) (m : B) :
    A.frame m = (A.marking m).trans (A.localSystem.transport (A.originPath m)) := rfl

set_option maxHeartbeats 400000 in
/-- Compute the transported class from the ideals restricted along the algebraic slots.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ActualIncidenceData.wordClass (A : Spread.ActualIncidenceData)
    (i : A.index) (p : A.resolution i) : A.localSystem.fiber origin :=
  A.frame (A.projection i p)
    (∑ j : Fin (A.length i),
      let m := A.projection i p
      let J := Spread.sameFamilyRestrictedIdeal A.fibreIso A.hilbertSpace A.universalIdeal
        (p := A.polynomial i j)
        (Spread.sameFamilyResolvedPoint (A.resolvedProjection i) (A.resolvedPoint i p) (A.slot i j)
          (A.pointOverOrbit i p) (A.slotOverBase i j))
      Top.restrictedHilbertClass ((F).univ m).X D(m) J)

example (A : Spread.ActualIncidenceData) (i : A.index) (p : A.resolution i)
    (h : A.length i = 0) : A.wordClass i p = 0 := by
  have : IsEmpty (Fin (A.length i)) := h ▸ (inferInstance : IsEmpty (Fin 0))
  unfold Spread.ActualIncidenceData.wordClass
  rw [Finset.sum_of_isEmpty, map_zero]

/-- Coverage by computed labels, with a nonzero word over the specified origin.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ResolvedIncidenceContract {S W Index : Type} [Zero W] {N : Index → Type}
    (effective : S → Set W) (projection : ∀ i, N i → S)
    (computed label : ∀ i, N i → W) (baseOrigin : S) : Prop :=
  (∀ i p, label i p = computed i p) ∧
    Spread.ResolvedClassCoverage effective projection label ∧
    ∃ i p, projection i p = baseOrigin ∧ Spread.NonzeroRestrictedWordLabel (computed i p) (label i p)

example :
    Spread.ResolvedIncidenceContract (fun _ : Unit ↦ ({1} : Set ℚ))
      (fun _ : Unit ↦ id (α := Unit)) (fun _ _ ↦ 1) (fun _ _ ↦ 1) () :=
  ⟨fun _ _ ↦ rfl, fun _ _ hv ↦ ⟨(), (), rfl, (Set.mem_singleton_iff.mp hv).symm⟩,
    (), (), rfl, rfl, one_ne_zero⟩

set_option maxHeartbeats 400000 in
/-- The retained class of a word of Hilbert points over the orbit point of a boundary fibre.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ActualIncidenceData.hilbertWordClass (A : Spread.ActualIncidenceData) (m : B)
    {ℓ : ℕ} (P : Fin ℓ → Polys)
    (h : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P j).val (P j).property) (A.q m)) : V(m) :=
  ∑ j, Top.restrictedHilbertClass ((F).univ m).X D(m)
    (Spread.sameFamilyRestrictedIdeal A.fibreIso A.hilbertSpace A.universalIdeal (p := P j) (h j))

example (A : Spread.ActualIncidenceData) (m : B) (P : Fin 0 → Polys)
    (h : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P j).val (P j).property) (A.q m)) :
    A.hilbertWordClass m P h = 0 :=
  Finset.sum_of_isEmpty _

/-- Class-level Hilbert law (representability on fibre cycles): the retained class of every
ideal sheaf on a boundary fibre is the class of a word of Hilbert points over its orbit point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ActualIncidenceData.RepresentsFibreIdeals (A : Spread.ActualIncidenceData) : Prop :=
  ∀ m (J : ((F).univ m).X.left.IdealSheafData), ∃ (ℓ : ℕ) (P : Fin ℓ → Polys)
    (h : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P j).val (P j).property) (A.q m)),
    Top.restrictedHilbertClass ((F).univ m).X D(m) J = A.hilbertWordClass m P h

set_option maxHeartbeats 400000 in
/-- The retained class of the prime ideal of a point of Weil codimension on a boundary fibre is
its fundamental component class.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
theorem Spread.restrictedHilbertClass_prime (m : B) (x : ((F).univ m).X.left)
    (hx : Order.coheight x = D(m)) :
    Top.restrictedHilbertClass ((F).univ m).X D(m) (ccm3_primeIdeal ((F).univ m).X.left x) =
      cycleComponentSheafClass ((F).univ m).X x hx := by
  rw [Top.restrictedHilbertClass, codimensionFundamentalCycle_primeIdeal x hx,
    cycleClassOnCyclesOfComponents_single, one_zsmul]

set_option maxHeartbeats 400000 in
/-- Representability computes the class of a prime fibre cycle: the fundamental class of an
integral subvariety of Weil codimension is the class of a Hilbert word over its orbit point. -/
example (A : Spread.ActualIncidenceData) (hA : A.RepresentsFibreIdeals) (m : B)
    (x : ((F).univ m).X.left) (hx : Order.coheight x = D(m)) :
    ∃ (ℓ : ℕ) (P : Fin ℓ → Polys)
      (h : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P j).val (P j).property) (A.q m)),
      cycleComponentSheafClass ((F).univ m).X x hx = A.hilbertWordClass m P h := by
  obtain ⟨ℓ, P, h, hP⟩ := hA m (ccm3_primeIdeal ((F).univ m).X.left x)
  exact ⟨ℓ, P, h, (Spread.restrictedHilbertClass_prime m x hx).symm.trans hP⟩

/-- Class-level Hilbert law (resolution of words): every word of Hilbert points over an orbit
point has its transported class computed at a resolution point over the same base point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def Spread.ActualIncidenceData.ResolvesHilbertWords (A : Spread.ActualIncidenceData) : Prop :=
  ∀ m (ℓ : ℕ) (P : Fin ℓ → Polys)
    (h : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P j).val (P j).property) (A.q m)),
    ∃ i, ∃ p : A.resolution i, A.projection i p = m ∧
      A.wordClass i p = A.frame m (A.hilbertWordClass m P h)

/-- Resolution of the empty word computes a resolution point over every base point whose
transported word class is zero. -/
example (A : Spread.ActualIncidenceData) (hA : A.ResolvesHilbertWords) (m : B) :
    ∃ i, ∃ p : A.resolution i, A.projection i p = m ∧ A.wordClass i p = 0 := by
  obtain ⟨i, p, hp, hw⟩ := hA m 0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  refine ⟨i, p, hp, hw.trans ?_⟩
  rw [Spread.ActualIncidenceData.hilbertWordClass, Finset.sum_of_isEmpty, map_zero]

/-- The class-level laws of the marked Hilbert realization that the Top application consumes:
the label law, representability on fibre cycles and resolution of words. They constrain only
classes, not the Hilbert schemes themselves.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
structure Spread.ActualIncidenceData.Canonical (A : Spread.ActualIncidenceData) : Prop where
  label_eq : ∀ i p, A.label i p = A.wordClass i p
  represents : A.RepresentsFibreIdeals
  resolves : A.ResolvesHilbertWords

/-- At a realization with the class-level laws, every base point carries a resolution point
with label zero, the image of the empty word. -/
example (A : Spread.ActualIncidenceData) (hA : A.Canonical) (m : B) :
    ∃ i, ∃ p : A.resolution i, A.projection i p = m ∧ A.label i p = 0 := by
  obtain ⟨i, p, hp, hw⟩ := hA.resolves m 0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  refine ⟨i, p, hp, (hA.label_eq i p).trans (hw.trans ?_)⟩
  rw [Spread.ActualIncidenceData.hilbertWordClass, Finset.sum_of_isEmpty, map_zero]

/-- Forward incidence at a supplied realization: the type of `hRelative` at that instance.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def g34_same_family_incidence_at (A : Spread.ActualIncidenceData) : Prop :=
  Spread.ResolvedClassCoverage (f1_fibreClasses (F).univ A.frame) A.projection A.label

example (A : Spread.ActualIncidenceData) (h : g34_same_family_incidence_at A) (m : B) :
    ∃ i, ∃ p : A.resolution i, A.projection i p = m ∧ A.label i p = 0 :=
  h m 0 ⟨0, (f1_effectiveClasses _ _).zero_mem, map_zero _⟩

/-- A nonzero computed word over the actual origin at a supplied realization.
Actual-family nonvacuity is not checked; only the model case.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
def g34_same_family_origin_word_at (A : Spread.ActualIncidenceData) : Prop :=
  ∃ i, ∃ p : A.resolution i, A.projection i p = origin ∧
    Spread.NonzeroRestrictedWordLabel (A.wordClass i p) (A.label i p)

example (A : Spread.ActualIncidenceData) (hcov : g34_same_family_incidence_at A)
    (horigin : g34_same_family_origin_word_at A) (hA : A.Canonical) :
    Spread.ResolvedIncidenceContract (f1_fibreClasses (F).univ A.frame)
      A.projection A.wordClass A.label origin :=
  ⟨hA.label_eq, hcov, horigin⟩

section RetainedTransport

open MarkedReferencePrymEndpoint (boundaryAnchor)

set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j

set_option maxHeartbeats 400000 in
/-- The scalar extension law on the retained degree-one return, read through the Appendix A
marking and the left mark of the pins consumed by Top.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source). -/
def Spread.RetainedTransportLaw {slitPin : G34SlitComparisonPin}
    {curvePin : G34CurvePeriodMarkPin slitPin} (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (action : Fin 17 → Module.End ℂ ((D).variation.L.cFiber (ref))) : Prop :=
  ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      action j ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j))

set_option maxHeartbeats 400000 in
/-- The transport law evaluates the action on an embedded vector as the embedded vector minus
the embedded image of the logarithm matrix. -/
example {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (action : Fin 17 → Module.End ℂ ((D).variation.L.cFiber (ref)))
    (h : Spread.RetainedTransportLaw appendixPin action) (j : Fin 17)
    (hrational : ∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
        Matrix.toLin' (g34b_N j) (appendixPin.marking x)) (v : Fin 4 ⊕ Fin 4 → ℂ) :
    action j (appendixPin.leftEmbed v) =
      appendixPin.leftEmbed v - appendixPin.leftEmbed (Matrix.toLin' M(j) v) := by
  have hv : action j (appendixPin.leftEmbed v) =
      appendixPin.leftEmbed ((1 - Matrix.toLin' M(j)) v) :=
    LinearMap.congr_fun (h j hrational) v
  exact hv.trans (map_sub appendixPin.leftEmbed v (Matrix.toLin' M(j) v))

set_option maxHeartbeats 400000 in
/-- Specialize the transport law to the literal retained returns of the slit pin.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source). -/
def g34_retained_transport_at {slitPin : G34SlitComparisonPin}
    {curvePin : G34CurvePeriodMarkPin slitPin} (appendixPin : G34PhiAppendixCellPin slitPin curvePin) :
    Prop :=
  Spread.RetainedTransportLaw appendixPin (fun j ↦ (T(j)).baseChange ℂ)

set_option maxHeartbeats 400000 in
example {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (h : g34_retained_transport_at appendixPin) (j : Fin 17)
    (hrational : ∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
        Matrix.toLin' (g34b_N j) (appendixPin.marking x)) :
    (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)) :=
  h j hrational

end RetainedTransport

#print axioms Spread.restrictedHilbertClass_prime
#print axioms g34_same_family_incidence_at
#print axioms g34_retained_transport_at

end HodgeLean.Foundations.Program.G34Native
