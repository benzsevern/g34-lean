module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriods
public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs

/-! # The selected Prym periods for the positive-slit comparison -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
-- choice-def: selectedFactorPeriodsOfAmbient_mark characterizes this marking after its leading let binders.
/-- Supply the `factorPeriods` family using the projector of each selected cover.
Source: G34 v1.5, Proposition 3.1 and Lemma 8.2; `saturatedFactorMark`. -/
public noncomputable def selectedFactorPeriodsOfAmbient
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ j, 0 < (b.val j).re) →
      (fun j ↦ (r : ℂ) * b.val j) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor
        (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) :
    ∀ b hb, b63l_saturation (LinearMap.range (a b)) ≃+
      b2_abelianLattice (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (s ⟨_, hmem b hb⟩)).X := by
  intro b hb
  let k := s ⟨_, hmem b hb⟩
  let family := markedPrintedGeometricPrymFamily
  let C := family.cover k
  let P := family.factor k
  let e := Classical.choose (saturatedImageEquivProjectorLattice (a b)
    (b4_groupEnd ℂ (C := C.C) P.coefficient) P.denominator P.denominator_ne_zero
    P.projector_sq (ambient b hb) (ha b hb))
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  exact e.toAddEquiv.trans
    (saturatedFactorMark (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
      P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (by simp))
      (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
      (b3_intersectionForm_isRiemannForm (by simp) P.intersection P.intersection_spec)
      (P.operator C) (P.operator_sq C) (P.operator_preserves C))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Characterize the selected period marking by its inclusion into the ambient lattice.
Source: `saturatedImageEquivProjectorLattice` and `saturatedFactorMark`. -/
public theorem selectedFactorPeriodsOfAmbient_mark_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
        (markedPrintedGeometricPrymFamily.factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
    let k := s ⟨_, hmem b hb⟩
    let C := markedPrintedGeometricPrymFamily.cover k
    let P := markedPrintedGeometricPrymFamily.factor k
    letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
      b3_periodLattice_finite (Module.finrank_self ℂ)
    letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
    ∃ e : b63l_saturation (LinearMap.range (a b)) ≃+ P.lattice C,
      (∀ l, (e l : b3_periodLattice ℂ C.C) = ambient b hb (l : L.fiber b)) ∧
      ∀ l, selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb l =
        saturatedFactorMark (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
          P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (by simp))
          (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
          (b3_intersectionForm_isRiemannForm (by simp) P.intersection P.intersection_spec)
          (P.operator C) (P.operator_sq C) (P.operator_preserves C) (e l) := by
  let k := s ⟨_, hmem b hb⟩
  let C := markedPrintedGeometricPrymFamily.cover k
  let P := markedPrintedGeometricPrymFamily.factor k
  have hex := saturatedImageEquivProjectorLattice (a b)
    (b4_groupEnd ℂ (C := C.C) P.coefficient) P.denominator P.denominator_ne_zero
    P.projector_sq (ambient b hb) (ha b hb)
  refine ⟨(Classical.choose hex).toAddEquiv, ?_, ?_⟩
  · exact Classical.choose_spec hex
  · intro l
    rfl

attribute [irreducible] selectedFactorPeriodsOfAmbient

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Evaluate a preceding lattice marking composed with the selected factor periods.
Source: `AddEquiv.trans_apply` and the lattice marking in `marked_relative_prym_lattice_aux`. -/
public theorem selectedFactorPeriodsOfAmbient_trans_apply_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
        (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re)
    {M : Type*} [AddCommGroup M]
    (e : M ≃+ b63l_saturation (LinearMap.range (a b))) (x : M) :
    (e.trans (selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb)) x =
      selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb (e x) :=
  AddEquiv.trans_apply e (selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb) x

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ j, 0 < (b.val j).re) →
      (fun j ↦ (r : ℂ) * b.val j) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor
        (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) :
    Nonempty (∀ b hb, b63l_saturation (LinearMap.range (a b)) ≃+
      b2_abelianLattice (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (s ⟨_, hmem b hb⟩)).X) :=
  ⟨selectedFactorPeriodsOfAmbient s r hmem L a ambient ha⟩

end HodgeLean.Foundations.Program.G34Native
