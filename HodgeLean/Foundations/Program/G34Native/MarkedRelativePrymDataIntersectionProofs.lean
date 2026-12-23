module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData
public import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorPolarization

/-! Proof of the selected Prym VHS comparison from the ambient intersection form. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
/-- Compare the selected VHS using the intersection form restricted to the saturated lattice.
Source: `selectedFactor_vhs_comparisons` and `saturatedProjectorMarkOfAmbient_intersection`. -/
public theorem selectedFactor_vhs_comparisons_of_ambient_intersection_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (sat : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (source : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hintersection : ∀ b hb x y,
      (Factor (s ⟨_, hmem b hb⟩)).intersection
        (ambient b hb x) (ambient b hb y) = source b x y)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) :
    let Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b) := fun b ↦
      let inclusion := (b63l_saturation (LinearMap.range (a b))).subtype ∘ₗ
        (sat b).toIntLinearEquiv.toLinearMap
      (source b).compl₁₂ inclusion inclusion
    let mark : ∀ b hb, H.fiber b ≃+
        (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) :=
      fun b hb ↦
        let k := s ⟨_, hmem b hb⟩
        let P := Factor k
        (sat b).trans (saturatedProjectorMarkOfAmbient (a b)
          (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
          P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb)).toAddEquiv
    ∀ (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (hFpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      F b = ((Factor k).filtration (Cover k)).comap (b2_cplxMap (mark b hb).toAddMonoidHom))
    (compare : ∀ b hb, b2b_dual (H.fiber b) ≃ₗ[ℚ]
      HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1)
    (hperiod : ∀ b hb x l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) (compare b hb x) (mark b hb l) = x l),
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (s ⟨_, hmem b hb⟩))) ∧
    (∀ b hb x y,
      let k := s ⟨_, hmem b hb⟩
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) := by
  intro Q mark h hFpull compare hperiod
  refine selectedFactor_vhs_comparisons s r hmem H F Q h mark hFpull ?_ compare hperiod
  intro b hb
  let k := s ⟨_, hmem b hb⟩
  let P := Factor k
  exact saturatedProjectorMarkOfAmbient_intersection (a b)
    (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
    P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb)
    (source b) P.intersection (hintersection b hb) (sat b)

#print axioms selectedFactor_vhs_comparisons_of_ambient_intersection_aux

end HodgeLean.Foundations.Program.G34Native
