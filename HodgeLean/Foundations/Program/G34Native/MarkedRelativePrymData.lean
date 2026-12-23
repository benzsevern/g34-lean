module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymDataProofs

/-! Implications from an open neighbourhood of zero, a flat equivariant period action,
and compatible selected torus presentations to marked relative Prym inputs. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
/-- Scale the punctured polydisc into an open neighbourhood of zero while preserving the positive slit.
Source: Schmid, Invent. Math. 22 (1973), §4; `boundary_positiveSlit` and `e1_cover`. -/
public theorem scaled_punctured_positiveSlit_chart
    {n : ℕ} (W : TopologicalSpace.Opens (Fin n → ℂ)) (hW0 : (0 : Fin n → ℂ) ∈ W) :
    ∃ r : ℝ, 0 < r ∧
      (∀ b : boundary_punctured n, (∀ k, 0 < (b.val k).re) →
        (fun k ↦ (r : ℂ) * b.val k) ∈
          ((W ⊓ boundary_positiveSlit n : TopologicalSpace.Opens (Fin n → ℂ)) :
            Set (Fin n → ℂ))) ∧
      ∃ reference : ℍ, ∀ k, 0 < ((boundary_cover n (fun _ ↦ reference)).val k).re :=
  scaled_punctured_positiveSlit_chart_aux W hW0

set_option maxHeartbeats 400000 in
example
    {n : ℕ} (W : TopologicalSpace.Opens (Fin n → ℂ)) (hW0 : (0 : Fin n → ℂ) ∈ W) :
    ∃ r : ℝ, 0 < r ∧
      (∀ b : boundary_punctured n, (∀ k, 0 < (b.val k).re) →
        (fun k ↦ (r : ℂ) * b.val k) ∈
          ((W ⊓ boundary_positiveSlit n : TopologicalSpace.Opens (Fin n → ℂ)) :
            Set (Fin n → ℂ))) ∧
      ∃ reference : ℍ, ∀ k, 0 < ((boundary_cover n (fun _ ↦ reference)).val k).re :=
  scaled_punctured_positiveSlit_chart W hW0

set_option maxHeartbeats 400000 in
/-- Form the two integral group-ring operators from the same flat action on the ambient periods.
Source: G34 v1.5, Definition 3.2 and Lemma 3.3; `printedQuadraticCoefficient_commutes`. -/
public theorem marked_period_operators_of_flat_action
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) g (x : L.fiber b),
      L.transport path (ρ b g x) = ρ c g (L.transport path x))
    (hequiv : ∀ b hb g x, ambient b hb (ρ b g x) =
      curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) :
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) :=
  marked_period_operators_of_flat_action_aux s r hmem L ambient ρ hflat hequiv

set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) g (x : L.fiber b),
      L.transport path (ρ b g x) = ρ c g (L.transport path x))
    (hequiv : ∀ b hb g x, ambient b hb (ρ b g x) =
      curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) :
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) :=
  marked_period_operators_of_flat_action s r hmem L ambient ρ hflat hequiv

set_option maxHeartbeats 400000 in
/-- Compare the marked torus VHS with the selected sixfold using the same saturated period marking.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§1.2–1.4, 2.2, 4.1–4.2;
`sixfold_markedHodgeOne` and `sixfold_markedDualForm`. -/
public theorem selectedFactor_vhs_comparisons
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hFpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      F b = ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom))
    (hQpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      Q b = (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap)
    (compare : ∀ b hb, b2b_dual (H.fiber b) ≃ₗ[ℚ]
      HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1)
    (hperiod : ∀ b hb x l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) (compare b hb x) (e b hb l) = x l) :
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (s ⟨_, hmem b hb⟩))) ∧
    (∀ b hb x y,
      let k := s ⟨_, hmem b hb⟩
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) :=
  selectedFactor_vhs_comparisons_aux s r hmem H F Q h e hFpull hQpull compare hperiod

set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hFpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      F b = ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom))
    (hQpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      Q b = (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap)
    (compare : ∀ b hb, b2b_dual (H.fiber b) ≃ₗ[ℚ]
      HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1)
    (hperiod : ∀ b hb x l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) (compare b hb x) (e b hb l) = x l) :
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (s ⟨_, hmem b hb⟩))) ∧
    (∀ b hb x y,
      let k := s ⟨_, hmem b hb⟩
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) :=
  selectedFactor_vhs_comparisons s r hmem H F Q h e hFpull hQpull compare hperiod

end HodgeLean.Foundations.Program.G34Native
