module
-- shake: keep-all

import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedPeriodComparison

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (periods : ∀ (r : ℝ)
      (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
        (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
      b hb, H.fiber b ≃+ b2_abelianLattice ((Family).fiber (s ⟨_, hmem b hb⟩)).X) :
    True := by
  obtain ⟨r, hr, hmem, reference, hreference⟩ := scaled_punctured_positiveSlit_chart W hW0
  have := marked_relative_prym_integral_data s r hr hmem H F Q h
    (periods r hmem) reference hreference
  trivial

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
    True := by
  obtain ⟨a, j, ha, hj, hcomm, hprojector, _⟩ :=
    marked_period_operators_of_flat_action s r hmem L ambient ρ hflat hequiv
  have := marked_relative_prym_lattice s r hmem L a j ha hj hcomm ambient hprojector
  trivial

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
    (hr : 0 < r)
    (periods : ∀ b hb, H.fiber b ≃+ b2_abelianLattice
      ((Family).fiber (s ⟨_, hmem b hb⟩)).X)
    (reference : ℍ)
    (hreference : ∀ k, 0 < ((boundary_cover 17 (fun _ ↦ reference)).val k).re)
    (hmark : ∀ b hb (v : HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1) l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) v (e b hb l) =
        b63g4_periodEval ((Family).fiber k).X (periods b hb l) v) :
    ∃ D : MarkedDiagonalIntegralData W s,
      D.radius = r ∧ D.reference = reference ∧
      D.variation = b2b_vhs (Fin 17 → ℂ) H F Q h := by
  obtain ⟨compare, heval, assemble⟩ :=
    marked_relative_prym_integral_data s r hr hmem H F Q h periods reference hreference
  have hperiod (b) (hb) (x : b2b_dual (H.fiber b)) (l : H.fiber b) :
      (Factor (s ⟨_, hmem b hb⟩)).h1 (Cover (s ⟨_, hmem b hb⟩))
        (compare b hb x) (e b hb l) = x l :=
    (hmark b hb (compare b hb x) l).trans (heval b hb x l)
  obtain ⟨hF, hQ⟩ :=
    selectedFactor_vhs_comparisons s r hmem H F Q h e hFpull hQpull compare hperiod
  obtain ⟨D, hD, href, hV, _⟩ := assemble hF hQ
  exact ⟨D, hD, href, hV⟩

open HodgeLean.Foundations.Program

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
/-- The continued retained lattice has an equivariant period marking into the selected
printed cover, and this same marking compares the two intersection forms.
Source: `curvePeriodContinuation_flat` and `markedPlumbing_retainedPeriodComparison`. -/
public theorem markedPlumbing_retainedLatticeInputs
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    ∀ (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x),
    let P := fun b ↦ (b6m_period_comparison (D b).C).choose
    let L := curvePeriodContinuation D P move hid hcomp
    let ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b) :=
      fun b ↦ curvePeriodLinearAction (D b)
    (∀ {b c} (p : Path.Homotopic.Quotient b c) g (x : L.fiber b),
      L.transport p (ρ b g x) = ρ c g (L.transport p x)) ∧
    ∃ ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ]
        b3_periodLattice ℂ (Cover (markedPlumbingSlitIndex e he ⟨_, hmem b hb⟩)).C,
      (∀ b hb g x, ambient b hb (ρ b g x) =
        curvePeriodAction (Cover (markedPlumbingSlitIndex e he ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
      ∀ b hb (Q : LinearMap.BilinForm ℤ (L.fiber b))
        (R : LinearMap.BilinForm ℤ
          (b3_periodLattice ℂ (Cover (markedPlumbingSlitIndex e he ⟨_, hmem b hb⟩)).C)),
        b3_IsIntersectionForm ℂ Q → b3_IsIntersectionForm ℂ R →
        ∀ x y, R (ambient b hb x) (ambient b hb y) = Q x y := by
  intro t D move hid hcomp hdeck P L ρ
  refine ⟨curvePeriodContinuation_flat D P
    (fun b ↦ (b6m_period_comparison (D b).C).choose_spec) move hid hcomp hdeck, ?_⟩
  let MarkAt (b : boundary_punctured 17) (u : ↥(Slit e)) : Prop :=
    let S := markedPlumbingSelectedCover e he u
    ∃ M : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ S.C,
      (∀ g x, M (ρ b g x) = curvePeriodAction S g (M x)) ∧
      ∀ (Q : LinearMap.BilinForm ℤ (L.fiber b))
        (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ S.C)),
        b3_IsIntersectionForm ℂ Q → b3_IsIntersectionForm ℂ R →
        ∀ x y, R (M x) (M y) = Q x y
  have hmark (b : boundary_punctured 17) : MarkAt b (t b) := by
    obtain ⟨E, _, hE, hQ⟩ := markedPlumbing_retainedPeriodComparison e he (t b)
    exact ⟨retainedCoverPeriodMark (C := D b) (D := markedPlumbingSelectedCover e he (t b)) E,
      hE, hQ⟩
  have hslit (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
      MarkAt b ⟨_, hmem b hb⟩ :=
    Eq.mp (congrArg (MarkAt b) (dif_pos hb : t b = ⟨_, hmem b hb⟩)) (hmark b)
  exact ⟨fun b hb ↦ (hslit b hb).choose,
    fun b hb ↦ (hslit b hb).choose_spec.1, fun b hb ↦ (hslit b hb).choose_spec.2⟩

#print axioms markedPlumbing_retainedLatticeInputs

end HodgeLean.Foundations.Program.G34Native
