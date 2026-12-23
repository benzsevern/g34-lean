module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedOperatorInputs
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualBoundary
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "reference" => boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)

set_option maxHeartbeats 400000 in
private theorem slitPeriodMark
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ)))
    (D : boundary_punctured 17 → GaloisCurveCover PrintedReflectionGroup 20)
    (hiso : ∀ b hb,
      let F := markedPlumbingTransportedFamily e he ⟨_, hmem b hb⟩
      ∃ A : (D b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (D b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x))
    (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
      ∃ M : b3_periodLattice ℂ (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ
          (markedPlumbingSelectedCover e he ⟨_, hmem b hb⟩).C,
        ∀ g x, M (curvePeriodLinearAction (D b) g x) =
          curvePeriodAction (markedPlumbingSelectedCover e he ⟨_, hmem b hb⟩) g (M x) := by
  let t : ↥(Slit e) := ⟨_, hmem b hb⟩
  let F := markedPlumbingTransportedFamily e he t
  have identification := hiso b hb
  dsimp only at identification
  refine Exists.elim identification ?_
  intro A hA
  have input := markedPlumbing_retainedPeriodOperatorInputs e he (fun _ : Unit ↦ t) ()
  dsimp only at input
  refine Exists.elim input ?_
  intro M hM
  let N := retainedCoverPeriodMark (C := D b) (D := F) A
  refine ⟨N.trans M, ?_⟩
  intro g x
  change M (N (curvePeriodAction (D b) g x)) = _
  have hN : N (curvePeriodAction (D b) g x) = curvePeriodAction F g (N x) :=
    retainedCoverPeriodMark_action (C := D b) (D := F) A hA.2 g x
  exact (congrArg M hN).trans (hM g (N x))

set_option maxHeartbeats 400000 in
private theorem slitCoefficient_excludes_zero_one
    {Λ₀ : Type} [AddCommGroup Λ₀] [Module ℤ Λ₀] (k : PrintedCoverIndex)
    (M : Λ₀ ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k).C) :
    ∃ x : Λ₀, M x ≠ 0 ∧
      M ((0 : Module.End ℤ Λ₀) x) ≠ b4_groupEnd ℂ (Factor k).coefficient (M x) ∧
      M ((1 : Module.End ℤ Λ₀) x) ≠ b4_groupEnd ℂ (Factor k).coefficient (M x) := by
  let F := Factor k
  let Λ := F.lattice (Cover k)
  letI : Module.Finite ℤ (b3_periodLattice ℂ (Cover k).C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ (Cover k).C) := b3_periodLattice_free
  letI : Module.Finite ℤ Λ := Module.Finite.of_injective Λ.subtype Subtype.val_injective
  letI : Module.Free ℤ Λ := Module.Free.of_basis
    (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ (Cover k).C)) Λ).2
  let B := Module.finBasisOfFinrankEq ℤ Λ (markedPrintedGeometricPrymFamily.rank k)
  let y := B 0
  have hyval : y.val ≠ 0 := fun hz ↦ B.ne_zero 0 (Subtype.ext hz)
  let x := M.symm y.val
  have hx : M x = y.val := M.apply_symm_apply y.val
  have hact : b4_groupEnd ℂ F.coefficient y.val = F.denominator • y.val :=
    (mem_projectorLattice _ _ _).mp y.property
  have hden : 2 ≤ F.denominator := by
    change 2 ≤ printedPrimitiveDenominator
    rw [printedPrimitiveDenominator]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.pos_of_ne_zero printedCharacterDenominator_ne_zero))
      (Nat.pos_of_ne_zero Fintype.card_ne_zero)
  letI : Module.IsTorsionFree ℤ (b3_periodLattice ℂ (Cover k).C) := inferInstance
  have hn : (F.denominator : ℤ) ≠ 0 := by exact_mod_cast F.denominator_ne_zero
  have hn1 : (F.denominator : ℤ) - 1 ≠ 0 := by omega
  have hvalue : b4_groupEnd ℂ F.coefficient (M x) = (F.denominator : ℤ) • y.val :=
    (congrArg (b4_groupEnd ℂ F.coefficient) hx).trans
      (hact.trans (Nat.cast_smul_eq_nsmul ℤ F.denominator y.val).symm)
  refine ⟨x, hx.trans_ne hyval, ?_, ?_⟩
  · change M 0 ≠ b4_groupEnd ℂ F.coefficient (M x)
    intro hz
    exact smul_ne_zero hn hyval (hvalue.symm.trans (hz.symm.trans (map_zero M)))
  · change M x ≠ b4_groupEnd ℂ F.coefficient (M x)
    intro heq
    have hscaled := (heq.trans hvalue).symm.trans hx
    exact smul_ne_zero hn1 hyval ((sub_smul _ _ _).trans
      (sub_eq_zero.mpr (hscaled.trans (one_smul ℤ y.val).symm)))

set_option maxHeartbeats 400000 in
private def fullPeriodOperatorsResult
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b)) : Prop :=
    ∃ (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
      (a j : ∀ b, Module.End ℤ (L.fiber b)),
      (∀ b hb g x, ambient b hb (ρ b g x) =
        curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) ∧
      (∀ b hb x, a b (a b x) = (Factor (s ⟨_, hmem b hb⟩)).denominator • a b x) ∧
      (∀ b hb x, ambient b hb x ∈ (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) →
        j b (j b x) = (-3 : ℤ) • x) ∧
      (let hb := marked_root_plumbing_reference_pos
       let k := s ⟨_, hmem reference hb⟩
       ∃ x : L.fiber reference,
         ambient reference hb x ≠ 0 ∧
         ambient reference hb ((0 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x) ∧
         ambient reference hb ((1 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x))

set_option maxHeartbeats 400000 in
private theorem transportedSquareEquations
    {Λ : Type} [AddCommGroup Λ] [Module ℤ Λ] (k : PrintedCoverIndex)
    (M : Λ ≃ₗ[ℤ] b3_periodLattice ℂ (Cover k).C) (a j : Module.End ℤ Λ)
    (ha : ∀ x, M (a x) = b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (M x))
    (hj : ∀ x, M (j x) = b4_groupEnd ℂ (C := (Cover k).C) (Factor k).quadratic_coefficient (M x)) :
    (∀ x, a (a x) = (Factor k).denominator • a x) ∧
    (∀ x, M x ∈ (Factor k).lattice (Cover k) → j (j x) = (-3 : ℤ) • x) := by
  let F := Factor k
  let A := b4_groupEnd ℂ (C := (Cover k).C) F.coefficient
  let J := b4_groupEnd ℂ (C := (Cover k).C) F.quadratic_coefficient
  constructor
  · intro x
    apply M.injective
    calc
      M (a (a x)) = A (M (a x)) := ha _
      _ = A (A (M x)) := congrArg A (ha x)
      _ = F.denominator • A (M x) := F.projector_sq (M x)
      _ = F.denominator • M (a x) := congrArg (F.denominator • ·) (ha x).symm
      _ = M (F.denominator • a x) := (map_nsmul M _ _).symm
  · intro x hx
    apply M.injective
    calc
      M (j (j x)) = J (M (j x)) := hj _
      _ = J (J (M x)) := congrArg J (hj x)
      _ = (-3 : ℤ) • M x := F.quadratic_sq ⟨M x, hx⟩
      _ = M ((-3 : ℤ) • x) := (map_zsmul M _ _).symm

set_option maxHeartbeats 400000 in
private theorem slitFlatActionOperators
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) g (x : L.fiber b),
      L.transport path (ρ b g x) = ρ c g (L.transport path x))
    (hmark : ∀ (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re),
      ∃ M : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C,
        ∀ g x, M (ρ b g x) =
          curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (M x)) :
    ∃ ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C,
      (∀ b hb g x, ambient b hb (ρ b g x) =
        curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
      (∃ a j : ∀ b, Module.End ℤ (L.fiber b),
        (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x))) := by
  let ambient (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :=
    (hmark b hb).choose
  have hequiv b hb := (hmark b hb).choose_spec
  exact ⟨ambient, hequiv, marked_period_operators_of_flat_action s r hmem L
    ambient ρ hflat hequiv⟩

set_option maxHeartbeats 400000 in
private theorem fullPeriodOperators
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) g (x : L.fiber b),
      L.transport path (ρ b g x) = ρ c g (L.transport path x))
    (hmark : ∀ (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re),
      ∃ M : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C,
        ∀ g x, M (ρ b g x) =
          curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (M x)) :
    fullPeriodOperatorsResult s r hmem L ρ := by
  obtain ⟨ambient, hequiv, a, j, ha, hj, hcomm, haMark, hjMark⟩ :=
    slitFlatActionOperators s r hmem L ρ hflat hmark
  unfold fullPeriodOperatorsResult
  refine ⟨ambient, a, j, hequiv, ha, hj, hcomm, haMark, hjMark, ?_, ?_, ?_⟩
  · intro b hb
    exact (transportedSquareEquations (s ⟨_, hmem b hb⟩) (ambient b hb)
      (a b) (j b) (haMark b hb) (hjMark b hb)).1
  · intro b hb
    exact (transportedSquareEquations (s ⟨_, hmem b hb⟩) (ambient b hb)
      (a b) (j b) (haMark b hb) (hjMark b hb)).2
  · let hb := marked_root_plumbing_reference_pos
    exact slitCoefficient_excludes_zero_one (s ⟨_, hmem reference hb⟩) (ambient reference hb)


set_option maxHeartbeats 400000 in
private theorem markedPlumbing_fullPeriodOperators_of_slitIdentification
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ)))
    (D : boundary_punctured 17 → GaloisCurveCover PrintedReflectionGroup 20)
    (hiso : ∀ b hb,
      let F := markedPlumbingTransportedFamily e he ⟨_, hmem b hb⟩
      ∃ A : (D b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (D b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x))
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x) :
    let L := curvePeriodContinuation D P move hid hcomp
    let s := markedPlumbingSlitIndex e he
    ∃ (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
      (a j : ∀ b, Module.End ℤ (L.fiber b)),
      (∀ b hb g x, ambient b hb (curvePeriodLinearAction (D b) g x) =
        curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) ∧
      (∀ b hb x, a b (a b x) = (Factor (s ⟨_, hmem b hb⟩)).denominator • a b x) ∧
      (∀ b hb x, ambient b hb x ∈ (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) →
        j b (j b x) = (-3 : ℤ) • x) ∧
      (let hb := marked_root_plumbing_reference_pos
       let k := s ⟨_, hmem reference hb⟩
       ∃ x : L.fiber reference,
         ambient reference hb x ≠ 0 ∧
         ambient reference hb ((0 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x) ∧
         ambient reference hb ((1 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x)) := by
  let L := curvePeriodContinuation D P move hid hcomp
  exact fullPeriodOperators (markedPlumbingSlitIndex e he) r hmem L
    (fun b ↦ curvePeriodLinearAction (D b))
    (curvePeriodContinuation_flat D P hP move hid hcomp hdeck)
    (slitPeriodMark e he r hmem D hiso)

open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open MarkedCompactTotal (printedCommonWindowFamily printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)

set_option maxHeartbeats 400000 in
public theorem markedPlumbing_fullPeriodOperators_actual_aux :
    let hmono := printed_fibre_monodromy_agreement_actual
    let F := printedCommonWindowFamily global_projection_isCoveringMap hmono
    let walks : HasWalks (compactDeck F) :=
      printedCommonWindow_hasWalks global_projection_isCoveringMap hmono
    let move : ∀ {b c : boundary_punctured 17},
        Path.Homotopic.Quotient b c → (centreCover b).C ≃ₜ (centreCover c).C :=
      fun p ↦ compactMove F walks p
    let P := fun b ↦ (b6m_period_comparison (centreCover b).C).choose
    let laws := markedPlumbingActualBoundary_endpointLaws hmono
    let L := curvePeriodContinuation centreCover P move laws.1 laws.2.1
    let s := markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos
    let hmem := marked_root_plumbing_radius_mem markedRootPlumbingExponent
    ∃ (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
      (a j : ∀ b, Module.End ℤ (L.fiber b)),
      (∀ b hb g x, ambient b hb (curvePeriodLinearAction (centreCover b) g x) =
        curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) ∧
      (∀ b hb x, a b (a b x) = (Factor (s ⟨_, hmem b hb⟩)).denominator • a b x) ∧
      (∀ b hb x, ambient b hb x ∈ (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) →
        j b (j b x) = (-3 : ℤ) • x) ∧
      (let hb := marked_root_plumbing_reference_pos
       let k := s ⟨_, hmem reference hb⟩
       ∃ x : L.fiber reference,
         ambient reference hb x ≠ 0 ∧
         ambient reference hb ((0 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x) ∧
         ambient reference hb ((1 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x)) := by
  intro hmono F walks move P laws L s hmem
  exact markedPlumbing_fullPeriodOperators_of_slitIdentification
    markedRootPlumbingExponent marked_root_transported_exponent_pos markedRootPlumbingRadius hmem
    centreCover markedPlumbingActualBoundary_slitIdentification P
    (fun b ↦ (b6m_period_comparison (centreCover b).C).choose_spec)
    move laws.1 laws.2.1 laws.2.2

#print axioms markedPlumbing_fullPeriodOperators_actual_aux

end HodgeLean.Foundations.Program.G34Native
