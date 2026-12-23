module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCoherenceProofs

@[expose] public section

/-! Implication from a trivialization of the moving punctured base and matching
actual monodromy on reference generators to a common based representation for
the selected marked covers. This is an intermediate input for a relative
holomorphic comparison of the selected Pryms. -/
noncomputable section
open Set HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

namespace CoverConfigurationTrivialization

set_option maxHeartbeats 400000 in
/-- Agreement on a reference presentation gives one representation on the moving
complement, whose restrictions along parameter paths give the actual fibre representations.
Source: Hatcher, Algebraic Topology, §1.1, Proposition 1.5; `peripheral_presentation_hom_ext`,
`based_presentation_reverse`, and `rtc_transport_map`. -/
theorem based_coherence
    {B G : Type} [TopologicalSpace B] [Group G] [Finite G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀)
    (y : (D b₀).puncturedBase) (x : (D b₀).puncturedMap ⁻¹' {y})
    (γ : Fin r → FundamentalGroup (D b₀).puncturedBase y)
    (hprod : (List.ofFn γ).prod = 1)
    (huniv : ∀ (K : Type) [Group K] (v : Fin r → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup (D b₀).puncturedBase y →* K, ∀ j, φ (γ j) = v j)
    (hmatch : ∀ b, ∃ x₁ : (D b).puncturedMap ⁻¹' {T.move b y}, ∀ j,
      (D b).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
        (FundamentalGroup.map ⟨T.move b, (T.move b).continuous⟩ y (γ j)) =
      (D b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j)) :
    let ι := puncturedCoverConfigurationFibre D
    ∃ ρ : FundamentalGroup (PuncturedCoverConfiguration D) (ι b₀ y) →* MulOpposite G,
      ρ.comp (FundamentalGroup.map (ι b₀) y) =
        (D b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x ∧
      ∀ b, ∃ x₁ : (D b).puncturedMap ⁻¹' {T.move b y}, ∀ p : Path b₀ b,
        ∃ β : Path (ι b₀ y) (ι b (T.move b y)),
          (∀ u, β u = T.chart (p u, y)) ∧
          (D b).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁ =
            (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm.toMonoidHom).comp
              (FundamentalGroup.map (ι b) (T.move b y)) :=
  based_coherence_aux T y x γ hprod huniv hmatch

set_option maxHeartbeats 400000 in
example :
    let D := markedPrintedGeometricPrymFamily.cover printedCoverBase
    ∃ (y : D.puncturedBase) (β : Path (puncturedCoverConfigurationFibre
        (fun _ : ℝ ↦ D) 0 y) (puncturedCoverConfigurationFibre (fun _ : ℝ ↦ D) 1 y))
      (γ : FundamentalGroup D.puncturedBase y)
      (ρ : FundamentalGroup (PuncturedCoverConfiguration (fun _ : ℝ ↦ D))
        (puncturedCoverConfigurationFibre (fun _ : ℝ ↦ D) 0 y) →*
          MulOpposite PrintedReflectionGroup),
      (∀ u, (β u).val = (Path.segment (0 : ℝ) 1 u, y.val)) ∧
      ρ (FundamentalGroup.map (puncturedCoverConfigurationFibre (fun _ : ℝ ↦ D) 0) y γ) =
          MulOpposite.op (printedMonodromy (0 : Fin 20).rev) ∧
      MulOpposite.op (printedMonodromy (0 : Fin 20).rev) ≠ 1 := by
  let D := markedPrintedGeometricPrymFamily.cover printedCoverBase
  let T : CoverConfigurationTrivialization (fun _ : ℝ ↦ D) 0 :=
    { chart :=
        { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
          invFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property⟩)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _
          continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
      move := fun _ ↦ Homeomorph.refl _
      chart_fibre := fun _ _ ↦ rfl
      move_reference := fun _ ↦ rfl }
  obtain ⟨y, x, γ, hp, hu, hroot, _, _⟩ := markedPrintedGeometricPrymFamily_slit_presentation
  have hmatch : ∀ b, ∃ x₁ : D.puncturedMap ⁻¹' {T.move b y}, ∀ j,
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
        (FundamentalGroup.map ⟨T.move b, (T.move b).continuous⟩ y (γ j)) =
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) := by
    intro b
    refine ⟨x, fun j ↦ ?_⟩
    change D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
      (FundamentalGroup.map (ContinuousMap.id _) y (γ j)) = _
    change D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
      (FundamentalGroup.map (ContinuousMap.id _) y
        (FundamentalGroup.fromPath (γ j).toPath)) =
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
        (FundamentalGroup.fromPath (γ j).toPath)
    induction (γ j).toPath using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  obtain ⟨ρ, hreference, hmoving⟩ := based_coherence T y x γ hp hu hmatch
  obtain ⟨_, hpath⟩ := hmoving 1
  obtain ⟨β, hβ, _⟩ := hpath (Path.segment (0 : ℝ) 1)
  refine ⟨y, β, γ 0, ρ, fun u ↦ ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (hβ u)
  · have hvalue := congrArg (fun f : FundamentalGroup D.puncturedBase y →*
        MulOpposite PrintedReflectionGroup ↦ f (γ 0)) hreference
    exact hvalue.trans ((hroot 0).trans (congrArg
      (fun g ↦ MulOpposite.op (g (0 : Fin 20).rev))
      (markedPrintedCover_marking printedCoverBase).1))
  · intro h
    exact printedMonodromy_nontrivial _ (MulOpposite.op_injective h)

end CoverConfigurationTrivialization

set_option maxHeartbeats 400000 in
/-- The moving marked printed covers share a based representation, normalized by the
Appendix A slit generators at the all-ones parameter.
Source: G34 v1.5, Lemma 8.2 and Appendix A;
`CoverConfigurationTrivialization.based_coherence`. -/
theorem markedPrintedGeometricPrymFamily_based_coherence
    (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e))
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e) →
      PrintedCoverIndex)
    (href : s ⟨1, h₁⟩ = printedCoverBase)
    (T : CoverConfigurationTrivialization (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t))
      ⟨1, h₁⟩)
    (hmatch :
      let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
      let D₀ := D ⟨1, h₁⟩
      ∃ (y : D₀.puncturedBase) (x : D₀.puncturedMap ⁻¹' {y})
        (γ : Fin 20 → FundamentalGroup D₀.puncturedBase y),
        (List.ofFn γ).prod = 1 ∧
        (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
          ∃! φ : FundamentalGroup D₀.puncturedBase y →* K, ∀ j, φ (γ j) = v j) ∧
        (∀ j, D₀.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          MulOpposite.op (D₀.root j.rev)) ∧
        MarkedCoverSlitPresentation.ReferenceSlits (Set.range D₀.branch) y γ ∧
        ∀ t, ∃ x₁ : (D t).puncturedMap ⁻¹' {T.move t y}, ∀ j,
          (D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
            (FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y (γ j)) =
          MulOpposite.op (D₀.root j.rev)) :
    let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
    let D₀ := D ⟨1, h₁⟩
    let ι := puncturedCoverConfigurationFibre D
    ∃ (y : D₀.puncturedBase) (γ : Fin 20 → FundamentalGroup D₀.puncturedBase y),
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range D₀.branch) y γ ∧
      ∃ ρ : FundamentalGroup (PuncturedCoverConfiguration D) (ι ⟨1, h₁⟩ y) →*
          MulOpposite PrintedReflectionGroup,
        (∀ j, ρ (FundamentalGroup.map (ι ⟨1, h₁⟩) y (γ j)) =
          MulOpposite.op (printedMonodromy j.rev)) ∧
        ∀ t, ∃ x₁ : (D t).puncturedMap ⁻¹' {T.move t y}, ∀ p : Path ⟨1, h₁⟩ t,
          ∃ β : Path (ι ⟨1, h₁⟩ y) (ι t (T.move t y)),
            (∀ u, β u = T.chart (p u, y)) ∧
            (D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁ =
              (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm.toMonoidHom).comp
                (FundamentalGroup.map (ι t) (T.move t y)) :=
  markedPrintedGeometricPrymFamily_based_coherence_aux e h₁ s href T hmatch

private theorem printedMonodromy_zero_ne_reverse :
    printedMonodromy (0 : Fin 20) ≠ printedMonodromy (0 : Fin 20).rev := by
  intro h
  have hentry := congrArg (fun g ↦ printedMatrix g (0 : Fin 6) (2 : Fin 6)) h
  change g34h_refl skelg34_omega 0 0 2 = g34h_refl skelg34_omega 9 0 2 at hentry
  have hn : g34h_rootNorm skelg34_omega 0 = 6 :=
    g34h_rootNorm_eq _ g34h_omega_sq_add 0
  change (0 : ℂ) - (2 / g34h_rootNorm skelg34_omega 0) * (1 * 1) =
    0 - (2 / g34h_rootNorm skelg34_omega 9) * (0 * 0) at hentry
  norm_num [hn] at hentry

set_option maxHeartbeats 400000 in
example
    (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e))
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e) →
      PrintedCoverIndex)
    (href : s ⟨1, h₁⟩ = printedCoverBase)
    (T : CoverConfigurationTrivialization (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t))
      ⟨1, h₁⟩)
    (hmatch :
      let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
      let D₀ := D ⟨1, h₁⟩
      ∃ (y : D₀.puncturedBase) (x : D₀.puncturedMap ⁻¹' {y})
        (γ : Fin 20 → FundamentalGroup D₀.puncturedBase y),
        (List.ofFn γ).prod = 1 ∧
        (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
          ∃! φ : FundamentalGroup D₀.puncturedBase y →* K, ∀ j, φ (γ j) = v j) ∧
        (∀ j, D₀.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          MulOpposite.op (D₀.root j.rev)) ∧
        MarkedCoverSlitPresentation.ReferenceSlits (Set.range D₀.branch) y γ ∧
        ∀ t, ∃ x₁ : (D t).puncturedMap ⁻¹' {T.move t y}, ∀ j,
          (D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
            (FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y (γ j)) =
          MulOpposite.op (D₀.root j.rev)) :
    let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
    let D₀ := D ⟨1, h₁⟩
    let ι := puncturedCoverConfigurationFibre D
    ∃ (y : D₀.puncturedBase) (γ : Fin 20 → FundamentalGroup D₀.puncturedBase y)
      (ρ : FundamentalGroup (PuncturedCoverConfiguration D) (ι ⟨1, h₁⟩ y) →*
        MulOpposite PrintedReflectionGroup),
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range D₀.branch) y γ ∧
      ρ (FundamentalGroup.map (ι ⟨1, h₁⟩) y (γ 0)) =
        MulOpposite.op (printedMonodromy (0 : Fin 20).rev) ∧
      ρ (FundamentalGroup.map (ι ⟨1, h₁⟩) y (γ 0)) ≠ MulOpposite.op (printedMonodromy 0) := by
  obtain ⟨y, γ, hslit, ρ, hρ, _⟩ :=
    markedPrintedGeometricPrymFamily_based_coherence e h₁ s href T hmatch
  exact ⟨y, γ, ρ, hslit, hρ 0, fun h ↦
    printedMonodromy_zero_ne_reverse (MulOpposite.op_injective (h.symm.trans (hρ 0)))⟩

set_option maxHeartbeats 400000 in
example :
    let D := markedPrintedGeometricPrymFamily.cover printedCoverBase
    ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
      (γ : Fin 20 → FundamentalGroup D.puncturedBase y),
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range D.branch) y γ ∧
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ 0) =
        MulOpposite.op (printedMonodromy (0 : Fin 20).rev) ∧
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ 0) ≠
        MulOpposite.op (printedMonodromy 0) := by
  obtain ⟨y, x, γ, _, _, hroot, _, hslit⟩ := markedPrintedGeometricPrymFamily_slit_presentation
  have hvalue := (hroot 0).trans (congrArg
    (fun g ↦ MulOpposite.op (g (0 : Fin 20).rev))
    (markedPrintedCover_marking printedCoverBase).1)
  exact ⟨y, x, γ, hslit, hvalue, fun h ↦
    printedMonodromy_zero_ne_reverse (MulOpposite.op_injective (h.symm.trans hvalue))⟩

end HodgeLean.Foundations.Program.G34Native
