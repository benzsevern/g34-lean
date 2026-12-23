module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCoherenceDefs

import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathBasepoint
import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv
import HodgeLean.Foundations.Program.G34Native.ReversedBasedPresentation

@[expose] public section

noncomputable section
open Set
namespace HodgeLean.Foundations.Program.G34Native

namespace CoverConfigurationTrivialization

set_option maxHeartbeats 400000 in
theorem based_coherence_aux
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
              (FundamentalGroup.map (ι b) (T.move b y)) := by
  let ι := puncturedCoverConfigurationFibre D
  let f : C(PuncturedCoverConfiguration D, (D b₀).puncturedBase) :=
    ⟨fun z ↦ (T.chart.symm z).2, continuous_snd.comp T.chart.symm.continuous⟩
  have hcoord (b : B) (z : (D b₀).puncturedBase) :
      f (ι b (T.move b z)) = z :=
    congrArg Prod.snd ((congrArg T.chart.symm (T.chart_fibre b z).symm).trans
      (T.chart.symm_apply_apply (b, z)))
  have hrefCoord (z : (D b₀).puncturedBase) : f (ι b₀ z) = z := by
    simpa only [T.move_reference] using hcoord b₀ z
  let μ := (D b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
  let ρ := μ.comp (FundamentalGroup.mapOfEq f (hrefCoord y))
  have mapOfEq_self {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (g : C(X, Y)) (z : X) (η : FundamentalGroup X z) :
      FundamentalGroup.mapOfEq g (rfl : g z = g z) η = FundamentalGroup.map g z η :=
    CategoryTheory.Iso.refl_conj _
  refine ⟨ρ, MonoidHom.ext (fun η ↦ ?_), ?_⟩
  · change μ (FundamentalGroup.mapOfEq f (hrefCoord y) (FundamentalGroup.map (ι b₀) y η)) = μ η
    have h := rtc_mapOfEq_comp (ι b₀) f (f.comp (ι b₀))
      rfl (hrefCoord y) (hrefCoord y) (fun _ ↦ rfl) η
    rw [mapOfEq_self] at h
    rw [← h, rtc_mapOfEq_id _ _ hrefCoord]
  · intro b
    obtain ⟨x₁, hx₁⟩ := hmatch b
    let m : C((D b₀).puncturedBase, (D b).puncturedBase) := ⟨T.move b, (T.move b).continuous⟩
    let i : C((D b).puncturedBase, PuncturedCoverConfiguration D) := ι b
    let g := i.comp m
    let ν := (D b).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
    obtain ⟨hrev, hurev⟩ := based_presentation_reverse γ hprod huniv
    have hmono : ν.comp (FundamentalGroup.map m y) = μ :=
      peripheral_presentation_hom_ext (fun j ↦ γ j.rev) hrev hurev _ _
        (fun j ↦ hx₁ j.rev)
    refine ⟨x₁, fun p ↦ ?_⟩
    let β : Path (ι b₀ y) (i (m y)) :=
      (((p.prod (Path.refl y)).map T.chart.continuous).cast
        (by rw [T.chart_fibre, T.move_reference]) (T.chart_fibre b y).symm)
    have hβ (u : unitInterval) : β u = T.chart (p u, y) := rfl
    have hconstant :
        ((β.map f.continuous).cast rfl (hcoord b y).symm) =
          (Path.refl y).cast (hrefCoord y) rfl := by
      apply Path.ext
      funext u
      change f (β u) = y
      rw [hβ]
      exact congrArg Prod.snd (T.chart.symm_apply_apply (p u, y))
    have transport_constant {z w : (D b₀).puncturedBase} (he : z = w)
        (η : FundamentalGroup (D b₀).puncturedBase z) :
        FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl w).cast he rfl) η =
          (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk he)).conj η := by
      subst w
      change FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl z) η =
        (CategoryTheory.Iso.refl (FundamentalGroupoid.mk z)).conj η
      rw [CategoryTheory.Iso.refl_conj]
      change FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl z)
        (FundamentalGroup.fromPath η.toPath) = FundamentalGroup.fromPath η.toPath
      induction η.toPath using Path.Homotopic.Quotient.ind with
      | mk α =>
        rw [b65v_path_change, Path.refl_symm]
        change FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.refl z).trans
            ((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.refl z))) = _
        rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    have htransport (η : FundamentalGroup (PuncturedCoverConfiguration D) (i (m y))) :
        FundamentalGroup.mapOfEq f (hrefCoord y)
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm η) =
        FundamentalGroup.mapOfEq f (hcoord b y) η := by
      have hn := rtc_transport_mapOfEq f β (hcoord b y)
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm η)
      rw [MulEquiv.apply_symm_apply, hconstant, transport_constant] at hn
      exact hn
    have hsurj : Function.Surjective (FundamentalGroup.map m y) := by
      let n : C((D b).puncturedBase, (D b₀).puncturedBase) :=
        ⟨(T.move b).symm, (T.move b).symm.continuous⟩
      have hn : n (m y) = y := (T.move b).symm_apply_apply y
      intro η
      refine ⟨FundamentalGroup.mapOfEq n hn η, ?_⟩
      have hm : m (n (m y)) = m y := (T.move b).apply_symm_apply (m y)
      have hc := rtc_mapOfEq_comp n m (m.comp n) hn (rfl : m y = m y)
        hm (fun _ ↦ rfl) η
      rw [mapOfEq_self] at hc
      rw [← hc]
      exact rtc_mapOfEq_id _ _ (T.move b).apply_symm_apply η
    refine ⟨β, hβ, MonoidHom.ext (fun θ ↦ ?_)⟩
    obtain ⟨η, rfl⟩ := hsurj θ
    change ν (FundamentalGroup.map m y η) =
      μ (FundamentalGroup.mapOfEq f (hrefCoord y)
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm
          (FundamentalGroup.map i (m y) (FundamentalGroup.map m y η))))
    have hc := rtc_mapOfEq_comp g f (f.comp g) rfl (hcoord b y)
      (hcoord b y) (fun _ ↦ rfl) η
    rw [mapOfEq_self] at hc
    rw [htransport, ← rtc_map_comp m i, ← hc, rtc_mapOfEq_id _ _ (hcoord b)]
    exact DFunLike.congr_fun hmono η

end CoverConfigurationTrivialization

set_option maxHeartbeats 400000 in
theorem markedPrintedGeometricPrymFamily_based_coherence_aux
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
                (FundamentalGroup.map (ι t) (T.move t y)) := by
  dsimp only at hmatch ⊢
  obtain ⟨y, x, γ, hp, hu, hroot, hslit, hmove⟩ := hmatch
  obtain ⟨ρ, hρ, hpath⟩ :=
    CoverConfigurationTrivialization.based_coherence_aux T y x γ hp hu (fun t ↦ by
      obtain ⟨x₁, hx₁⟩ := hmove t
      exact ⟨x₁, fun j ↦ (hx₁ j).trans (hroot j).symm⟩)
  refine ⟨y, γ, hslit, ρ, fun j ↦ ?_, hpath⟩
  have hmark : (markedPrintedGeometricPrymFamily.cover (s ⟨1, h₁⟩)).root =
      printedMonodromy := by
    rw [href, markedPrintedGeometricPrymFamily_cover]
    exact (markedPrintedCover_marking printedCoverBase).1
  exact (DFunLike.congr_fun hρ (γ j)).trans
    ((hroot j).trans (congrArg (fun root ↦ MulOpposite.op (root j.rev)) hmark))

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.CoverConfigurationTrivialization.based_coherence_aux
#print axioms HodgeLean.Foundations.Program.G34Native.markedPrintedGeometricPrymFamily_based_coherence_aux
