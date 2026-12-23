module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedDefs

import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparisonProofs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

namespace MarkedRootTransportedProofs

set_option maxHeartbeats 400000 in
/-- The based comparison over the chart chosen by the transported marking.
Source: `markedPlumbingTransportedFamily_marking` and
`MarkedPlumbingTransportComparisonProofs.comparison_over_chart`. -/
theorem markedBasedHomeomorph (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i) :
    let D := markedPlumbingTransportedFamily e he
    let b₀ := markedPlumbingSlitReference e he
    let T := markedPlumbingTransportedChart e he
    ∀ b, ∃ A : (D b₀).puncturedSurface ≃ₜ (D b).puncturedSurface,
      (∀ z, (D b).puncturedMap (A z) = T.move b ((D b₀).puncturedMap z)) ∧
      ∀ (g : PrintedReflectionGroup) z, A (g • z) = g • A z := by
  intro D b₀ T b
  have hmark := (markedPlumbingTransportedFamily_marking e he).2.2.choose_spec.choose_spec
  obtain ⟨_, y, x, γ, hp, hu, _, _, hmatch⟩ := hmark
  obtain ⟨v, hv⟩ := hmatch b
  exact MarkedPlumbingTransportComparisonProofs.comparison_over_chart (D b₀) (D b)
    (T.move b) y x v γ hp hu (fun i ↦ (hv i).symm)

/-- Pair the reference lift with the fixed parameter in the model fibre.
Source: `CoverConfigurationTrivialization.chart_fibre`. -/
def modelFibrePairing {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀) (b : B) :
    (D b₀).puncturedSurface ≃ₜ
      {x : B × (D b₀).puncturedSurface //
        (coverConfigurationModelProjection T x).val.1 = b} where
  toFun z := ⟨(b, z), congrArg (fun q : PuncturedCoverConfiguration D ↦ q.val.1)
    (T.chart_fibre b ((D b₀).puncturedMap z))⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    have hparam : p.val.1 = b :=
      (congrArg (fun q : PuncturedCoverConfiguration D ↦ q.val.1)
        (T.chart_fibre p.val.1 ((D b₀).puncturedMap p.val.2))).symm.trans p.property
    exact Subtype.ext (Prod.ext hparam.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

end MarkedRootTransportedProofs

set_option maxHeartbeats 400000 in
theorem marked_plumbing_transported_fibre_identifications_aux
    (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i) :
    let D := markedPlumbingTransportedFamily e he
    let b₀ := markedPlumbingSlitReference e he
    let T := markedPlumbingTransportedChart e he
    ∃ j : ∀ b : marked_smoothing_domain (markedRootPlumbingChart e),
        (D b).puncturedSurface ≃ₜ
          {x : _ × (D b₀).puncturedSurface //
            (coverConfigurationModelProjection T x).val.1 = b},
      (∀ b z, coverConfigurationModelProjection T (j b z).val =
        puncturedCoverConfigurationFibre D b ((D b).puncturedMap z)) ∧
      ∀ b (g : PrintedReflectionGroup) z,
        (j b (g • z)).val = ((j b z).val.1, g • (j b z).val.2) := by
  classical
  intro D b₀ T
  have h := MarkedRootTransportedProofs.markedBasedHomeomorph e he
  let A (b) := (h b).choose
  let j (b) := (A b).symm.trans (MarkedRootTransportedProofs.modelFibrePairing T b)
  refine ⟨j, ?_, ?_⟩
  · intro b z
    change T.chart (b, (D b₀).puncturedMap ((A b).symm z)) =
      puncturedCoverConfigurationFibre D b ((D b).puncturedMap z)
    rw [T.chart_fibre, ← (h b).choose_spec.1 ((A b).symm z), (A b).apply_symm_apply]
  · intro b g z
    change (b, (A b).symm (g • z)) = (b, g • (A b).symm z)
    refine Prod.ext rfl ((A b).injective ?_)
    rw [(A b).apply_symm_apply, (h b).choose_spec.2]
    exact congrArg (g • ·) ((A b).apply_symm_apply z).symm

#print axioms marked_plumbing_transported_fibre_identifications_aux

end HodgeLean.Foundations.Program.G34Native
