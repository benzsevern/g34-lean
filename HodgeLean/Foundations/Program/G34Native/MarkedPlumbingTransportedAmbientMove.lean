module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedAmbientMoveProofs

import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPathLift

/-! Implication from the transported slit marking to the sphere projection of
chart transport. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- In the slit chart, the moved reference sphere point is the value of the
normalized ambient motion at that parameter.
Source: `markedPlumbingTransportedFamily_marking`,
`MarkedPlumbingPositiveChartProofs.sharedChart` and
`MarkedReferencePrymMotion.baseChart_move_val`. -/
theorem markedPlumbingTransportedAmbientMove
    (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i)
    (t : marked_smoothing_domain (markedRootPlumbingChart e))
    (z : (markedPlumbingTransportedFamily e he
      (markedPlumbingSlitReference e he)).puncturedBase) :
    ((markedPlumbingTransportedChart e he).move t z).val =
      MarkedReferencePrymMotion.move e t z.val :=
  markedPlumbingTransportedAmbientMove_aux e he t z

example (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i)
    (t : marked_smoothing_domain (markedRootPlumbingChart e))
    (z : (markedPlumbingTransportedFamily e he
      (markedPlumbingSlitReference e he)).puncturedBase) :
    ((markedPlumbingTransportedChart e he).move t z).val =
      MarkedReferencePrymMotion.move e t z.val :=
  markedPlumbingTransportedAmbientMove e he t z

open unitInterval in
set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i)
    {b c : marked_smoothing_domain (markedRootPlumbingChart e)} (γ : Path b c) :
    let D := markedPlumbingTransportedFamily e he
    let b₀ := markedPlumbingSlitReference e he
    let T := markedPlumbingTransportedChart e he
    letI := coverConfigurationTrivialParameterAction
      (marked_smoothing_domain (markedRootPlumbingChart e)) PrintedReflectionGroup
    let hp := (coverConfigurationModelProjection_isQuotientCoveringMap T).isCoveringMap
    let f : C(I × (D b₀).puncturedSurface, _ × (D b₀).puncturedSurface) :=
      ⟨fun x ↦ (γ x.1, x.2), (γ.continuous.comp continuous_fst).prodMk continuous_snd⟩
    let A : C(I × (D b₀).puncturedSurface, PuncturedCoverConfiguration D) :=
      ⟨fun x ↦ coverConfigurationModelProjection T (f x), hp.continuous.comp f.continuous⟩
    let start : C((D b₀).puncturedSurface, _ × (D b₀).puncturedSurface) :=
      ⟨fun z ↦ (b, z), continuous_const.prodMk continuous_id⟩
    let hA : ∀ z, A (0, z) = coverConfigurationModelProjection T (start z) := by
      intro z
      change coverConfigurationModelProjection T (γ 0, z) =
        coverConfigurationModelProjection T (b, z)
      rw [γ.source]
    ∀ u z, (coverConfigurationModelProjection T (hp.liftHomotopy A start hA (u, z))).val.2 =
      MarkedReferencePrymMotion.move e (γ u) ((D b₀).puncturedMap z).val := by
  intro D b₀ T hp f A start hA u z
  have hlift : hp.liftHomotopy A start hA (u, z) = (γ u, z) :=
    coverConfiguration_chart_path_lift T γ u z
  rw [hlift]
  change (T.chart (γ u, (D b₀).puncturedMap z)).val.2 = _
  rw [T.chart_fibre]
  exact markedPlumbingTransportedAmbientMove e he (γ u) ((D b₀).puncturedMap z)

#print axioms MarkedReferencePrymMotion.baseChart_move_val
#print axioms markedPlumbingTransportedAmbientMove_aux
#print axioms markedPlumbingTransportedAmbientMove

end HodgeLean.Foundations.Program.G34Native
