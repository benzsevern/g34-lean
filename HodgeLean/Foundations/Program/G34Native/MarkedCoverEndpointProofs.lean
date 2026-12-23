module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverEndpointDefs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

theorem coverConfigurationFibreMaps_of_identifications_aux
    {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀)
    (j : ∀ b, (D b).puncturedSurface ≃ₜ
      {x : B × (D b₀).puncturedSurface //
        (coverConfigurationModelProjection T x).val.1 = b})
    (hj : ∀ b z, coverConfigurationModelProjection T (j b z).val =
      puncturedCoverConfigurationFibre D b ((D b).puncturedMap z))
    (hjG : ∀ b (g : G) z,
      (j b (g • z)).val = ((j b z).val.1, g • (j b z).val.2)) :
    ∀ b, ∃ Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface),
      (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (D b).puncturedMap (Φ z) = T.move b ((D b₀).puncturedMap z) := by
  intro b
  let embed (z : (D b₀).puncturedSurface) :
      {x : B × (D b₀).puncturedSurface //
        (coverConfigurationModelProjection T x).val.1 = b} :=
    ⟨(b, z), congrArg (fun y : PuncturedCoverConfiguration D ↦ y.val.1)
      (T.chart_fibre b ((D b₀).puncturedMap z))⟩
  have hembed : Continuous embed :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  let Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface) :=
    ⟨fun z ↦ (j b).symm (embed z), (j b).symm.continuous.comp hembed⟩
  have hjΦ (z : (D b₀).puncturedSurface) : j b (Φ z) = embed z :=
    (j b).apply_symm_apply (embed z)
  refine ⟨Φ, ?_, ?_⟩
  · intro g z
    apply (j b).injective
    apply Subtype.ext
    rw [hjΦ, hjG, hjΦ]
  · intro z
    have hprojection := hj b (Φ z)
    rw [hjΦ] at hprojection
    change T.chart (b, (D b₀).puncturedMap z) =
      puncturedCoverConfigurationFibre D b ((D b).puncturedMap (Φ z)) at hprojection
    rw [T.chart_fibre] at hprojection
    exact Subtype.ext (congrArg (fun y : PuncturedCoverConfiguration D ↦ y.val.2)
      hprojection.symm)

#print axioms coverConfigurationFibreMaps_of_identifications_aux

end HodgeLean.Foundations.Program.G34Native
