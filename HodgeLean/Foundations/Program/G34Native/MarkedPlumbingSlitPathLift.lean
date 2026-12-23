module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverEndpoint

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open unitInterval

/-- A path in the parameter of a product chart lifts by keeping the reference
punctured point fixed. This identifies the actual covering homotopy lift.
Source: `coverConfigurationModelProjection_isQuotientCoveringMap`,
`IsCoveringMap.liftHomotopy` and `IsCoveringMap.eq_of_comp_eq`. -/
theorem coverConfiguration_chart_path_lift
    {B G : Type} [TopologicalSpace B] [Group G] [Finite G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ b c : B}
    (T : CoverConfigurationTrivialization D b₀) (γ : Path b c) :
    letI := coverConfigurationTrivialParameterAction B G
    let hp := (coverConfigurationModelProjection_isQuotientCoveringMap T).isCoveringMap
    let f : C(I × (D b₀).puncturedSurface, B × (D b₀).puncturedSurface) :=
      ⟨fun x ↦ (γ x.1, x.2), (γ.continuous.comp continuous_fst).prodMk continuous_snd⟩
    let A : C(I × (D b₀).puncturedSurface, PuncturedCoverConfiguration D) :=
      ⟨fun x ↦ coverConfigurationModelProjection T (f x), hp.continuous.comp f.continuous⟩
    let start : C((D b₀).puncturedSurface, B × (D b₀).puncturedSurface) :=
      ⟨fun z ↦ (b, z), continuous_const.prodMk continuous_id⟩
    let hA : ∀ z, A (0, z) = coverConfigurationModelProjection T (start z) := by
      intro z
      change coverConfigurationModelProjection T (γ 0, z) =
        coverConfigurationModelProjection T (b, z)
      rw [γ.source]
    ∀ t z, hp.liftHomotopy A start hA (t, z) = (γ t, z) := by
  intro hp f A start hA t z
  let L := hp.liftHomotopy A start hA
  have heq := hp.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    (f.continuous.comp (continuous_id.prodMk continuous_const))
    (g₁ := fun u : I ↦ L (u, z)) (g₂ := fun u : I ↦ f (u, z))
    (by
      funext u
      exact congrFun (hp.liftHomotopy_lifts A start hA) (u, z))
    0 ((hp.liftHomotopy_zero A start hA z).trans
      (congrArg (fun y ↦ (y, z)) γ.source).symm)
  exact congrFun heq t

#print axioms coverConfiguration_chart_path_lift

end HodgeLean.Foundations.Program.G34Native
