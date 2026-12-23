module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFillProofs

/-! Implication from the based local loop comparison to a projection-preserving
identification of a global sheet orbit with the punctured part of the filled model. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill

open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart

/-- The parameter product of a positive complex power on the punctured unit disc is a covering.
Source: Hatcher, Algebraic Topology, §1.3, the power covering of the circle, with the positive
radial coordinate and the parameter carried along. -/
theorem punctured_disc_power_isCoveringMap
    (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    IsCoveringMap (PowerDisc.puncturedProjection P hk) :=
  punctured_disc_power_isCoveringMap_aux P hk

example
    (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    IsCoveringMap (PowerDisc.puncturedProjection P hk) :=
  punctured_disc_power_isCoveringMap P hk

/-- On a centred moving disc, matching based loop subgroups gives the componentwise comparison
with the degree-two power model over the same normalized base.
Source: `covering_conjugacy_of_range_le`; G34 v1.5, Section 9, order-two branch inertia. -/
theorem moving_disc_sheet_comparison
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    [LocallyPathConnectedSpace (pathComponent x)]
    [PathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    [LocallyPathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    (hcover : IsCoveringMap (discSheetProjection x))
    (hloops : (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map (PowerDisc.puncturedProjection _ (k := 2) (by decide)) (discModelPoint x)).range) :
    ∃ e : (pathComponent b × PowerDisc.Punctured) ≃ₜ pathComponent x,
      e (discModelPoint x) = ⟨x, Joined.refl x⟩ ∧
      ∀ w, discSheetProjection x (e w) = PowerDisc.puncturedProjection _ (k := 2) (by decide) w :=
  moving_disc_sheet_comparison_aux c hR hsep b j x hcover hloops

example
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    [LocallyPathConnectedSpace (pathComponent x)]
    [PathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    [LocallyPathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    (hcover : IsCoveringMap (discSheetProjection x))
    (hloops : (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map (PowerDisc.puncturedProjection _ (k := 2) (by decide)) (discModelPoint x)).range) :
    ∃ e : (pathComponent b × PowerDisc.Punctured) ≃ₜ pathComponent x,
      e (discModelPoint x) = ⟨x, Joined.refl x⟩ ∧
      ∀ w, discSheetProjection x (e w) = PowerDisc.puncturedProjection _ (k := 2) (by decide) w :=
  moving_disc_sheet_comparison c hR hsep b j x hcover hloops

end HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
