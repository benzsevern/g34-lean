module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.CommonPrymVariation

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

local notation "Base" => boundary_punctured 17
local notation "D" => MarkedFullBaseGlobalSheet.centreCover

/-- Smooth representatives whose images under compact continuation preserve crossing signs.
Source: `CommonPrymVariation.curvePeriod_flat_of_transverseIntersection`. -/
def PreservesCrossingSigns
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) : Prop :=
    ∀ {b c : Base} (p : Path.Homotopic.Quotient b c)
      (u v : b6m_H1 (D b).C),
      let move := compactMove (printedCommonWindowFamily hcover hmono) walks p
      ∃ (α β : b3_SmoothLoop ℂ (D b).C) (α' β' : b3_SmoothLoop ℂ (D c).C),
        b6m_loopClass (D b).C α = u ∧
        b6m_loopClass (D b).C β = v ∧
        (∀ t : ℝ, move (α.1 t) = α'.1 t) ∧
        (∀ t : ℝ, move (β.1 t) = β'.1 t) ∧
        b3_Transverse ℂ α β ∧
        (∀ s t : ℝ, α.1 s = β.1 t →
          MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) move (α.1 s) ∧
          ∀ a d : ℂ, SignType.sign (b3_orient ℂ
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) move (α.1 s) a)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) move (α.1 s) d)) =
              SignType.sign (b3_orient ℂ a d))

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hgeom : PreservesCrossingSigns hcover hmono walks)
    (b : Base) (u v : b6m_H1 (D b).C) :
    ∃ α β : b3_SmoothLoop ℂ (D b).C,
      b6m_loopClass (D b).C α = u ∧ b6m_loopClass (D b).C β = v ∧
        b3_Transverse ℂ α β := by
  obtain ⟨α, β, _, _, hu, hv, _, _, ht, _⟩ :=
    hgeom (Path.Homotopic.Quotient.refl b) u v
  exact ⟨α, β, hu, hv, ht⟩

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection
