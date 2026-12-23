module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckDefs

public section

noncomputable section

open Filter HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

local notation "Loop" => FundamentalGroup MarkedFullBaseDescent.Configuration
  MarkedFullBaseGlobalSheet.referenceConfiguration

theorem compactDeck_continuous_aux (g : Loop) :
    Continuous (compactDeck g) := by
  have hattach : Continuous attach := continuous_coinduced_rng
  apply continuous_coinduced_dom.mpr
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · exact hattach.comp (continuous_inl.comp (globalDeck g).continuous)
  · apply continuous_sigma
    intro a
    have h : Continuous (patchMap (deckPatch g a)) :=
      hattach.comp (continuous_inr.comp (continuous_sigmaMk (i := deckPatch g a)))
    exact h.comp (continuous_fst.prodMk (flipDisc.continuous.comp continuous_snd))

theorem compactDeck_inverse_aux (g : Loop) :
    Function.LeftInverse (compactDeck g⁻¹) (compactDeck g) := by
  have hcancel : Function.LeftInverse (globalDeck g⁻¹) (globalDeck g) :=
    (globalDeck g).left_inv
  intro x
  refine Quotient.inductionOn x ?_
  intro y
  change attach (deckPiece g⁻¹ (deckPiece g y)) = attach y
  apply Quotient.sound
  change pointLabel (deckPiece g⁻¹ (deckPiece g y)) = pointLabel y
  rw [deckPiece_label, deckPiece_label]
  rcases pointLabel y with s | ⟨b, j, L⟩
  · exact congrArg Sum.inl (hcancel s)
  · have hcomp : (globalDeck g⁻¹ : MarkedFullBaseGlobalSheet.Total → _) ∘
        globalDeck g = id := funext hcancel
    simp only [Sum.map_inr, Filter.map_map, hcomp, Filter.map_id]

theorem compactDeck_base_aux (g : Loop) (x : Total) :
    baseMap (compactDeck g x) = baseMap x := by
  refine Quotient.inductionOn x ?_
  intro y
  let coords : MarkedFullBaseGlobalSheet.Total ⊕
      ((boundary_punctured 17) × Fin 20 × Filter MarkedFullBaseGlobalSheet.Total) →
      (boundary_punctured 17) × OnePoint ℂ
    | .inl s => (MarkedFullBaseGlobalSheet.projection s).val
    | .inr (b, j, _) => (b, (MarkedFullBaseChart.position b j : OnePoint ℂ))
  change coords (pointLabel (deckPiece g y)) = coords (pointLabel y)
  rw [deckPiece_label]
  rcases pointLabel y with s | ⟨b, j, L⟩
  · exact congrArg Subtype.val (globalDeck_over g s)
  · rfl

#print axioms compactDeck_continuous_aux
#print axioms compactDeck_inverse_aux
#print axioms compactDeck_base_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
