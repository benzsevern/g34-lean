module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckDefs

/-! Implication from the global path-prefix action to deck maps of the attached
total. The identification with the printed fibre action is a separate obligation. -/

public section

noncomputable section

open Topology HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

local notation "Loop" => FundamentalGroup MarkedFullBaseDescent.Configuration
  MarkedFullBaseGlobalSheet.referenceConfiguration

/-- The descended map is continuous in the quotient topology.
Source: `MarkedCompactTotal.totalTopology` and continuity of the sheet and disc maps. -/
theorem compactDeck_continuous (g : Loop) :
    Continuous (compactDeck g) :=
  compactDeck_continuous_aux g

example (g : Loop) : Continuous (compactDeck g) := compactDeck_continuous g

/-- Prefixing with the inverse loop undoes the extension.
Source: path cancellation and the seam-and-germ quotient relation. -/
theorem compactDeck_inverse (g : Loop) :
    Function.LeftInverse (compactDeck g⁻¹) (compactDeck g) :=
  compactDeck_inverse_aux g

example (g : Loop) : Function.LeftInverse (compactDeck g⁻¹) (compactDeck g) :=
  compactDeck_inverse g

/-- The extension preserves both parameter and sphere coordinates.
Source: `deckPiece_label`, `globalDeck_over`, and the definition of `baseMap`. -/
theorem compactDeck_base (g : Loop) (x : Total) :
    baseMap (compactDeck g x) = baseMap x :=
  compactDeck_base_aux g x

example (g : Loop) (x : Total) : baseMap (compactDeck g x) = baseMap x :=
  compactDeck_base g x

/-- The compact homeomorphism uses the extension for the inverse loop as its inverse.
Source: `compactDeck_continuous` and `compactDeck_inverse`. -/
def compactDeckHomeomorph (g : Loop) : Total ≃ₜ Total where
  toFun := compactDeck g
  invFun := compactDeck g⁻¹
  left_inv := compactDeck_inverse g
  right_inv x := by simpa only [inv_inv] using compactDeck_inverse g⁻¹ x
  continuous_toFun := compactDeck_continuous g
  continuous_invFun := compactDeck_continuous g⁻¹

-- Checks the bundled deck map restricts to the specified global sheet action.
example (g : Loop) (x : MarkedFullBaseGlobalSheet.Total) :
    compactDeckHomeomorph g (attach (.inl x)) = attach (.inl (globalDeck g x)) := rfl

/-- The compact map restricts to the global deck map off the fills.
Source: the global-summand equation of `compactDeck`. -/
theorem compactDeck_punctured (g : Loop) (x : MarkedFullBaseGlobalSheet.Total) :
    compactDeck g (attach (.inl x)) = attach (.inl (globalDeck g x)) := by
  exact Eq.refl (attach (.inl (globalDeck g x)))

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
