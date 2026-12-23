module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphDefs

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedMovingDiscFill
open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre radius
  powered_positions_separated sheetSubgroup)

local notation "B" => boundary_punctured 17

namespace MarkedCompactFibreSeam
/-- The centre belongs to its canonical radius window.
Source: positivity from `powered_positions_separated`. -/
def canonicalPatchParameter (b : B) :
    MarkedFullBaseCentredChart.CentredParameters b (radius b) :=
  ⟨b, fun j ↦ by
    simp only [sub_self, norm_zero]
    exact (powered_positions_separated b).1⟩

example (b : B) : (canonicalPatchParameter b).val = b := rfl

/-- Include a nonzero model point into the filled disc.
Source: the norm bound in `PowerDisc.Punctured`. -/
def fillCoordinate (z : PowerDisc.Punctured) : PowerDisc.Disc :=
  ⟨z.val, z.property.2⟩

example (z : PowerDisc.Punctured) : (fillCoordinate z).val = z.val := rfl

/-- Use a single choice of sign throughout the filled coordinate chart.
Source: `PowerDisc.rotation` with the nonidentity square root of unity. -/
def signedPatchCoordinate (flip : Bool) (d : C(PowerDisc.Disc, PowerDisc.Disc)) :
    C(PowerDisc.Disc, PowerDisc.Disc) :=
  if flip then
    let e := PowerDisc.rotation (-1) (by norm_num)
    (⟨e, e.continuous⟩ : C(PowerDisc.Disc, PowerDisc.Disc)).comp d
  else d

example (d : C(PowerDisc.Disc, PowerDisc.Disc)) :
    signedPatchCoordinate false d = d := rfl

/-- Restrict a filled coordinate map that preserves nonzero points to the punctured disc.
Source: the defining predicates of `PowerDisc.Disc` and `PowerDisc.Punctured`. -/
def puncturedCoordinate (g : C(PowerDisc.Disc, PowerDisc.Disc))
    (hg : ∀ z, z.val ≠ 0 → (g z).val ≠ 0)
    (z : PowerDisc.Punctured) : PowerDisc.Punctured :=
  ⟨(g (fillCoordinate z)).val, hg _ z.property.1, (g (fillCoordinate z)).property⟩

example (g : C(PowerDisc.Disc, PowerDisc.Disc)) (hg : ∀ z, z.val ≠ 0 → (g z).val ≠ 0)
    (z : PowerDisc.Punctured) :
    (puncturedCoordinate g hg z).val = (g (fillCoordinate z)).val := rfl

end MarkedCompactFibreSeam
end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
