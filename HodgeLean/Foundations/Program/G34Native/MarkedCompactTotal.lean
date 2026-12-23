module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs

/-! Implication from the global punctured covering to overlap agreement of the attached
power-disc patches. The quotient has a continuous joint parameter and sphere map.
Compact fibre comparison, deck maps, and local products are separate obligations. -/

@[expose] public section

open Set Topology HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

/-- The parameter and sphere coordinates are jointly continuous on the filled quotient.
Source: the final topology and the radial transport of `centredSphereMove`. -/
theorem compact_total_continuous :
    Continuous baseMap :=
  compact_total_continuous_aux

example : Continuous baseMap := compact_total_continuous

/-- The overlap of two attached discs is the graph of an open partial homeomorphism.
Away from the centres the graph matches the global sheets, and at a centre it matches
the branch label and the vertical germ specified by the quotient.
Source: Forster, Lectures on Riemann Surfaces, §§5,8, and
`continuousAt_zero_of_punctured_power` for the centre extension. -/
theorem compact_total_overlap
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) (a b : Patch) :
    ∃ e : OpenPartialHomeomorph (pathComponent a.parameter × PowerDisc.Disc)
        (pathComponent b.parameter × PowerDisc.Disc),
      e.source = patchMap a ⁻¹' range (patchMap b) ∧
      e.target = patchMap b ⁻¹' range (patchMap a) ∧
      ∀ x y, (x ∈ e.source ∧ e x = y) ↔ patchMap a x = patchMap b y :=
  compact_total_overlap_aux hcover a b

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) (a b : Patch) :
    ∃ e : OpenPartialHomeomorph (pathComponent a.parameter × PowerDisc.Disc)
        (pathComponent b.parameter × PowerDisc.Disc),
      e.source = patchMap a ⁻¹' range (patchMap b) ∧
      e.target = patchMap b ⁻¹' range (patchMap a) ∧
      ∀ x y, (x ∈ e.source ∧ e x = y) ↔ patchMap a x = patchMap b y :=
  compact_total_overlap hcover a b

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
