module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparisonProofs
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers

@[expose] public section

noncomputable section
open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-! Implication in both directions between a fibrewise equivariant comparison and
one simultaneous conjugation of the transported generator values at each fibre. -/

set_option maxHeartbeats 400000 in
/-- The compact transport and the marked printed selection are equivariantly
isomorphic over the punctured base exactly when the two monodromies on the
same transported slit generators agree after one deck conjugation per fibre.
Source: `marked_root_plumbing_selector_reference`, `based_monodromy_naturality`, `peripheral_presentation_hom_ext`,
`b6m_based_cover_equivariant_homeomorph`, and Hatcher, Algebraic Topology, §1.3. -/
theorem marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    let F := markedPlumbingTransportedFamily e he
    let D := markedPlumbingSelectedCover e he
    (∀ t, ∃ A : (F t).puncturedSurface ≃ₜ (D t).puncturedSurface,
      (∀ z, ((D t).puncturedMap (A z)).val = ((F t).puncturedMap z).val) ∧
      ∀ (g : PrintedReflectionGroup) z, A (g • z) = g • A z) ↔
      MarkedPlumbingSimultaneousConjugacy e he :=
  marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy_aux e he

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :=
  reference_surface_identification
    (h := (markedPlumbingTransportedFamily_marking e he).1)

end HodgeLean.Foundations.Program.G34Native
