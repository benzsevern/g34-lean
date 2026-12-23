module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedAmbientMove
import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion
import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedProofs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
theorem markedPlumbingTransportedCompactIdentification_aux
    (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i) :
    let D := markedPlumbingTransportedFamily e he
    let b₀ := markedPlumbingSlitReference e he
    let T := markedPlumbingTransportedChart e he
    ∀ b, ∃ (A : (D b₀).puncturedSurface ≃ₜ (D b).puncturedSurface)
        (E : (D b₀).C ≃ₜ (D b).C),
      (∀ z, (D b).puncturedMap (A z) = T.move b ((D b₀).puncturedMap z)) ∧
      (∀ (g : PrintedReflectionGroup) z, A (g • z) = g • A z) ∧
      (∀ z : (D b₀).puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, (D b).map (E x) = MarkedReferencePrymMotion.move e b ((D b₀).map x)) ∧
      (∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x) := by
  intro D b₀ T b
  obtain ⟨A, hbase, hdeck⟩ := MarkedRootTransportedProofs.markedBasedHomeomorph e he b
  have hprojection : ∀ z, ((D b).puncturedMap (A z)).val =
      MarkedReferencePrymMotion.move e b ((D b₀).puncturedMap z).val := fun z ↦
    (congrArg Subtype.val (hbase z)).trans
      (markedPlumbingTransportedAmbientMove e he b ((D b₀).puncturedMap z))
  let E := compactCoverMove (D b₀) (D b) (MarkedReferencePrymMotion.move e b)
    A hprojection hdeck
  exact ⟨A, E.val, hbase, hdeck, E.property⟩

end HodgeLean.Foundations.Program.G34Native
