module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCompactIdentificationProofs
import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedProofs

/-! Implication from the based slit marking to compact reference identifications. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Supply a labelled punctured lift and its compact extension over the moving sphere.
Source: `markedPlumbingTransportedAmbientMove` and `compactCoverMove`. -/
theorem markedPlumbingTransportedCompactIdentification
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
      (∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x) :=
  markedPlumbingTransportedCompactIdentification_aux e he

example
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
      (∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x) :=
  markedPlumbingTransportedCompactIdentification e he

end HodgeLean.Foundations.Program.G34Native
