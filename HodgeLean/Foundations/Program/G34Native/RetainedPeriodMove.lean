module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RetainedPeriodMoveProofs

/-! Implication from compact slit reference identifications to endpoint-only
period transport laws. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-- Endpoint cancellation supplies the retained period consumer’s three laws.
Source: `b6m_H1Equiv_refl_aux`, `b6m_H1Equiv_trans_aux` and compact deck equivariance. -/
theorem retainedPeriodMove_laws
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    let move := @retainedPeriodMove e he r hmem
    (∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z) ∧
    (∀ {b c d} (p : Path.Homotopic.Quotient b c)
      (q : Path.Homotopic.Quotient c d) (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z =
        b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)) ∧
    (∀ {b c} (p : Path.Homotopic.Quotient b c)
      (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x) :=
  retainedPeriodMove_laws_aux e he r hmem

example
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    let move := @retainedPeriodMove e he r hmem
    (∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z) ∧
    (∀ {b c d} (p : Path.Homotopic.Quotient b c)
      (q : Path.Homotopic.Quotient c d) (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z =
        b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)) ∧
    (∀ {b c} (p : Path.Homotopic.Quotient b c)
      (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x) :=
  retainedPeriodMove_laws e he r hmem

end HodgeLean.Foundations.Program.G34Native
