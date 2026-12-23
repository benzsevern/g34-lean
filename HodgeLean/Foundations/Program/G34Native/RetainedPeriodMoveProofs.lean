module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RetainedPeriodMoveDefs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

namespace RetainedPeriodMoveProofs

/-- The endpoint move uses the same selected compact identification at every
occurrence of a slit parameter.
Source: `retainedPeriodMove`. -/
theorem retainedPeriodMove_eq_endpoint
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let E := fun u ↦ ((markedPlumbingTransportedCompactIdentification e he u).choose_spec).choose
    ∀ {b c : boundary_punctured 17} (p : Path.Homotopic.Quotient b c),
      retainedPeriodMove e he r hmem p = (E (t b)).symm.trans (E (t c)) :=
  fun _ ↦ Eq.refl _

end RetainedPeriodMoveProofs

set_option maxHeartbeats 400000 in
theorem retainedPeriodMove_laws_aux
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
      move p (g • x) = g • move p x) := by
  intro t D move
  let E := fun u ↦ ((markedPlumbingTransportedCompactIdentification e he u).choose_spec).choose
  have hmove {b c : boundary_punctured 17} (p : Path.Homotopic.Quotient b c) :
      move p = (E (t b)).symm.trans (E (t c)) :=
    RetainedPeriodMoveProofs.retainedPeriodMove_eq_endpoint e he r hmem p
  have hE (u : ↥(Slit e)) (g : PrintedReflectionGroup) (x) :
      E u (g • x) = g • E u x :=
    (markedPlumbingTransportedCompactIdentification e he u).choose_spec.choose_spec.2.2.2.2 g x
  refine ⟨?_, ?_, ?_⟩
  · intro b z
    have hid : move (Path.Homotopic.Quotient.refl b) = Homeomorph.refl (D b).C := by
      rw [hmove]
      ext x
      exact (E (t b)).apply_symm_apply x
    rw [hid, b6m_H1Equiv_refl_aux, LinearEquiv.refl_apply]
  · intro b c d p q z
    have htrans : (move p).trans (move q) = move (p.trans q) := by
      rw [hmove p, hmove q, hmove (p.trans q)]
      ext x
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [← htrans, ← b6m_H1Equiv_trans_aux, LinearEquiv.trans_apply]
  · intro b c p g x
    have hinv : (E (t b)).symm (g • x) = g • (E (t b)).symm x := by
      apply (E (t b)).injective
      rw [(E (t b)).apply_symm_apply, hE, (E (t b)).apply_symm_apply]
    simp only [hmove, Homeomorph.trans_apply, hinv, hE]

end HodgeLean.Foundations.Program.G34Native
