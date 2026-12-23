module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CommonPrymVariationDefs
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cRealLoops

open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.CommonPrymVariation

set_option maxHeartbeats 400000 in
public theorem curvePeriod_flat_of_transverseIntersection_aux
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c)
      (q : Path.Homotopic.Quotient c d) (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z =
        b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (Q : ∀ b, LinearMap.BilinForm ℤ (b3_periodLattice ℂ (D b).C))
    (hQ : ∀ b, b3_IsIntersectionForm ℂ (Q b))
    (hgeom : ∀ {b c} (p : Path.Homotopic.Quotient b c)
      (u v : b6m_H1 (D b).C),
      ∃ (α β : b3_SmoothLoop ℂ (D b).C) (α' β' : b3_SmoothLoop ℂ (D c).C),
        b6m_loopClass (D b).C α = u ∧
        b6m_loopClass (D b).C β = v ∧
        (∀ t : ℝ, move p (α.1 t) = α'.1 t) ∧
        (∀ t : ℝ, move p (β.1 t) = β'.1 t) ∧
        b3_Transverse ℂ α β ∧
        (∀ s t : ℝ, α.1 s = β.1 t →
          MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (move p) (α.1 s) ∧
          ∀ a d : ℂ, SignType.sign (b3_orient ℂ
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (move p) (α.1 s) a)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (move p) (α.1 s) d)) =
              SignType.sign (b3_orient ℂ a d))) :
    let L := lattice D (@move) hid (@hcomp)
    ∀ (b c : B) (p : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      Q c (L.transport p x) (L.transport p y) = Q b x y := by
  intro L b c p x y
  let P := periodMark (D b)
  let S := periodMark (D c)
  change Q c (S (b6m_H1Equiv (move p) (P.symm x)))
    (S (b6m_H1Equiv (move p) (P.symm y))) = Q b x y
  obtain ⟨α, β, α', β', hα, hβ, hmoveα, hmoveβ, htr, hcross⟩ :=
    hgeom p (P.symm x) (P.symm y)
  have hpair := b6m_pairing_matched_real (move p) α β α' β' hmoveα hmoveβ
    (fun s t h ↦ (hcross s t h).1) (fun s t h ↦ (hcross s t h).2) htr
    P.toLinearMap (b6m_period_comparison (D b).C).choose_spec
    S.toLinearMap (b6m_period_comparison (D c).C).choose_spec
    (Q b) (hQ b) (Q c) (hQ c)
  change Q c (S (b6m_H1Equiv (move p) (b6m_loopClass (D b).C α)))
    (S (b6m_H1Equiv (move p) (b6m_loopClass (D b).C β))) =
      Q b (P (b6m_loopClass (D b).C α)) (P (b6m_loopClass (D b).C β)) at hpair
  rw [hα, hβ, P.apply_symm_apply x, P.apply_symm_apply y] at hpair
  exact hpair

end HodgeLean.Foundations.Program.G34Native.CommonPrymVariation
