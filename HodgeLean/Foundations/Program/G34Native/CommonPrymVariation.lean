module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CommonPrymVariationProofs
import HodgeLean.Foundations.Program.CurveJacobian

/-! Implication from matched transverse representatives and sign preservation by the
real derivative at their crossings to flatness of the period pairing. -/

open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.CommonPrymVariation

set_option maxHeartbeats 400000 in
/-- Transport preserves the period pairing when the real derivative preserves crossing signs.
Source: `b6m_pairing_matched_real` and `b6m_period_comparison`. -/
public theorem curvePeriod_flat_of_transverseIntersection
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
      Q c (L.transport p x) (L.transport p y) = Q b x y :=
  curvePeriod_flat_of_transverseIntersection_aux D (@move) hid (@hcomp) Q hQ (@hgeom)

-- The constant square elliptic family has identity transport on the period lattice.
set_option maxHeartbeats 400000 in
example :
    ∃ Q : LinearMap.BilinForm ℤ (b3_periodLattice b3_EllipticModel b3_Elliptic),
      b3_IsIntersectionForm b3_EllipticModel Q ∧
      let a := b3_latticePeriod _ _ b3A_loopA
      let b := b3_latticePeriod _ _ b3A_loopB
      let T := LinearEquiv.refl ℤ (b3_periodLattice b3_EllipticModel b3_Elliptic)
      (Q a b = 1 ∧ Q b a = -1) ∧
        (Q (T a) (T b) = 1 ∧ Q (T b) (T a) = -1) := by
  letI := b3_elliptic_connectedSpace
  have hExists : ∃ Q : LinearMap.BilinForm ℤ (b3_periodLattice b3_EllipticModel b3_Elliptic),
      b3_IsIntersectionForm b3_EllipticModel Q :=
    b3_exists_intersectionForm (E := b3_EllipticModel) (C := b3_Elliptic)
      b3_ellipticModel_finrank
  obtain ⟨Q, hQ⟩ := hExists
  refine ⟨Q, hQ, ?_⟩
  dsimp only [LinearEquiv.refl_apply]
  constructor
  · exact (CurveJacobianA2_intersectionForm_values Q hQ).2.2
  · exact (CurveJacobianA2_intersectionForm_values Q hQ).2.2

end HodgeLean.Foundations.Program.G34Native.CommonPrymVariation
