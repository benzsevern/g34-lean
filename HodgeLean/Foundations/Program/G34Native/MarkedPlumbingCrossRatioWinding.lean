module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingCrossRatioWindingProofs

/-! A continuous unit with the affine cross-ratio formula has the specified logarithmic
increments along the marked turns. The winding homomorphisms for these coordinates give a
character on the full labelled braid group. This construction supplies a topological input
for G34. -/

@[expose] public section

noncomputable section
open Topology

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout

local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))

set_option maxHeartbeats 400000 in
/-- The dihedral cross-ratio of the `j`-th plumbing interval winds once along the `j`-th
plumbing turn and zero times along the others. For the interval of labels
`plumbingLeft j .. plumbingRight j` (points `plumbingLeft j - 1 .. plumbingRight j - 1`
at the reference) the four points are its first point `a`, the point `b` before it
(cyclically), its last point `c` and the point `d` after it; along the turn `τ_k` the
points of the `k`-th interval rotate rigidly about its midpoint and the others stay
fixed (`marked_plumbing_pair_fullTurn`), so `z_x - z_y` winds once when both labels lie
in the `k`-th interval and zero times otherwise, and the cross-ratio winds
`[a,c] + [b,d] - [a,d] - [b,c] = δ_jk` times (laminarity of the intervals). Any continuous
unit with the affine cross-ratio formula on finite configurations is meant, as
`cross_ratio_unit` supplies.
Source: G34 v1.5, §8, Lemma 8.2 and Appendix A (the intervals); F. Brown, "Multiple zeta
values and periods of moduli spaces M̄₀,ₙ", Ann. Sci. Éc. Norm. Supér. (4) 42 (2009), §2
(dihedral coordinates `u_{ij}`). -/
theorem marked_plumbing_cross_ratio_winding (j k : Fin 17)
    (u : C({p : Fin 20 → OnePoint ℂ // Function.Injective p}, {z : ℂ // z ≠ 0}))
    (hu : ∀ (p : {p : Fin 20 → OnePoint ℂ // Function.Injective p}) (z : Fin 20 → ℂ),
      (∀ i, p.val i = (z i : OnePoint ℂ)) →
      ((u p : {z : ℂ // z ≠ 0}) : ℂ) =
        (z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19))) *
          (z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j))) /
        ((z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j))) *
          (z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19))))) :
    ∃ θ : C(unitInterval, ℂ),
      (∀ t, ((u (marked_plumbing_configuration (marked_plumbing_positiveLoop k t)) :
          {z : ℂ // z ≠ 0}) : ℂ) = Complex.exp (θ t)) ∧
      θ 1 - θ 0 = ((if j = k then 1 else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) :=
  marked_plumbing_cross_ratio_winding_aux j k u hu

set_option maxHeartbeats 400000 in
/-- The seventeen plumbing turns are independent in the rational abelianization of
the labelled braid group: one homomorphism to `ℚ¹⁷` sends the `j`-th turn to the
`j`-th basis vector. The turns are the full twists around the curves of one pants
decomposition of the 20-pointed sphere (the laminar intervals `plumbingLeft j`,
`plumbingRight j`); the turn `τ_j` winds once around the boundary divisor of its
curve and zero times around the others, and these windings are read by the
residues of the dihedral coordinate `u_j` along that divisor.
Source: G34 v1.5, §8, Lemma 8.2 (the loop of `q_j` is the full twist `τ_j`) and
Appendix A (the intervals); F. Brown, "Multiple zeta values and periods of moduli
spaces M̄₀,ₙ", Ann. Sci. Éc. Norm. Supér. (4) 42 (2009), §2 (dihedral coordinates
and the boundary divisors `u_j = 0`). -/
theorem marked_plumbing_twist_winding :
    ∃ w : Braid →* Multiplicative (Fin 17 → ℚ), ∀ j,
      w (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1) :=
  marked_plumbing_twist_winding_aux

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
