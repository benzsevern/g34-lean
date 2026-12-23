module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossBoundary

@[expose] public section

/-! # Original relative cross boundaries against an even-degree cycle
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Crossing with an actual positive even-degree cycle commutes with the
original relative boundaries.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeCrossChain_boundary_even (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    (relativeBoundary ℚ (rightProductPair X P) (d + q)).comp
        (rightRelativeCrossChain X P d (q + 1) c).hom =
      (rightRelativeCrossChain X P d q c).hom.comp (relativeBoundary ℚ P q) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hc' : ((rationalChains X).d (p + 1) p).hom c = 0 := by simpa using hc
  have h := rightRelativeCrossChain_boundary_cycle_succ X P p q c hc'
  simpa only [hd.neg_one_pow, one_smul] using h

end HodgeLean.Foundations.Motives
