module

public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorBoundary

@[expose] public section

/-! # Actual tensor boundaries against original even cycles
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual tensor boundaries commute with insertion of an original positive
even-degree singular cycle.
Source: Hatcher, Algebraic Topology, §3.2, boundary of cross products. -/
theorem tensorChainFixedLeft_boundary_even (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : (rationalChains Y).X (q + 1)) :
    ((rationalTensorChains X Y).d (d + (q + 1)) (d + q)).hom
        (tensorChainFixedLeft X Y d (q + 1) c v) =
      tensorChainFixedLeft X Y d q c (((rationalChains Y).d (q + 1) q).hom v) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hc' : ((rationalChains X).d (p + 1) p).hom c = 0 := by simpa using hc
  have h := tensorChainFixedLeft_boundary_cycle_succ X Y p q c hc' v
  simpa only [hd.neg_one_pow, one_smul] using h

end HodgeLean.Foundations.Motives
