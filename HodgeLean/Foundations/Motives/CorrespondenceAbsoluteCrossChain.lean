module

public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorEvenBoundary

@[expose] public section

/-! # Actual absolute cross chains with an original fixed cycle
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Insert an actual first-factor chain and apply the original singular
cross-product comparison.
Source: Hatcher, Algebraic Topology, §3.2, cross products. -/
def absoluteCrossChainFixedLeft (X Y : TopCat.{0}) (d q : ℕ)
    (c : (rationalChains X).X d) :
    (rationalChains Y).X q →ₗ[ℚ] (rationalChains (TopCat.of (X × Y))).X (d + q) :=
  ((tensorProductComparison X Y).f (d + q)).hom.comp (tensorChainFixedLeft X Y d q c)

/-- Actual absolute cross chains with a positive even-degree cycle commute
with the original singular boundaries.
Source: Hatcher, Algebraic Topology, §3.2, boundary of cross products. -/
theorem absoluteCrossChainFixedLeft_boundary (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    ((rationalChains (TopCat.of (X × Y))).d (d + (q + 1)) (d + q)).hom.comp
        (absoluteCrossChainFixedLeft X Y d (q + 1) c) =
      (absoluteCrossChainFixedLeft X Y d q c).comp
        ((rationalChains Y).d (q + 1) q).hom := by
  ext v
  have h := congrArg (fun k => k.hom (tensorChainFixedLeft X Y d (q + 1) c v))
    ((tensorProductComparison X Y).comm (d + (q + 1)) (d + q))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tensorChainFixedLeft_boundary_even X Y d q hd hpos c hc v] at h
  exact h

end HodgeLean.Foundations.Motives
