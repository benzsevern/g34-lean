module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedBaseChange

@[expose] public section

/-! # Actual residue degree of primes contracted to a closed point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A positive-dimensional prime whose actual image point is closed has
zero original residue degree, independently of the ambient map being constant.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem prime_degree_eq_zero_of_closed_image
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n p : ℕ) (hX : dim X.left = n) (hp : p < n)
    (f : X ⟶ Y) (z : X.left) (hz : Order.coheight z = p)
    (hclosed : IsClosed ({f.left z} : Set Y.left)) : a1p_degree f.left z = 0 := by
  have him : Order.height (f.left z) = 0 := by
    apply Order.height_eq_zero.mpr
    intro w hw
    have hsp : f.left z ⤳ w := Scheme.le_iff_specializes.mp hw
    have hmem := specializes_iff_mem_closure.mp hsp
    rw [hclosed.closure_eq] at hmem
    exact le_of_eq hmem.symm
  by_contra hdeg
  have he := (a1p_degree_pos_iff f z).mp (Nat.pos_of_ne_zero hdeg)
  have hs := height_add_coheight_eq_dimension X z
  rw [← he, him, hz, hX, zero_add] at hs
  have hpn : p = n := by exact_mod_cast hs
  omega

#print axioms prime_degree_eq_zero_of_closed_image
end HodgeLean.Foundations.Motives
