module

public import HodgeLean.Foundations.Motives.CorrespondenceContractedPrimeDimension

@[expose] public section

/-! # Actual codimension bound for every contracted prime image
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual reduced image of a zero-degree prime has codimension strictly
larger than the required output codimension.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20; Fulton, §1.4. -/
theorem contracted_prime_image_coheight_gt (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hd : p + nY = q + nX) (f : X ⟶ Y)
    (z : X.left) (hz : Order.coheight z = p) (hdeg : a1p_degree f.left z = 0) :
    (q : ℕ∞) < Order.coheight (f.left z) := by
  obtain ⟨_, m, hm, _⟩ := a1d_height_eq_trdeg (f.left z)
  have hdim : dim (cycleComponent Y.left (f.left z)) = m := by
    rw [dim, topologicalKrullDim_cycleComponent, hm]
    rfl
  have hlt := contracted_prime_image_dimension_lt X Y nX p hX f z hz hdeg
  rw [hdim] at hlt
  let k := (Order.coheight (f.left z)).toNat
  have hk : Order.coheight (f.left z) = (k : ℕ∞) :=
    (ENat.coe_toNat (a3m_coheight_ne_top Y.left (f.left z))).symm
  have hsum := height_add_coheight_eq_dimension Y (f.left z)
  rw [hm, hk, hY] at hsum
  have hsum' : m + k = nY := by exact_mod_cast hsum
  rw [hk]
  exact_mod_cast (show q < k by omega)

end HodgeLean.Foundations.Motives
