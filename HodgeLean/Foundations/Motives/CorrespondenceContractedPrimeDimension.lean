module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentDimension
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGeometry

@[expose] public section

/-! # Strict dimension drop for the literal contracted prime image
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Zero original residue degree makes the literal reduced image component
smaller than the source prime.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20; Fulton, §1.4. -/
theorem contracted_prime_image_dimension_lt (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [LocallyOfFiniteType Y.hom]
    (n p : ℕ) (hX : dim X.left = n) (f : X ⟶ Y)
    (z : X.left) (hz : Order.coheight z = p) (hdeg : a1p_degree f.left z = 0) :
    dim (cycleComponent Y.left (f.left z)) < n - p := by
  obtain ⟨_, r, hr, _⟩ := a1d_height_eq_trdeg z
  obtain ⟨_, m, hm, _⟩ := a1d_height_eq_trdeg (f.left z)
  have hsum := height_add_coheight_eq_dimension X z
  rw [hr, hz, hX] at hsum
  have hsum' : r + p = n := by exact_mod_cast hsum
  have hle := a3sv_height_image_le f z
  rw [hm, hr] at hle
  have hle' : m ≤ r := by exact_mod_cast hle
  have hne : m ≠ r := by
    intro he
    have hpos := (a1p_degree_pos_iff f z).mpr (by rw [hm, hr, he])
    omega
  have hdim : dim (cycleComponent Y.left (f.left z)) = m := by
    rw [dim, topologicalKrullDim_cycleComponent, hm]
    rfl
  rw [hdim]
  omega

end HodgeLean.Foundations.Motives
