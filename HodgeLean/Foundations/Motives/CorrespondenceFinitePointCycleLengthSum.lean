module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibreStalkLengths
public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles

@[expose] public section

/-! # Actual inverse-image point cycle degree as an unreduced stalk-length sum
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The degree of the original finite inverse-image point cycle is the sum
of every unreduced fibre stalk length. Every fibre point is a component generic
point, and each of its complex residue degrees is one.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.5, 1.7. -/
theorem finite_point_cycle_degree_eq_stalk_length_sum
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] (y : ComplexPoint Y) :
    AlgebraicCycle.degree X.hom (ccm3_flatPullbackPrime f.left y.underlying) =
      ∑ᶠ v : (ccm3_inverseIdeal f.left y.underlying).subscheme,
        ((ccm3_genericLength f.left y.underlying v).toNat : ℚ) := by
  let J := ccm3_inverseIdeal f.left y.underlying
  have hyclosed : IsClosed ({y.underlying} : Set Y.left) :=
    ((pointEquivClosedPoint Y.hom) ⟨y.left, Over.w y⟩).2
  letI : IsArtinianScheme J.subscheme := finite_inverseIdeal_isArtinian f.left y.underlying hyclosed
  letI : Fintype J.subscheme := Fintype.ofFinite _
  have hgen (v : J.subscheme) : closure ({v} : Set J.subscheme) ∈
      irreducibleComponents J.subscheme := by
    rw [(isClosed_singleton : IsClosed ({v} : Set J.subscheme)).closure_eq]
    refine ⟨isIrreducible_singleton, ?_⟩
    intro t ht hvt z hz
    exact ht.2.subsingleton hz (hvt (Set.mem_singleton _))
  have hclosed (v : J.subscheme) : IsClosed ({J.subschemeι v} : Set X.left) := by
    simpa only [Set.image_singleton] using
      J.subschemeι.isClosedMap ({v} : Set J.subscheme) isClosed_singleton
  unfold ccm3_flatPullbackPrime
  rw [finsum_eq_sum_of_fintype, map_sum, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro v _
  rw [if_pos (hgen v), AlgebraicCycle.degree_single,
    HodgeLean.Foundations.Curves.residueDegree_eq_one (hclosed v), one_smul]

#print axioms finite_point_cycle_degree_eq_stalk_length_sum
end HodgeLean.Foundations.Motives
