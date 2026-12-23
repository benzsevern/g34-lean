module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedBaseChange
public import HodgeLean.Foundations.Motives.CorrespondenceIntegerGrading

@[expose] public section

/-! # Total Chow base change for dimension-increasing horizontal maps
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Pushforward vanishes when its prescribed codimension would be negative. -/
theorem pushforward_eq_zero_of_codim_lt (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom]
    [IsIntegral Y.left] [Smooth Y.hom]
    (nX nY p : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hneg : p + nY < nX)
    (f : X ⟶ Y) [IsProper f.left] (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_codimCycles X.left ℚ p) :
    a1p_pushforward f.left c = 0 := by
  have hd := a2_pushforward_mem_dimCycles f ℚ (nX - p) c
    (codimCycles_le_dimensionCycles X nX p hX hp hc)
  exact dimensionCycle_eq_zero_above_dimension Y nY (nX - p) hY (by omega) _ hd

/-- Flat base change on a pure cycle includes negative output codimension. -/
theorem flat_base_change_pure
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (nX nY nX' nY' p : ℕ)
    (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hX' : dim X'.left = nX') (hY' : dim Y'.left = nY')
    (hXX' : nX ≤ nX') (hYY' : nY ≤ nY') (hbal : nX + nY' = nX' + nY)
    (hp : p ≤ nX) (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left)
    (a : AlgebraicCycle X.left ℚ) (ha : a ∈ a3i_codimCycles X.left ℚ p) :
    ccm3_flatPullback g.left (a1p_pushforward f.left a) =
      a1p_pushforward f'.left (ccm3_flatPullback g'.left a) := by
  haveI : Flat g'.left := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g.left)
  by_cases hnonneg : nX ≤ p + nY
  · exact graded_flat_base_change_cycles nX nY nX' nY' p (p + nY - nX)
      hX hY hX' hY' (by omega) (by omega) (by omega) (by omega)
      f g g' f' hs a ha
  · have hleft := pushforward_eq_zero_of_codim_lt X Y nX nY p hX hY hp (by omega) f a ha
    have hright := pushforward_eq_zero_of_codim_lt X' Y' nX' nY' p hX' hY'
      (by omega) (by omega) f' (ccm3_flatPullback g'.left a)
      (flatPullback_mem_codimCycles g' p a ha)
    rw [hleft, IntersectionProductTrans_flatPullback_zero g, hright]

/-- The dimension-balanced flat base-change formula holds on every rational cycle. -/
theorem flat_base_change_total_cycles
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (nX nY nX' nY' : ℕ)
    (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hX' : dim X'.left = nX') (hY' : dim Y'.left = nY')
    (hXX' : nX ≤ nX') (hYY' : nY ≤ nY') (hbal : nX + nY' = nX' + nY)
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left)
    (a : AlgebraicCycle X.left ℚ) :
    ccm3_flatPullback g.left (a1p_pushforward f.left a) =
      a1p_pushforward f'.left (ccm3_flatPullback g'.left a) := by
  classical
  haveI : Flat g'.left := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g.left)
  let L := (IntersectionProductTrans_flatPullbackHom g).comp (cyclePushHom f.left)
  let R := (cyclePushHom f'.left).comp (IntersectionProductTrans_flatPullbackHom g')
  have hpoint (z : X.left) :
      L (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
        R (Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
    have hz : Order.coheight z = ((Order.coheight z).toNat : ℕ∞) :=
      (ENat.coe_toNat (a3c_coheight_ne_top X.left z)).symm
    have hle : Order.coheight z ≤ (nX : ℕ∞) := by
      rw [← hX, ← height_add_coheight_eq_dimension X z]
      exact le_add_of_nonneg_left (zero_le : (0 : ℕ∞) ≤ Order.height z)
    have hp : (Order.coheight z).toNat ≤ nX := by
      rw [hz] at hle
      exact_mod_cast hle
    exact flat_base_change_pure nX nY nX' nY' (Order.coheight z).toNat
      hX hY hX' hY' hXX' hYY' hbal hp f g g' f' hs _
      (a3m_single_mem_codimCycles X.left _ z hz)
  let s := a.finite_support.toFinset
  have hsupp : ∀ z ∉ s, a z = 0 := fun z hz => by simpa only
    [s, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hz
  have he := a3m_eq_sum_single a s hsupp
  change L a = R a
  rw [he, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  change ccm3_flatPullback g.left
      (a1p_pushforward f.left (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1))) =
    a1p_pushforward f'.left
      (ccm3_flatPullback g'.left (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)))
  rw [a3i_pushforward_smul, IntersectionProductTrans_flatPullback_smul,
    IntersectionProductTrans_flatPullback_smul, a3i_pushforward_smul]
  exact congrArg (a3m_smul (a z)) (hpoint z)

/-- The dimension-balanced base-change square descends to the total Chow quotient. -/
theorem flat_base_change_total
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (nX nY nX' nY' : ℕ)
    (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hX' : dim X'.left = nX') (hY' : dim Y'.left = nY')
    (hXX' : nX ≤ nX') (hYY' : nY ≤ nY') (hbal : nX + nY' = nX' + nY)
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left)
    (a : a3i_ChowTotal X.left) :
    flat Y' Y g (push X Y f a) = push X' Y' f' (flat X' X g' a) := by
  haveI : Flat g'.left := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g.left)
  change flat Y' Y g (cycleQuotient Y.left (a1p_pushforward f.left a.out)) =
    push X' Y' f' (cycleQuotient X'.left (ccm3_flatPullback g'.left a.out))
  rw [flat_cycleQuotient, push_cycleQuotient]
  exact congrArg (cycleQuotient Y'.left)
    (flat_base_change_total_cycles nX nY nX' nY' hX hY hX' hY' hXX' hYY' hbal
      f g g' f' hs a.out)

end HodgeLean.Foundations.Motives
