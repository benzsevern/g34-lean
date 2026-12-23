module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionIntersectionCycles

@[expose] public section

/-! # Intersections under flat maps with integral inverse images
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Flat maps with integral prime inverse images preserve proper meeting. -/
theorem integral_inverse_meetProperly (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left]
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (v w : Y.left) (hvw : a3i_MeetProperly Y.left v w) :
    a3i_MeetProperly X.left (a2g_genPt f.left v) (a2g_genPt f.left w) := by
  intro y hy
  let x := (ccm3_primeIdeal X.left (a2g_genPt f.left v) ⊔
    ccm3_primeIdeal X.left (a2g_genPt f.left w)).subschemeι y
  have hs : x ∈ a3y_comps (a2g_genPt f.left v) (a2g_genPt f.left w) := ⟨y, hy, rfl⟩
  obtain ⟨hb, hx⟩ := (integral_inverse_comps_iff X Y f v w x).mp hs
  calc
    Order.coheight x = Order.coheight (f.left x) :=
      (congrArg (fun t : X.left => Order.coheight t) hx).trans
        (integral_inverse_coheight X Y f (f.left x))
    _ = Order.coheight v + Order.coheight w := a3y_coheight_comps v w hvw hb
    _ = Order.coheight (a2g_genPt f.left v) + Order.coheight (a2g_genPt f.left w) := by
      rw [integral_inverse_coheight X Y f v, integral_inverse_coheight X Y f w]

/-- Flat maps with integral prime inverse images preserve the literal prime Serre intersection. -/
theorem integral_inverse_intersectPrime (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (hf : Function.Surjective f.left)
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (v w : Y.left) :
    ccm3_flatPullback f.left (a3i_intersectPrime Y.left v w) =
      a3i_intersectPrime X.left (a2g_genPt f.left v) (a2g_genPt f.left w) := by
  classical
  ext x
  by_cases hb : f.left x ∈ a3y_comps v w
  · by_cases hx : x = a2g_genPt f.left (f.left x)
    · have hs := (integral_inverse_comps_iff X Y f v w x).mpr ⟨hb, hx⟩
      have hb' := hb
      simp only [a3y_comps, Set.mem_setOf_eq] at hb' hs
      rw [a3i_flatPullback_apply, integral_inverse_flatPullbackPrime,
        Function.locallyFinsuppWithin.single_apply, if_pos hx, mul_one,
        a3y_intersectPrime_apply, if_pos hb', a3y_intersectPrime_apply, if_pos hs]
      obtain ⟨hv, hw, _⟩ := a3y_comps_spec v w hb
      have hm := integral_inverse_serreMult X Y f hf (f.left x) v w hv hw
      have he := congrArg (fun t : X.left =>
        a3i_serreMult X.left t (a2g_genPt f.left v) (a2g_genPt f.left w)) hx
      exact congrArg (fun k : ℤ => (k : ℚ)) (hm.symm.trans he.symm)
    · have hs : x ∉ a3y_comps (a2g_genPt f.left v) (a2g_genPt f.left w) := by
        intro hs
        exact hx ((integral_inverse_comps_iff X Y f v w x).mp hs).2
      simp only [a3y_comps, Set.mem_setOf_eq] at hs
      rw [a3i_flatPullback_apply, integral_inverse_flatPullbackPrime,
        Function.locallyFinsuppWithin.single_apply, if_neg hx, mul_zero,
        a3y_intersectPrime_apply, if_neg hs]
  · have hs : x ∉ a3y_comps (a2g_genPt f.left v) (a2g_genPt f.left w) := by
      intro hs
      exact hb ((integral_inverse_comps_iff X Y f v w x).mp hs).1
    simp only [a3y_comps, Set.mem_setOf_eq] at hb hs
    rw [a3i_flatPullback_apply, a3y_intersectPrime_apply, if_neg hb, zero_mul,
      a3y_intersectPrime_apply, if_neg hs]

/-- Nonzero pullback coefficients occur precisely at generic inverse-image points. -/
theorem integral_inverse_flatPullback_support (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left]
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (a : AlgebraicCycle Y.left ℚ) (x : X.left) :
    ccm3_flatPullback f.left a x ≠ 0 ↔
      a (f.left x) ≠ 0 ∧ x = a2g_genPt f.left (f.left x) := by
  classical
  rw [a3i_flatPullback_apply, integral_inverse_flatPullbackPrime,
    Function.locallyFinsuppWithin.single_apply]
  by_cases hx : x = a2g_genPt f.left (f.left x)
  · rw [if_pos hx, mul_one]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  · rw [if_neg hx, mul_zero]
    exact ⟨fun h => (h rfl).elim, fun h => (hx h.2).elim⟩

/-- Proper meeting of arbitrary rational cycles is preserved by these flat maps. -/
theorem integral_inverse_cyclesMeetProperly (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left]
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (a b : AlgebraicCycle Y.left ℚ) (hab : a3i_CyclesMeetProperly Y.left a b) :
    a3i_CyclesMeetProperly X.left (ccm3_flatPullback f.left a) (ccm3_flatPullback f.left b) := by
  intro x y hx hy
  obtain ⟨ha, hxa⟩ := (integral_inverse_flatPullback_support X Y f a x).mp hx
  obtain ⟨hb, hyb⟩ := (integral_inverse_flatPullback_support X Y f b y).mp hy
  have ht := integral_inverse_meetProperly X Y f (f.left x) (f.left y) (hab _ _ ha hb)
  rwa [← hxa, ← hyb] at ht

/-- The prime intersection comparison extends bilinearly to all rational cycles. -/
theorem integral_inverse_intersect (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (hf : Function.Surjective f.left)
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (a b : AlgebraicCycle Y.left ℚ) :
    ccm3_flatPullback f.left (a3i_intersect Y.left a b) =
      a3i_intersect X.left (ccm3_flatPullback f.left a) (ccm3_flatPullback f.left b) := by
  classical
  let s := a.finite_support.toFinset
  let t := b.finite_support.toFinset
  have hs : ∀ v ∉ s, a v = 0 := fun v hv => by simpa only
    [s, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hv
  have ht : ∀ w ∉ t, b w = 0 := fun w hw => by simpa only
    [t, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hw
  calc
    _ = ∑ v ∈ s, ∑ w ∈ t, a3m_smul (a v * b w)
        (ccm3_flatPullback f.left (a3i_intersectPrime Y.left v w)) := by
      rw [a3c_intersect_eq_sum Y.left a b s t hs ht]
      change ccm3_flatPullback f.left (∑ v ∈ s, ∑ w ∈ t,
        a3m_smul (a v * b w) (a3i_intersectPrime Y.left v w)) = _
      simp only [IntersectionProductTrans_flatPullback_sum,
        IntersectionProductTrans_flatPullback_smul]
    _ = _ := by
      rw [a3i_flatPullback_eq_sum f a s hs, a3i_flatPullback_eq_sum f b t ht]
      simp only [integral_inverse_flatPullbackPrime, a3i_intersect_sum_left,
        a3i_intersect_sum_right, a3i_intersect_smul_left, a3i_intersect_smul_right,
        a3i_intersect_single_single, integral_inverse_intersectPrime X Y f hf, a3m_smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ext x
      simp only [a3m_smul_apply]
      ring

end HodgeLean.Foundations.Motives
