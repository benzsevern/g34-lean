module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionIntersectionStalks

@[expose] public section

/-! # Flat inverse images of prime intersection schemes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- An integral inverse-image subscheme is the reduced prime at its generic point. -/
theorem integral_inverse_primeIdeal {X Y : Scheme} (f : X ⟶ Y) (v : Y)
    [IsIntegral (ccm3_inverseIdeal f v).subscheme] :
    ccm3_inverseIdeal f v = ccm3_primeIdeal X (a2g_genPt f v) := by
  let I := ccm3_inverseIdeal f v
  have ht := a2g_ker_eq_primeIdeal I.subschemeι
  rw [I.ker_subschemeι] at ht
  exact ht

/-- Flat inverse image preserves the literal fundamental cycle of an intersection scheme. -/
theorem integral_inverse_intersectionCycle (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (v w : Y.left)
    [IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    [IsIntegral (ccm3_inverseIdeal f.left w).subscheme] :
    ccm3_flatPullback f.left
        (ccm11_intersectionCycle Y.left (ccm3_primeIdeal Y.left v) (ccm3_primeIdeal Y.left w)) =
      ccm11_intersectionCycle X.left
        (ccm3_primeIdeal X.left (a2g_genPt f.left v))
        (ccm3_primeIdeal X.left (a2g_genPt f.left w)) := by
  change ccm3_flatPullback f.left (a2g_fundCycle
    (ccm3_primeIdeal Y.left v ⊔ ccm3_primeIdeal Y.left w).subschemeι) =
      a2g_fundCycle (ccm3_primeIdeal X.left (a2g_genPt f.left v) ⊔
        ccm3_primeIdeal X.left (a2g_genPt f.left w)).subschemeι
  rw [IntersectionProductScaf_flatPullback_fundCycle, Scheme.IdealSheafData.comap_sup]
  have hv := integral_inverse_primeIdeal f.left v
  have hw := integral_inverse_primeIdeal f.left w
  change (ccm3_primeIdeal Y.left v).comap f.left = _ at hv
  change (ccm3_primeIdeal Y.left w).comap f.left = _ at hw
  rw [hv, hw]

/-- A coefficient of the fundamental intersection cycle is nonzero exactly at a component point. -/
theorem intersectionCycle_ne_zero_iff (X : Scheme) [IsNoetherian X]
    (I J : X.IdealSheafData) (x : X) :
    ccm11_intersectionCycle X I J x ≠ 0 ↔
      ∃ y : (I ⊔ J).subscheme,
        closure ({y} : Set (I ⊔ J).subscheme) ∈ irreducibleComponents (I ⊔ J).subscheme ∧
        (I ⊔ J).subschemeι y = x := by
  classical
  constructor
  · intro hn
    by_contra hh
    apply hn
    have hfin := ccm11_intersection_components_finite X I J
    unfold ccm11_intersectionCycle
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
    · simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro y hy
      have hc := hfin.mem_toFinset.mp hy
      change closure {y} ∈ irreducibleComponents (I ⊔ J).subscheme at hc
      rw [if_pos hc, Function.locallyFinsuppWithin.single_apply, if_neg]
      intro he
      exact hh ⟨y, hc, he.symm⟩
    · intro y hy
      apply hfin.mem_toFinset.mpr
      by_contra hc
      exact hy (if_neg hc)
  · rintro ⟨y, hy, rfl⟩
    rw [ccm11_intersectionCycle_coeff X I J y hy]
    obtain ⟨hpos, hfinite⟩ := ccm11_intersectionLength_finite_pos X I J y hy
    have hn : (ccm11_intersectionLength X I J y).toNat ≠ 0 := by
      rw [ne_eq, ENat.toNat_eq_zero, not_or]
      exact ⟨hpos.ne', hfinite.ne⟩
    exact_mod_cast hn

/-- An integral inverse image contributes its generic prime with multiplicity one. -/
theorem integral_inverse_flatPullbackPrime {X Y : Scheme} (f : X ⟶ Y) (v : Y)
    [IsIntegral (ccm3_inverseIdeal f v).subscheme] :
    ccm3_flatPullbackPrime f v =
      (by classical exact Function.locallyFinsuppWithin.single (a2g_genPt f v) (1 : ℚ)) := by
  exact a2g_fundCycle_of_isIntegral (ccm3_inverseIdeal f v).subschemeι

/-- Components of a flat intersection pullback are generic inverse images of base components. -/
theorem integral_inverse_comps_iff (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left]
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (v w : Y.left) (x : X.left) :
    x ∈ a3y_comps (a2g_genPt f.left v) (a2g_genPt f.left w) ↔
      f.left x ∈ a3y_comps v w ∧ x = a2g_genPt f.left (f.left x) := by
  classical
  change (∃ y, closure {y} ∈ irreducibleComponents _ ∧ _ = x) ↔
    (∃ y, closure {y} ∈ irreducibleComponents _ ∧ _ = f.left x) ∧ _
  rw [← intersectionCycle_ne_zero_iff, ← intersectionCycle_ne_zero_iff,
    ← integral_inverse_intersectionCycle X Y f v w, a3i_flatPullback_apply,
    integral_inverse_flatPullbackPrime, Function.locallyFinsuppWithin.single_apply]
  by_cases hx : x = a2g_genPt f.left (f.left x)
  · rw [if_pos hx, mul_one]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  · rw [if_neg hx, mul_zero]
    exact ⟨fun h => (h rfl).elim, fun h => (hx h.2).elim⟩

/-- The generic point of an integral flat inverse image has the base prime's codimension. -/
theorem integral_inverse_coheight (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (v : Y.left)
    [IsIntegral (ccm3_inverseIdeal f.left v).subscheme] :
    Order.coheight (a2g_genPt f.left v) = Order.coheight v := by
  classical
  have hv : Order.coheight v = ((Order.coheight v).toNat : ℕ∞) :=
    (ENat.coe_toNat (a3c_coheight_ne_top Y.left v)).symm
  have hn : ccm3_flatPullbackPrime f.left v (a2g_genPt f.left v) ≠ 0 := by
    rw [integral_inverse_flatPullbackPrime]
    simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  exact (ccm3_flatPullbackPrime_codimension f _ v hv _ hn).trans hv.symm

end HodgeLean.Foundations.Motives
