module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphGrading

@[expose] public section

/-! # Reduced graph intersections and the Serre product
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- A reduced singleton intersection of the expected codimension computes the Serre product. -/
theorem serre_intersection_of_reduced_singleton (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u v z : X.left)
    (hz : Order.coheight z = Order.coheight u + Order.coheight v)
    (hcycle : ccm11_intersectionCycle X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) = (by
        classical
        exact Function.locallyFinsuppWithin.single z (1 : ℚ))) :
    a3i_MeetProperly X.left u v ∧
      a3i_intersectPrime X.left u v = (by
        classical
        exact Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
  classical
  have hpoint (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
      (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) :
      (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y = z := by
    have hcoeff := ccm11_intersectionCycle_coeff X.left _ _ y hy
    obtain ⟨hpos, hfinite⟩ := ccm11_intersectionLength_finite_pos X.left _ _ y hy
    have hn : (ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
        (ccm3_primeIdeal X.left v) y).toNat ≠ 0 := by
      rw [Ne, ENat.toNat_eq_zero, not_or]
      exact ⟨hpos.ne', hfinite.ne⟩
    by_contra hne
    rw [hcycle, Function.locallyFinsuppWithin.single_apply, if_neg hne] at hcoeff
    exact hn (by exact_mod_cast hcoeff.symm)
  have hp : a3i_MeetProperly X.left u v := by
    intro y hy
    rw [hpoint y hy]
    exact hz
  have hlength (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
      (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) :
      ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u) (ccm3_primeIdeal X.left v) y = 1 := by
    have hcoeff := ccm11_intersectionCycle_coeff X.left _ _ y hy
    rw [hcycle, hpoint y hy, Function.locallyFinsuppWithin.single_apply, if_pos rfl] at hcoeff
    have hn : (ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
        (ccm3_primeIdeal X.left v) y).toNat = 1 := by exact_mod_cast hcoeff.symm
    have hfinite := (ccm11_intersectionLength_finite_pos X.left _ _ y hy).2.ne
    rw [← ENat.coe_toNat hfinite, hn]
    rfl
  refine ⟨hp, ?_⟩
  exact (a3i_intersectPrime_eq_intersectionCycle X u v hp (fun y hy =>
    a3i_isCMQuotient_of_intersectionLength_eq_one X u v hp y hy (hlength y hy))).trans hcycle

/-- The graph meets a prime cylinder in the reduced image of that prime. -/
theorem graph_cylinder_intersectionCycle (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (x : X.left) :
    ccm11_intersectionCycle (gagam_product X Y).left
      (ccm3_primeIdeal (gagam_product X Y).left ((a2_graph f).left (genericPoint X.left)))
      (ccm3_primeIdeal (gagam_product X Y).left (a2g_genPt (a2g_fst X Y) x)) = (by
        classical
        exact Function.locallyFinsuppWithin.single ((a2_graph f).left x) (1 : ℚ)) := by
  classical
  rw [← a2g_ker_eq_primeIdeal (a2_graph f).left, a2g_genPt, ← a2g_eq_primeIdeal,
    a2g_intersectionCycle_ker, a2g_graph_fst]
  unfold ccm3_inverseIdeal
  rw [Scheme.IdealSheafData.comap_id, a2g_fundCycle_of_isIntegral,
    Scheme.Hom.comp_apply, a2g_primeIdeal_genericPoint]

/-- A comparison on supported prime pairs extends to arbitrary rational cycles. -/
theorem intersect_eq_naive_of_prime_comparison (Z : Scheme) [IsNoetherian Z]
    (a b : AlgebraicCycle Z ℚ)
    (h : ∀ u v, a u ≠ 0 → b v ≠ 0 → a3i_intersectPrime Z u v =
      ccm11_intersectionCycle Z (ccm3_primeIdeal Z u) (ccm3_primeIdeal Z v)) :
    a3i_intersect Z a b = a2_naiveIntersect Z a b := by
  unfold a3i_intersect a2_naiveIntersect
  apply finsum_congr
  intro u
  apply finsum_congr
  intro v
  by_cases ha : a u = 0
  · ext x
    simp only [Function.locallyFinsuppWithin.mapRange_apply, ha, zero_mul]
  by_cases hb : b v = 0
  · ext x
    simp only [Function.locallyFinsuppWithin.mapRange_apply, hb, mul_zero, zero_mul]
  · rw [h u v ha hb]

/-- Graphs and prime cylinders meet properly with Serre multiplicity one. -/
theorem graph_cylinder_serre_prime (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) (x : X.left) :
    a3i_MeetProperly (gagam_product X Y).left
      ((a2_graph f).left (genericPoint X.left)) (a2g_genPt (a2g_fst X Y) x) ∧
    a3i_intersectPrime (gagam_product X Y).left
      ((a2_graph f).left (genericPoint X.left)) (a2g_genPt (a2g_fst X Y) x) = (by
        classical
        exact Function.locallyFinsuppWithin.single ((a2_graph f).left x) (1 : ℚ)) := by
  classical
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  letI : Flat F.left := by
    change Flat (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  have hn : ccm3_flatPullbackPrime F.left x (a2g_genPt (a2g_fst X Y) x) ≠ 0 := by
    change a2g_fundCycle (ccm3_inverseIdeal (a2g_fst X Y) x).subschemeι
      (a2g_genPt (a2g_fst X Y) x) ≠ 0
    rw [a2g_fundCycle_of_isIntegral]
    simpa only [a2g_genPt, Function.locallyFinsuppWithin.single_apply, ↓reduceIte] using
      (one_ne_zero : (1 : ℚ) ≠ 0)
  let q := (Order.coheight x).toNat
  have hx : Order.coheight x = (q : ℕ) :=
    (ENat.coe_toNat (a3m_coheight_ne_top X.left x)).symm
  have hcyl : Order.coheight (a2g_genPt (a2g_fst X Y) x) = Order.coheight x :=
    (ccm3_flatPullbackPrime_codimension (X := gagam_product X Y) (Z := X)
      F q x hx _ hn).trans hx.symm
  apply serre_intersection_of_reduced_singleton (gagam_product X Y)
  · rw [graph_coheight_apply X Y nX nY hX hY f x,
      graph_point_coheight X Y nX nY hX hY f, hcyl]
    exact add_comm _ _
  · exact graph_cylinder_intersectionCycle X Y f x

/-- Every supported component of a projection pullback is a prime cylinder. -/
theorem flat_cylinder_support (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (b : AlgebraicCycle X.left ℚ) (v : (gagam_product X Y).left)
    (hv : ccm3_flatPullback (a2g_fst X Y) b v ≠ 0) :
    ∃ x : X.left, v = a2g_genPt (a2g_fst X Y) x := by
  classical
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  letI : Flat F.left := by
    change Flat (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  have hv' : ccm3_flatPullback F.left b v ≠ 0 := hv
  rw [a3i_flatPullback_apply F b v] at hv'
  have hn := right_ne_zero_of_mul hv'
  change a2g_fundCycle (ccm3_inverseIdeal (a2g_fst X Y) (F.left v)).subschemeι v ≠ 0 at hn
  rw [a2g_fundCycle_of_isIntegral] at hn
  refine ⟨F.left v, ?_⟩
  by_contra hne
  apply hn
  change (Function.locallyFinsuppWithin.single (a2g_genPt (a2g_fst X Y) (F.left v))
    (1 : ℚ) : AlgebraicCycle (gagam_product X Y).left ℚ) v = 0
  simp only [Function.locallyFinsuppWithin.single_apply, hne, ite_false]

/-- Intersecting a graph with a projection pullback gives the literal graph pushforward. -/
theorem intersect_graph_flatPullback (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (b : AlgebraicCycle X.left ℚ) :
    a3i_CyclesMeetProperly (gagam_product X Y).left (a2_graphCorr f)
      (ccm3_flatPullback (a2g_fst X Y) b) ∧
    a3i_intersect (gagam_product X Y).left (a2_graphCorr f)
      (ccm3_flatPullback (a2g_fst X Y) b) = a1p_pushforward (a2_graph f).left b := by
  classical
  have hpair (u v : (gagam_product X Y).left)
      (hu : a2_graphCorr f u ≠ 0) (hv : ccm3_flatPullback (a2g_fst X Y) b v ≠ 0) :
      a3i_MeetProperly (gagam_product X Y).left u v ∧
      a3i_intersectPrime (gagam_product X Y).left u v =
        ccm11_intersectionCycle (gagam_product X Y).left
          (ccm3_primeIdeal (gagam_product X Y).left u)
          (ccm3_primeIdeal (gagam_product X Y).left v) := by
    have hueq : u = (a2_graph f).left (genericPoint X.left) := by
      by_contra hne
      exact hu (by simp only [a2_graphCorr, Function.locallyFinsuppWithin.single_apply,
        hne, ite_false])
    obtain ⟨x, hx⟩ := flat_cylinder_support X Y b v hv
    subst u
    subst v
    obtain ⟨hp, heq⟩ := graph_cylinder_serre_prime X Y (dim X.left) (dim Y.left) rfl rfl f x
    exact ⟨hp, heq.trans (graph_cylinder_intersectionCycle X Y f x).symm⟩
  refine ⟨fun u v hu hv => (hpair u v hu hv).1, ?_⟩
  rw [intersect_eq_naive_of_prime_comparison (gagam_product X Y).left _ _
    (fun u v hu hv => (hpair u v hu hv).2)]
  exact a2g_naiveIntersect_graph f b

end HodgeLean.Foundations.Motives
