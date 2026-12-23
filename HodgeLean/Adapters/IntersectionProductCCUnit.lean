module

public import HodgeLean.Adapters.IntersectionProductCCDiag
public import HodgeLean.Adapters.IntersectionProductCycle
public import HodgeLean.Adapters.KleimanProductChartClass
public import HodgeLean.Adapters.KleimanProductCoordinate
public import HodgeLean.Adapters.KleimanProductLocal
public import HodgeLean.Adapters.IntersectionProductTor

@[expose] public section

/-! # Fundamental classes as units in supported products -/

noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs
open scoped ContDiff Manifold

namespace HodgeLean.Adapters

attribute [local irreducible] cycleComponentSupportedInjectiveClass

/-- The comparison of a codimension-zero component is the zero-dimensional normal class.
Source: `hc9k_prime_supportedClass_chart_of_charts` applied to the constant normal map. -/
theorem a3cc2_supportedComparison_zero_normal (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) (hx : Order.coheight x = 0)
    (f : TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X))ᶜ ⟶
      puncturedPair ℂ 0) :
    ccm16_supportedComparison X (cycleComponentAnalyticClosedSupport X x) 0
      (cycleComponentSupportedInjectiveClass X x hx) =
      relativeCohomologyMap ℚ 0 f (normalizedPointCoclass 0) := by
  have htop : cycleComponentAnalyticClosedSupport X x = ⊤ := by
    rw [eq_genericPoint_of_coheight_zero x hx, cycleComponentAnalyticClosedSupport_genericPoint]
  let g : C((⊤ : Opens (ComplexPoint X)), Fin 0 → ℂ) := 0
  have hg : ∀ u : (⊤ : Opens (ComplexPoint X)),
      g u = 0 ↔ u.1 ∈ cycleComponentAnalyticClosedSupport X x := by
    intro u
    rw [htop]
    exact iff_of_true rfl (Set.mem_univ _)
  have hc := hc9k_prime_supportedClass_chart_of_charts X (dim X.left) 0 x hx ⊤ g hg
    (contMDiff_const (c := (0 : Fin 0 → ℂ)))
    (fun _ _ v => ⟨0, Subsingleton.elim (α := Fin 0 → ℂ) _ v⟩)
  have hi : neighborhoodSupportInclusionPairMap
      (show ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from le_top)
      (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) = 𝟙 _ := rfl
  rw [hi, relativeCohomologyMap_id] at hc
  have hc' := congrArg (relativeCohomologyMap ℚ 0
    (ccm16_fullPairIso (TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X x)).hom) hc
  change ccm16_supportedComparison X _ 0 _ = _ at hc'
  refine hc'.trans ?_
  erw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  apply congrArg (fun k => relativeCohomologyMap ℚ 0 k (normalizedPointCoclass 0))
  apply MorphismProperty.Arrow.Hom.ext
  · ext u
    apply Subtype.ext
    exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
  · ext u
    exact Subsingleton.elim (α := Fin 0 → ℂ) _ _

#print axioms a3cc2_supportedComparison_zero_normal

/-- Enlarging a support to itself acts as the identity.
Source: naturality of the supported singular comparison. -/
theorem a3cc2_supportEnlarge_self (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (u : H_[S]^n(X; ℚ)) :
    supportEnlarge X (le_refl S) n u = u := by
  apply (supportedSingularClass X S n).injective
  rw [supportedSingularClass_restrict]
  change relativeCohomologyMap ℚ n (𝟙 _) _ = _
  rw [relativeCohomologyMap_id]
  rfl

#print axioms a3cc2_supportEnlarge_self

/-- The comparison respects transport along equal supports and degrees.
Source: the identity law for support enlargement. -/
theorem a3cc2_supportedComparison_enlarge_cast (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S T : Closeds (ComplexPoint X)) (hST : S = T) (m n : ℕ) (hmn : m = n)
    (u : H_[S]^m(X; ℚ)) :
    ccm16_supportedComparison X T n
      (hmn ▸ supportEnlarge X hST.le m u) =
      hc9kc_transport hST hmn (ccm16_supportedComparison X S m u) := by
  subst T n
  rw [a3cc2_supportEnlarge_self]
  rfl

#print axioms a3cc2_supportedComparison_enlarge_cast

/-- A codimension-zero component acts as a left unit on any supported class.
Source: the relative Alexander--Whitney unit law and the component normalization. -/
theorem a3cc2_supportedCup_zero_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) (hx : Order.coheight x = 0)
    (T : Closeds (ComplexPoint X)) (n : ℕ) (v : H_[T]^n(X; ℚ))
    (hT : T = cycleComponentAnalyticClosedSupport X x ⊓ T) :
    ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x) T 0 n
      (cycleComponentSupportedInjectiveClass X x hx) v =
      (Nat.zero_add n).symm ▸ supportEnlarge X hT.le n v := by
  have htop : cycleComponentAnalyticClosedSupport X x = ⊤ := by
    rw [eq_genericPoint_of_coheight_zero x hx, cycleComponentAnalyticClosedSupport_genericPoint]
  let f : TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X))ᶜ ⟶
        puncturedPair ℂ 0 :=
    TopPair.ofSubsetHom (TopCat.ofHom (0 : C(ComplexPoint X, Fin 0 → ℂ)))
      (fun a ha => False.elim (ha (by rw [htop]; trivial)))
  apply (ccm16_supportedComparison X _ (0 + n)).injective
  rw [a3cc2_supportedCup_diagonal, a3cc2_diagonal_relativeExternal,
    a3cc2_supportedComparison_zero_normal X x hx f,
    a3cc2_supportedComparison_enlarge_cast X T _ hT n (0 + n) (Nat.zero_add n).symm]
  exact a3cc2_relativeCup_normalPair_zero (TopCat.of (ComplexPoint X)) _ T
    (fun a _ => by rw [htop]; trivial) hT n f _

#print axioms a3cc2_supportedCup_zero_left

/-- Intersecting with a codimension-zero component leaves the other generic component.
Source: the description of irreducible components of a prime support. -/
theorem a3cc2_intersection_component_zero_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] (x y : X.left) (hx : Order.coheight x = 0)
    (w : (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) :
    (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w = y := by
  apply (a3c_mem_irreducibleComponents_iff _ y ?_ w).mp hw
  rw [Scheme.IdealSheafData.support_sup, Closeds.coe_inf,
    a3c_support_primeIdeal, a3c_support_primeIdeal,
    eq_genericPoint_of_coheight_zero x hx, (genericPoint_spec X.left).def]
  exact Set.univ_inter _

#print axioms a3cc2_intersection_component_zero_left

/-- The Serre coefficient of a prime component against the whole scheme is one.
Source: Tor symmetry and `a3c_serreMult_self_genericPoint`. -/
theorem a3cc2_serreMult_zero_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] (x y : X.left) (hx : Order.coheight x = 0) :
    a3i_serreMult X.left y x y = 1 := by
  have hsymm : a3i_serreMult X.left y x y = a3i_serreMult X.left y y x := by
    unfold a3i_serreMult a3i_torModule
    apply Finset.sum_congr rfl
    intro i _
    rw [a3l_length_tor_symm]
  rw [hsymm, eq_genericPoint_of_coheight_zero x hx]
  exact a3c_serreMult_self_genericPoint X.left y

#print axioms a3cc2_serreMult_zero_left

/-- A left fundamental component has the Serre coefficient in every codimension.
Source: the supported unit law and the generic-point Tor calculation. -/
theorem a3cc2_supportedCup_serre_zero_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (x y z : X.left) (hx : Order.coheight x = 0)
    (hy : Order.coheight y = q) (hz : Order.coheight z = q) (hzy : z = y)
    (hle : cycleComponentAnalyticClosedSupport X z ≤
      cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y) :
    ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
      (cycleComponentAnalyticClosedSupport X y) 0 (2 * q)
      (cycleComponentSupportedInjectiveClass X x hx)
      (cycleComponentSupportedInjectiveClass X y hy) =
    (Nat.zero_add (2 * q)).symm ▸
      (a3i_serreMult X.left z x y • supportEnlarge X hle (2 * q)
        (cycleComponentSupportedInjectiveClass X z hz)) := by
  subst z
  rw [a3cc2_serreMult_zero_left X x y hx, one_smul]
  exact a3cc2_supportedCup_zero_left X x hx _ _ _ (by
    rw [eq_genericPoint_of_coheight_zero x hx,
      cycleComponentAnalyticClosedSupport_genericPoint, top_inf_eq])

#print axioms a3cc2_supportedCup_serre_zero_left

/-- A codimension-zero component acts as a right unit on any supported class.
Source: the relative Alexander--Whitney unit law and the component normalization. -/
theorem a3cc2_supportedCup_zero_right (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : X.left) (hy : Order.coheight y = 0)
    (S : Closeds (ComplexPoint X)) (n : ℕ) (u : H_[S]^n(X; ℚ))
    (hS : S = S ⊓ cycleComponentAnalyticClosedSupport X y) :
    ccm16_supportedCup X S (cycleComponentAnalyticClosedSupport X y) n 0
      u (cycleComponentSupportedInjectiveClass X y hy) =
      supportEnlarge X hS.le n u := by
  have htop : cycleComponentAnalyticClosedSupport X y = ⊤ := by
    rw [eq_genericPoint_of_coheight_zero y hy, cycleComponentAnalyticClosedSupport_genericPoint]
  let f : TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X y : Set (ComplexPoint X))ᶜ ⟶
        puncturedPair ℂ 0 :=
    TopPair.ofSubsetHom (TopCat.ofHom (0 : C(ComplexPoint X, Fin 0 → ℂ)))
      (fun a ha => False.elim (ha (by rw [htop]; trivial)))
  apply (ccm16_supportedComparison X _ (n + 0)).injective
  refine (a3cc2_supportedCup_diagonal X S _ n 0 u
    (cycleComponentSupportedInjectiveClass X y hy)).trans ?_
  rw [a3cc2_diagonal_relativeExternal,
    a3cc2_supportedComparison_zero_normal X y hy f]
  exact (a3cc2_relativeCup_normalPair_zero_right (TopCat.of (ComplexPoint X)) S _
    (fun a _ => by rw [htop]; trivial) hS n f _).trans
      (a3cc2_supportedComparison_enlarge_cast X S _ hS n n rfl u).symm

#print axioms a3cc2_supportedCup_zero_right

/-- A codimension-zero right factor leaves the other intersection component.
Source: the description of irreducible components of a prime support. -/
theorem a3cc2_intersection_component_zero_right (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] (x y : X.left) (hy : Order.coheight y = 0)
    (w : (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) :
    (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w = x := by
  apply (a3c_mem_irreducibleComponents_iff _ x ?_ w).mp hw
  rw [Scheme.IdealSheafData.support_sup, Closeds.coe_inf,
    a3c_support_primeIdeal, a3c_support_primeIdeal,
    eq_genericPoint_of_coheight_zero y hy, (genericPoint_spec X.left).def]
  exact Set.inter_univ _

#print axioms a3cc2_intersection_component_zero_right

/-- A right fundamental component has the Serre coefficient in every codimension.
Source: the supported unit law and the generic-point Tor calculation. -/
theorem a3cc2_supportedCup_serre_zero_right (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (x y z : X.left) (hx : Order.coheight x = p)
    (hy : Order.coheight y = 0) (hz : Order.coheight z = p) (hzx : z = x)
    (hle : cycleComponentAnalyticClosedSupport X z ≤
      cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y) :
    ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
      (cycleComponentAnalyticClosedSupport X y) (2 * p) 0
      (cycleComponentSupportedInjectiveClass X x hx)
      (cycleComponentSupportedInjectiveClass X y hy) =
      a3i_serreMult X.left z x y • supportEnlarge X hle (2 * p)
        (cycleComponentSupportedInjectiveClass X z hz) := by
  subst z
  have hm : a3i_serreMult X.left x x y = 1 := by
    rw [eq_genericPoint_of_coheight_zero y hy]
    exact a3c_serreMult_self_genericPoint X.left x
  rw [hm, one_smul]
  exact a3cc2_supportedCup_zero_right X y hy _ _ _ (by
    rw [eq_genericPoint_of_coheight_zero y hy,
      cycleComponentAnalyticClosedSupport_genericPoint, inf_top_eq])

#print axioms a3cc2_supportedCup_serre_zero_right

end HodgeLean.Adapters
