module

public import HodgeLean.Adapters.CycleClassFlatComparisonCore
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenSheafification
public import HodgeLean.Adapters.CycleClassSmoothChartsDefs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
public import HodgeLean.Adapters.CycleClassSmoothChartsProofsPart1

@[expose] public section

noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.Limits
open Filter Topology

open HodgeLean.RealDefs AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Adapters

-- Match the Ext universe of the rational support comparison.
set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => TopCat.Sheaf.supportH.{0, 0}

attribute [local instance] overSpecAlgebra

/-- Intersections of distinct equal-coheight component closures have higher coheight.
Source: `Order.coheight_strictAnti` and `Order.coheight_add_one_le`. -/
theorem ccm5_intersection_coheight_lower_bound
    (X : Scheme) (q : ℕ) (x y z : X) (hxy : x ≠ y)
    (hx : Order.coheight x = q) (hy : Order.coheight y = q)
    (hzx : z ∈ closure ({x} : Set X)) (hzy : z ∈ closure ({y} : Set X)) :
    (q + 1 : ℕ∞) ≤ Order.coheight z := by
  have hzx' : z ≤ x := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr hzx)
  have hzy' : z ≤ y := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr hzy)
  have hzx_ne : z ≠ x := by
    intro heq
    subst z
    have hlt : x < y := lt_iff_le_not_ge.mpr ⟨hzy', fun hyx =>
      hxy (((Scheme.le_iff_specializes.mp hyx).antisymm
        (Scheme.le_iff_specializes.mp hzy')).eq)⟩
    have h := Order.coheight_strictAnti hlt (by rw [hy]; exact WithTop.coe_lt_top q)
    rw [hx, hy] at h
    exact (lt_irrefl _ h)
  simpa only [hx] using Order.coheight_add_one_le (lt_iff_le_not_ge.mpr ⟨hzx', fun hxz =>
    hzx_ne (((Scheme.le_iff_specializes.mp hxz).antisymm
      (Scheme.le_iff_specializes.mp hzx')).eq)⟩)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A prime component's generic point avoids its singular boundary.
Source: generic smoothness over a perfect field and uniqueness of generic points. -/
theorem ccm5_generic_not_mem_singularBoundary
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) : x ∉ cycleComponentSingularAmbientClosedFiltration X x 0 := by
  let Y := cycleComponent X.left x
  let i := cycleComponentι X.left x
  have hg : i (genericPoint Y) = x := by
    have hr : Set.range (fun y : Y => i y) = closure ({x} : Set X.left) :=
      range_cycleComponentι X.left x
    have hh : IsGenericPoint (i (genericPoint Y))
        (closure (Set.range (fun y : Y => i y))) := by
      simpa only [Set.image_univ] using (genericPoint_spec Y).image i.continuous
    rw [hr, closure_closure] at hh
    exact hh.eq isGenericPoint_closure
  rintro ⟨y, hy, he⟩
  have hey : y = genericPoint Y := i.isClosedEmbedding.injective (he.trans hg.symm)
  subst y
  exact hy (i ≫ X.hom).genericPoint_mem_smoothLocus_of_perfectField

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Every point of the singular boundary has coheight strictly above the component.
Source: generic smoothness and `Order.coheight_add_one_le`. -/
theorem ccm5_singularBoundary_coheight_lower_bound
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (x z : X.left) (hx : Order.coheight x = q)
    (hz : z ∈ cycleComponentSingularAmbientClosedFiltration X x 0) :
    ((q + 1 : ℕ) : ℕ∞) ≤ Order.coheight z := by
  have hzx : z ≤ x := by
    apply Scheme.le_iff_specializes.mpr
    apply specializes_iff_mem_closure.mpr
    rw [← range_cycleComponentι X.left x]
    obtain ⟨y, _, hy⟩ := hz
    exact ⟨y, hy⟩
  have hlt : z < x := lt_iff_le_not_ge.mpr ⟨hzx, fun hxz => by
    have he : z = x := ((Scheme.le_iff_specializes.mp hxz).antisymm
      (Scheme.le_iff_specializes.mp hzx)).eq
    exact ccm5_generic_not_mem_singularBoundary X x (he ▸ hz)⟩
  simpa only [hx, Nat.cast_add, Nat.cast_one] using Order.coheight_add_one_le hlt


/-- Membership in a finite supremum of closed sets is membership in one summand.
Source: `Closeds.coe_finset_sup`. -/
theorem ccm5_mem_finite_iSup {T : Type*} [TopologicalSpace T]
    {ι : Type*} [Fintype ι] (S : ι → Closeds T) (z : T) :
    z ∈ (⨆ i, S i) ↔ ∃ i, z ∈ S i := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  change z ∈ (↑(Finset.univ.sup S) : Set T) ↔ _
  rw [Closeds.coe_finset_sup, Finset.sup_eq_iSup]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Function.comp_apply]
  rfl


/-- The removed boundary has no supported cohomology below degree `2(q+1)`.
Source: stratified local support vanishing, extending
`cycleComponentSingularBoundaryRelH_isZero_of_lt` to the finite boundary union. -/
theorem ccm5_componentBoundary_vanishing_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r q : ℕ) (x : Fin r → X.left) (hx : Function.Injective x)
    (hc : ∀ i, Order.coheight (x i) = q) (n : ℕ) (hn : n < 2 * (q + 1)) :
    Subsingleton (TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X))
      (ccm5_componentBoundary X r x)
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) := by
  classical
  let C (i : Fin r) : Closeds X.left := ⟨closure ({x i} : Set X.left), isClosed_closure⟩
  let S : Closeds X.left :=
    (⨆ i, cycleComponentSingularAmbientClosedFiltration X (x i) 0) ⊔
      ⨆ i, ⨆ j, if i = j then ⊥ else C i ⊓ C j
  have hcodim : ∀ z ∈ S, ((q + 1 : ℕ) : ℕ∞) ≤ Order.coheight z := by
    intro z hz
    change (z ∈ (⨆ i, cycleComponentSingularAmbientClosedFiltration X (x i) 0) ∨
      z ∈ (⨆ i, ⨆ j, if i = j then ⊥ else C i ⊓ C j)) at hz
    rcases hz with hz | hz
    · obtain ⟨i, hi⟩ := (ccm5_mem_finite_iSup _ z).mp hz
      exact ccm5_singularBoundary_coheight_lower_bound X q (x i) z (hc i) hi
    · obtain ⟨i, hi⟩ := (ccm5_mem_finite_iSup _ z).mp hz
      obtain ⟨j, hj⟩ := (ccm5_mem_finite_iSup _ z).mp hi
      by_cases hij : i = j
      · rw [ite_eq_left hij] at hj
        exact False.elim hj
      · rw [ite_eq_right hij] at hj
        simpa only [Nat.cast_add, Nat.cast_one] using
          ccm5_intersection_coheight_lower_bound X.left q (x i) (x j) z
            (fun he => hij (hx he)) (hc i) (hc j) hj.1 hj.2
  have he : S.preimage (continuous_underlying_to_zariski X) =
      ccm5_componentBoundary X r x := by
    ext z
    change (z.underlying ∈ (⨆ i, cycleComponentSingularAmbientClosedFiltration X (x i) 0) ∨
      z.underlying ∈ (⨆ i, ⨆ j, if i = j then ⊥ else C i ⊓ C j)) ↔
      (z ∈ (⨆ i, cycleComponentSingularAnalyticClosedFiltration X (x i) 0) ∨
      z ∈ (⨆ i, ⨆ j, if i = j then ⊥ else
        cycleComponentAnalyticClosedSupport X (x i) ⊓ cycleComponentAnalyticClosedSupport X (x j)))
    simp only [ccm5_mem_finite_iSup]
    apply or_congr
    · rfl
    · apply exists_congr
      intro i
      apply exists_congr
      intro j
      split_ifs <;> rfl
  rw [← he]
  exact ccm5_closed_supportH_subsingleton_of_coheight X S (q + 1) n hcodim hn

/-- Removing the boundary preserves the degree `2q` supported group of the union.
Source: the localization sequence and boundary vanishing in degrees `2q` and `2q+1`. -/
theorem ccm5_componentRestriction_bijective_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r q : ℕ) (x : Fin r → X.left) (hx : Function.Injective x)
    (hc : ∀ i, Order.coheight (x i) = q) :
    Function.Bijective (ccm5_componentRestriction X r x (2 * q)) := by
  let S : Closeds (ComplexPoint X) :=
    ⨆ i, cycleComponentAnalyticClosedSupport X (x i)
  let B : Closeds (ComplexPoint X) := ccm5_componentBoundary X r x
  have hB : B ≤ S := by
    dsimp only [B, S, ccm5_componentBoundary]
    apply sup_le
    · apply iSup_le
      intro i y hy
      apply le_iSup (fun j => cycleComponentAnalyticClosedSupport X (x j)) i
      obtain ⟨z, _, hz⟩ := hy
      change y.underlying ∈ closure ({x i} : Set X.left)
      rw [← range_cycleComponentι X.left (x i)]
      exact ⟨z, hz⟩
    · apply iSup_le
      intro i
      apply iSup_le
      intro j
      split_ifs
      · exact bot_le
      · exact (inf_le_left.trans (le_iSup
          (fun k => cycleComponentAnalyticClosedSupport X (x k)) i))
  have hSB : S.compl ≤ B.compl := fun _ hyS hyB => hyS (hB hyB)
  have hinter : S.compl ⊓ B.compl = S.compl := inf_eq_left.mpr hSB
  let F := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
    (AddCommGrpCat.of ℚ)
  let f : S.compl ⟶ B.compl := homOfLE hSB
  let g : B.compl ⟶ ⊤ := homOfLE le_top
  have h₀ : Limits.IsZero (AddCommGrpCat.of (TopCat.Sheaf.supportH
      (TopCat.of (ComplexPoint X)) B F (2 * q))) := by
    letI := ccm5_componentBoundary_vanishing_aux X r q x hx hc (2 * q) (by omega)
    exact AddCommGrpCat.isZero_of_subsingleton _
  have h₁ : Limits.IsZero (AddCommGrpCat.of (TopCat.Sheaf.supportH
      (TopCat.of (ComplexPoint X)) B F (2 * q + 1))) := by
    letI := ccm5_componentBoundary_vanishing_aux X r q x hx hc (2 * q + 1) (by omega)
    exact AddCommGrpCat.isZero_of_subsingleton _
  haveI := CategoryTheory.Sheaf.relH.isIso_restrict_of_isZero.{0, 0, 0} F f g (2 * q) h₀ h₁
  have hbij := ConcreteCategory.bijective_of_isIso
    (AddCommGrpCat.ofHom (CategoryTheory.Sheaf.relH.restrict.{0, 0, 0} F (f ≫ g) f (𝟙 _) g
      (Subsingleton.elim _ _) (2 * q)))
  have aux (U : Opens (ComplexPoint X)) (hU : U = S.compl)
      (p : S.compl ⟶ ⊤) (hp : p = f ≫ g)
      (f' : U ⟶ B.compl) (a : U ⟶ S.compl) (w : f' ≫ g = a ≫ p) :
      Function.Bijective
        (CategoryTheory.Sheaf.relH.restrict.{0, 0, 0} F p f' a g w (2 * q)) := by
    subst U
    subst p
    have ef' : f' = f := Subsingleton.elim _ _
    have ea : a = 𝟙 _ := Subsingleton.elim _ _
    subst f'
    subst a
    exact hbij
  exact aux (S.compl ⊓ B.compl) hinter
    (homOfLE le_top) (Subsingleton.elim _ _)
    (homOfLE inf_le_right) (homOfLE inf_le_left) (Subsingleton.elim _ _)

/-- The component sum on the good open is bijective in every degree.
Source: finite disjoint-support additivity after removing the defined boundary. -/
theorem ccm5_separated_supportSum_bijective_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r : ℕ) (x : Fin r → X.left) (n : ℕ) :
    Function.Bijective (ccm5_supportSum
      (TopCat.of (ccm5_componentBoundary X r x).compl)
      ((TopCat.Sheaf.constantFunctor
        (TopCat.of (ccm5_componentBoundary X r x).compl)).obj (AddCommGrpCat.of ℚ))
      r (ccm5_separatedComponentSupport X r x) n) := by
  classical
  apply ccm5_disjoint_supportSum_bijective_aux
  intro i j hij
  rw [disjoint_iff]
  apply le_antisymm
  · intro z hz
    have hb : cycleComponentAnalyticClosedSupport X (x i) ⊓
        cycleComponentAnalyticClosedSupport X (x j) ≤ ccm5_componentBoundary X r x := by
      unfold ccm5_componentBoundary
      apply le_sup_of_le_right
      apply le_iSup_of_le i
      apply le_iSup_of_le j
      simp only [ite_eq_right hij, le_refl]
    exact (z.property (hb hz)).elim
  · exact bot_le

/-- The complete inverse support is the union over every nonzero coefficient.
Source: inverse-image ideal support and generic points of irreducible components. -/
theorem ccm5_inverseAnalyticSupport_eq_component_union_aux
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) :
    (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x) :
        Set (ComplexPoint X)) =
      ⋃ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        (cycleComponentAnalyticClosedSupport X z.1 : Set (ComplexPoint X)) := by
  let I := ccm3_inverseIdeal f.left x
  have hrange : Set.range I.subschemeι = f.left ⁻¹' closure ({x} : Set Z.left) := by
    rw [I.range_subschemeι]
    simp only [I, ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap,
      ccm3_primeIdeal]
    rfl
  ext a
  change f.left a.underlying ∈ closure ({x} : Set Z.left) ↔ _
  constructor
  · intro ha
    have har : a.underlying ∈ Set.range I.subschemeι := by
      rw [hrange]
      exact ha
    obtain ⟨b, hb⟩ := har
    let C := irreducibleComponent b
    have hC : C ∈ irreducibleComponents I.subscheme :=
      irreducibleComponent_mem_irreducibleComponents b
    let y := hC.1.genericPoint
    have hy : closure ({y} : Set I.subscheme) = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
    have hz : ccm3_flatPullbackPrime f.left x (I.subschemeι y) ≠ 0 :=
      (ccm3_flatPullbackPrime_support f x _).mpr ⟨y, rfl, hy ▸ hC⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨I.subschemeι y, hz⟩, ?_⟩
    change a.underlying ∈ closure ({I.subschemeι y} : Set X.left)
    rw [← hb]
    have hbc : b ∈ closure ({y} : Set I.subscheme) := hy.symm ▸ mem_irreducibleComponent
    have him := image_closure_subset_closure_image I.subschemeι.continuous
      (s := ({y} : Set I.subscheme))
    simpa only [Set.image_singleton] using him ⟨b, hbc, rfl⟩
  · intro ha
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp ha
    obtain ⟨y, heq, hy⟩ := (ccm3_flatPullbackPrime_support f x z.1).mp z.2
    change a.underlying ∈ closure ({z.1} : Set X.left) at hz
    have hclosed : IsClosed (f.left ⁻¹' closure ({x} : Set Z.left)) :=
      isClosed_closure.preimage f.left.continuous
    apply (hclosed.closure_subset_iff.mpr ?_) hz
    rw [Set.singleton_subset_iff, ← heq, ← hrange]
    exact ⟨y, rfl⟩




/-- The finite enumeration covers the entire inverse analytic support.
Source: generic-component support union and `ccm5_primeEnumeration`. -/
theorem ccm5_inverseAnalyticSupport_eq_enumerated_union_aux
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) :
    (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x) :
        Set (ComplexPoint X)) =
      ⋃ i, (cycleComponentAnalyticClosedSupport X
        (ccm5_primeEnumeration f x i).1 : Set (ComplexPoint X)) := by
  rw [ccm5_inverseAnalyticSupport_eq_component_union_aux]
  ext a
  constructor
  · intro ha
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨(ccm5_primeEnumeration f x).symm z, by
      simpa only [Equiv.apply_symm_apply] using hz⟩
  · intro ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨ccm5_primeEnumeration f x i, hi⟩

local instance ccm5_relHGroup (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (U V : Opens T) (f : U ⟶ V) (n : ℕ) :
    AddCommGroup (CategoryTheory.Sheaf.relH F n f) :=
  CategoryTheory.Abelian.Ext.instAddCommGroup

/-- Restriction of supported cohomology to an ambient open.
Source: `CategoryTheory.Sheaf.relH.restrict`. -/
def ccm5_supportOpenRestriction (T : TopCat.{0})
    (F : TopCat.Sheaf AddCommGrpCat T) (S : Closeds T) (U : Opens T) (n : ℕ) :=
  CategoryTheory.Sheaf.relH.restrict F
    (homOfLE (show S.compl ≤ ⊤ from le_top))
    (homOfLE (show S.compl ⊓ U ≤ U from inf_le_right))
    (homOfLE inf_le_left) (homOfLE le_top) (Subsingleton.elim _ _) n

example (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (S : Closeds T) (U : Opens T) (n : ℕ) :
    ccm5_supportOpenRestriction T F S U n 0 = 0 := map_zero _

/-- The component restriction is the ambient-open restriction of its support union. -/
theorem ccm5_componentRestriction_eq_openRestriction
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r : ℕ) (x : Fin r → X.left) (n : ℕ) :
    HEq (ccm5_componentRestriction X r x n)
      (ccm5_supportOpenRestriction (TopCat.of (ComplexPoint X))
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
          (AddCommGrpCat.of ℚ))
        (⨆ i, cycleComponentAnalyticClosedSupport X (x i))
        (ccm5_componentBoundary X r x).compl n) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Restricting an ambient open commutes with enlarging its closed support. -/
theorem ccm5_supportOpenRestriction_enlarge (T : TopCat.{0})
    (F : TopCat.Sheaf AddCommGrpCat T) {S S' : Closeds T} (h : S ≤ S')
    (U : Opens T) (n : ℕ) (z : TopCat.Sheaf.supportH T S F n) :
    ccm5_supportOpenRestriction T F S' U n
      (CategoryTheory.Sheaf.relH.restrict F
        (homOfLE (show S.compl ≤ ⊤ from le_top))
        (homOfLE (show S'.compl ≤ ⊤ from le_top))
        (homOfLE (show S'.compl ≤ S.compl from fun _ hz hs => hz (h hs)))
        (𝟙 _) (Subsingleton.elim _ _) n z) =
      CategoryTheory.Sheaf.relH.restrict F
        (homOfLE (show S.compl ⊓ U ≤ U from inf_le_right))
        (homOfLE (show S'.compl ⊓ U ≤ U from inf_le_right))
        (homOfLE (inf_le_inf_right U
          (show S'.compl ≤ S.compl from fun _ hz hs => hz (h hs))))
        (𝟙 _) (Subsingleton.elim _ _) n
        (ccm5_supportOpenRestriction T F S U n z) := by
  unfold ccm5_supportOpenRestriction CategoryTheory.Sheaf.relH.restrict
  change (CategoryTheory.Abelian.Ext.mk₀ _).comp
      ((CategoryTheory.Abelian.Ext.mk₀ _).comp z (zero_add n)) (zero_add n) =
    (CategoryTheory.Abelian.Ext.mk₀ _).comp
      ((CategoryTheory.Abelian.Ext.mk₀ _).comp z (zero_add n)) (zero_add n)
  rw [CategoryTheory.Abelian.Ext.mk₀_comp_mk₀_assoc,
    CategoryTheory.Abelian.Ext.mk₀_comp_mk₀_assoc,
    ← CategoryTheory.Sheaf.pairSheafMap_comp,
    ← CategoryTheory.Sheaf.pairSheafMap_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The supported injective-to-singular comparison respects restriction of the ambient open. -/
theorem ccm5_injectiveSectionEquiv_restrict
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) {U V : Opens (ComplexPoint X)}
    (h : U ≤ V) (n : ℕ)
    (z : (((TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X)) V).mapHomologicalComplex
      ℤᵘᵖ).obj (complexSupportInjectiveComplex X S)).homology (n : ℤ)) :
    complexSupportInjectiveSectionCohomologyEquiv X S U n
      (HomologicalComplex.homologyMap
        (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
          (complexSupportInjectiveComplex X S) (homOfLE h)) (n : ℤ) z) =
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap h (S : Set _))
        (complexSupportInjectiveSectionCohomologyEquiv X S V n z) := by
  let : ∀ W : Opens (ComplexPoint X), ParacompactSpace W := openParacompactSpace X
  let eU := complexSupportedSingularInjectiveHomologyIso X S.compl U (n : ℤ)
  let eV := complexSupportedSingularInjectiveHomologyIso X S.compl V (n : ℤ)
  have hn : HomologicalComplex.homologyMap
        (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
          (supportedRationalSingularCochainComplex (TopCat.of (ComplexPoint X)) S.compl)
          (homOfLE h)) (n : ℤ) ≫ eU.hom =
      eV.hom ≫ HomologicalComplex.homologyMap
        (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
          (complexSupportInjectiveComplex X S) (homOfLE h)) (n : ℤ) := by
    change HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _ =
      HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact (((TopCat.Sheaf.supportEvaluationRestriction (TopCat.of (ComplexPoint X))
      (homOfLE h)).mapHomologicalComplex ℤᵘᵖ).naturality
      (complexSupportedSingularToAmbientInjective X S.compl)).symm
  have hi : (HomologicalComplex.homologyMap
        (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
          (complexSupportInjectiveComplex X S) (homOfLE h)) (n : ℤ)) ≫ eU.inv =
      eV.inv ≫ HomologicalComplex.homologyMap
        (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
          (supportedRationalSingularCochainComplex (TopCat.of (ComplexPoint X)) S.compl)
          (homOfLE h)) (n : ℤ) := by
    apply (cancel_mono eU.hom).1
    simp only [Category.assoc, eU.inv_hom_id, hn,
      Iso.inv_hom_id_assoc]
    exact Category.comp_id _
  change supportedRationalSingularSectionCohomologyEquivSupportComplement
      (TopCat.of (ComplexPoint X)) S S.isClosed U n (eU.inv _) = _
  have hi' := ConcreteCategory.congr_hom hi z
  change eU.inv (HomologicalComplex.homologyMap
      (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
        (complexSupportInjectiveComplex X S) (homOfLE h)) (n : ℤ) z) =
    HomologicalComplex.homologyMap
      (TopCat.Sheaf.sectionComplexRestriction (TopCat.of (ComplexPoint X)) ℤᵘᵖ
        (supportedRationalSingularCochainComplex (TopCat.of (ComplexPoint X)) S.compl)
        (homOfLE h)) (n : ℤ) (eV.inv z) at hi'
  rw [hi']
  exact supportedRationalSingularSectionCohomologyEquivSupportComplement_naturality
    (TopCat.of (ComplexPoint X)) S S.isClosed (homOfLE h) n _

/-- Relative Ext on an ambient open, compared with relative singular cohomology.
Source: `relHAddEquivSupportedSectionsHomology` and
`complexSupportInjectiveSectionCohomologyEquiv`. -/
def ccm5_supportedSingularClassOnOpen
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (U : Opens (ComplexPoint X)) (n : ℕ) :=
  (@TopCat.Sheaf.relHAddEquivSupportedSectionsHomology
    (TopCat.of (ComplexPoint X)) S.compl U (S.compl ⊓ U) (inf_comm _ _) inferInstance
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ))
    (ambientRationalInjectiveComplex X) (ambientRationalInjectiveComplex_isKInjective X)
    (ambientRationalInjectiveSingleAugmentation X)
    (ambientRationalInjectiveSingleAugmentation_quasiIso X) n).trans
      (complexSupportInjectiveSectionCohomologyEquiv X S U n)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (U : Opens (ComplexPoint X)) (n : ℕ) :
    Function.Bijective (ccm5_supportedSingularClassOnOpen X S U n) :=
  (ccm5_supportedSingularClassOnOpen X S U n).bijective

set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a supported class agrees with restricting its relative singular class. -/
theorem ccm5_supportedSingularClassOnOpen_restrict
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (U : Opens (ComplexPoint X)) (n : ℕ)
    (z : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    ccm5_supportedSingularClassOnOpen X S U n
      (ccm5_supportOpenRestriction (TopCat.of (ComplexPoint X))
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
          (AddCommGrpCat.of ℚ)) S U n z) =
      relativeCohomologyMap ℚ n
        (neighborhoodSupportInclusionPairMap (show U ≤ ⊤ from le_top) (S : Set _))
        (supportedSingularClass X S n z) := by
  have := ambientRationalInjectiveComplex_isKInjective X
  have := ambientRationalInjectiveSingleAugmentation_quasiIso X
  have h := TopCat.Sheaf.relHAddEquivSupportedSectionsHomology_restrict
    (TopCat.of (ComplexPoint X)) (top_inf_eq S.compl) (inf_comm U S.compl)
    (le_refl S.compl) (show U ≤ ⊤ from le_top) (inf_le_left : S.compl ⊓ U ≤ S.compl)
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ))
    (ambientRationalInjectiveComplex X) (ambientRationalInjectiveSingleAugmentation X) n z
  rw [TopCat.Sheaf.supportedSectionsRestriction_refl] at h
  dsimp only [ccm5_supportedSingularClassOnOpen, AddEquiv.trans_apply,
    supportedSingularClass, rationalSupportAddEquivSupportedInjectiveHomology]
  exact (congrArg (complexSupportInjectiveSectionCohomologyEquiv X S U n) h).trans
    (ccm5_injectiveSectionEquiv_restrict X S (U := U) (V := ⊤) le_top n
      (rationalSupportAddEquivSupportedInjectiveHomology X S n z))

/-- The ambient germ factors through the relative Ext restriction on any containing open. -/
theorem ccm5_supportGerm_via_openRestriction
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (U : Opens (ComplexPoint X)) (n : ℕ)
    (a : ComplexPoint X) (ha : a ∈ U)
    (z : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X)) (S : Set _) n U a ha
      (ccm5_supportedSingularClassOnOpen X S U n
        (ccm5_supportOpenRestriction (TopCat.of (ComplexPoint X))
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
            (AddCommGrpCat.of ℚ)) S U n z)) = ccm5_supportGerm X S n a z := by
  rw [ccm5_supportedSingularClassOnOpen_restrict]
  exact supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (S : Set _) n (U := U) (V := ⊤) le_top a ha (supportedSingularClass X S n z)

open CategoryTheory.Limits Opposite TopCat.Sheaf in
/-- Lower cohomology-sheaf vanishing makes the section cohomology presheaf a sheaf. -/
theorem ccm5_sectionCohomology_isSheaf_lowest (T : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat T) ℤ)
    (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero (K.homology j))
    (hflasque : ∀ j, (K.X j).IsFlasque) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology T)
      (sectionCohomologyPresheaf T K n) := by
  have hi (V : (Opens T)ᵒᵖ) :
      IsIso ((sectionCohomologyPresheafToSheaf T K n).app V) := by
    let := sectionCohomologyToSheafSection_isIso_lowest T K N n hK hflasque V.unop
    change IsIso ((sectionCohomologyPresheafOnOpenIso T K n V.unop).hom ≫
      (sectionCohomologyPresheafToSheaf T K n).app V) at this
    exact IsIso.of_isIso_comp_left (sectionCohomologyPresheafOnOpenIso T K n V.unop).hom _
  let := NatIso.isIso_of_isIso_app (sectionCohomologyPresheafToSheaf T K n)
  exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff
    (asIso (sectionCohomologyPresheafToSheaf T K n))).mpr (K.homology n).property

open CategoryTheory.Limits Opposite TopCat.Sheaf in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lower vanishing on an open makes its restricted section cohomology presheaf a sheaf. -/
theorem ccm5_restrictedSectionCohomology_isSheaf_lowest (T : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat T) ℤ)
    (U : Opens T) (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero
      ((((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex
        ℤᵘᵖ).obj K).homology j))
    (hflasque : ∀ j, (K.X j).IsFlasque) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of U))
      (U.isOpenEmbedding.functor.op ⋙ sectionCohomologyPresheaf T K n) := by
  let L := ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).obj K
  have hL : ∀ j, (L.X j).IsFlasque := fun j => by
    let := hflasque j
    exact openSheafRestriction_isFlasque T U (K.X j)
  let P := ((TopCat.Sheaf.forget AddCommGrpCat T).mapHomologicalComplex ℤᵘᵖ).obj K
  let W := (Functor.whiskeringLeft (Opens (TopCat.of U))ᵒᵖ (Opens T)ᵒᵖ AddCommGrpCat).obj
    U.isOpenEmbedding.functor.op
  let : W.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let : PreservesFiniteLimits W := by dsimp [W]; infer_instance
  let : PreservesFiniteColimits W := by dsimp [W]; infer_instance
  let : W.PreservesHomology := inferInstance
  let e : U.isOpenEmbedding.functor.op ⋙ sectionCohomologyPresheaf T K n ≅
      sectionCohomologyPresheaf (TopCat.of U) L n :=
    ((P.sc n).mapHomologyIso W).symm
  exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff e).mpr
    (ccm5_sectionCohomology_isSheaf_lowest (TopCat.of U) L N n hK hL)

open CategoryTheory.Limits Opposite TopCat.Sheaf in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A presheaf already satisfying the sheaf condition on an open has an invertible unit there. -/
theorem ccm5_toSheafify_app_isIso_onOpen (T : TopCat.{0})
    (P : TopCat.Presheaf AddCommGrpCat T) (U : Opens T)
    (hP : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of U))
      (U.isOpenEmbedding.functor.op ⋙ P)) :
    IsIso ((toSheafify (Opens.grothendieckTopology T) P).app (op U)) := by
  let := isIso_toSheafify (Opens.grothendieckTopology (TopCat.of U)) hP
  have h := congr_app (toSheafify_openRestrictionSheafificationIso T U P) (op ⊤)
  have hi : IsIso ((toSheafify (Opens.grothendieckTopology T) P).app
      (op (U.isOpenEmbedding.functor.obj ⊤))) := by
    change IsIso ((Functor.whiskerLeft U.isOpenEmbedding.functor.op
      (toSheafify (Opens.grothendieckTopology T) P)).app (op ⊤))
    rw [← h]
    change IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of U))
      (U.isOpenEmbedding.functor.op ⋙ P)).app (op ⊤) ≫
      (openRestrictionSheafificationIso T U P).hom.hom.app (op ⊤))
    infer_instance
  rwa [Opens.isOpenEmbedding_obj_top] at hi

open CategoryTheory.Limits Opposite TopCat.Sheaf in
set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lower local supported cohomology vanishing makes the relative class map invertible on an open. -/
theorem ccm5_relativeToSheaf_isIso_of_lowerVanishing
    (T : TopCat.{0}) [T2Space T] [∀ V : Opens T, ParacompactSpace V]
    (S : Closeds T) (U : Opens T) (n : ℕ)
    (hH : ∀ j : ℕ, j < n → IsZero
      ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
        (supportRelativeCohomologySheaf T S j))) :
    IsIso (C := AddCommGrpCat) ((toSheafify (Opens.grothendieckTopology T)
      (supportRelativeCohomologyPresheaf T S n)).app (op U)) := by
  let K := supportedRationalSingularCochainComplex T S.compl
  let : K.IsStrictlyGE 0 := by
    dsimp only [K, supportedRationalSingularCochainComplex]
    infer_instance
  have hK : ∀ j : ℤ, j < (n : ℤ) → IsZero
      ((((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex
        ℤᵘᵖ).obj K).homology j) :=
    openRestrictedLowestSectionCohomologyIsoOfNat_isZero T U K
      (fun j => supportRelativeCohomologySheaf T S j)
      (fun j => supportedSingularCohomologySheafIsoRelative T S S.isClosed j) n hH
  have hflasque (j : ℤ) : (K.X j).IsFlasque :=
    sheafSectionsSupportedOutside_isFlasque T S.compl ((rationalSingularCochainComplex T).X j)
  have hP := ccm5_restrictedSectionCohomology_isSheaf_lowest T K U 0 n hK hflasque
  have hR : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of U))
      (U.isOpenEmbedding.functor.op ⋙ supportRelativeCohomologyPresheaf T S n) :=
    (CategoryTheory.Presheaf.isSheaf_of_iso_iff
      (Functor.isoWhiskerLeft U.isOpenEmbedding.functor.op
        (supportedSingularCohomologyPresheafIsoRelative T S S.isClosed n))).mp hP
  exact ccm5_toSheafify_app_isIso_onOpen T (supportRelativeCohomologyPresheaf T S n) U hR

open CategoryTheory.Limits Opposite in
/-- In the lowest local degree, relative singular classes on an open are determined by germs. -/
theorem ccm5_relativeGerms_injective_of_lowerVanishing
    (T : TopCat.{0}) [T2Space T] [∀ V : Opens T, ParacompactSpace V]
    (S : Closeds T) (U : Opens T) (n : ℕ)
    (hH : ∀ j : ℕ, j < n → IsZero
      ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
        (supportRelativeCohomologySheaf T S j))) :
    Function.Injective (fun z => fun a : U =>
      supportRelativeCohomologyGerm T S n U a.1 a.2 z) := by
  let := ccm5_relativeToSheaf_isIso_of_lowerVanishing T S U n hH
  intro z z' h
  apply (ConcreteCategory.bijective_of_isIso
    ((toSheafify (Opens.grothendieckTopology T)
      (supportRelativeCohomologyPresheaf T S n)).app (op U))).1
  apply TopCat.Presheaf.section_ext
  intro a ha
  exact congrFun h ⟨a, ha⟩

/-- Membership in a finite supremum of closed sets is membership in one of them. -/
theorem ccm5_mem_finiteClosedSup {T : Type} [TopologicalSpace T]
    {ι : Type} [Finite ι] (S : ι → Closeds T) (a : T) :
    a ∈ (⨆ i, S i) ↔ ∃ i, a ∈ S i := by
  have hclosed : IsClosed (⋃ i, (S i : Set T)) := isClosed_iUnion_of_finite fun i => (S i).isClosed
  constructor
  · intro ha
    have hle : (⨆ i, S i) ≤ (⟨⋃ i, (S i : Set T), hclosed⟩ : Closeds T) := by
      apply iSup_le
      intro i b hb
      exact Set.mem_iUnion.mpr ⟨i, hb⟩
    exact Set.mem_iUnion.mp (hle ha)
  · rintro ⟨i, hi⟩
    exact (le_iSup S i) hi

/-- Near a point lying on only one of finitely many closed supports, the union equals that support. -/
theorem ccm5_finiteSupport_local_eq {T : Type} [TopologicalSpace T]
    {ι : Type} [Finite ι] (S : ι → Closeds T) (i : ι) (a : T)
    (ha : ∀ j, j ≠ i → a ∉ S j) (V : Opens T) (haV : a ∈ V) :
    ∃ W : Opens T, W ≤ V ∧ a ∈ W ∧
      ∀ b ∈ W, (b ∈ (⨆ j, S j) ↔ b ∈ S i) := by
  let C : Closeds T := ⨆ j : {j : ι // j ≠ i}, S j.1
  refine ⟨V ⊓ C.compl, inf_le_left, ⟨haV, ?_⟩, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := (ccm5_mem_finiteClosedSup _ a).mp h
    exact ha j.1 j.2 hj
  · intro b hb
    constructor
    · intro h
      obtain ⟨j, hj⟩ := (ccm5_mem_finiteClosedSup S b).mp h
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact (hb.2 ((le_iSup (fun j : {j : ι // j ≠ i} => S j.1) ⟨j, hji⟩) hj)).elim
    · intro h
      exact (le_iSup S i) h

/-- Below degree `2q`, the separated component union has vanishing relative classes locally. -/
theorem ccm5_componentUnion_exists_relativeVanishing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r q : ℕ) (x : Fin r → X.left) (hc : ∀ i, Order.coheight (x i) = q)
    (n : ℕ) (hn : n < 2 * q)
    (a : ComplexPoint X) (ha : a ∈ (ccm5_componentBoundary X r x).compl)
    (V : Opens (ComplexPoint X)) (haV : a ∈ V) :
    ∃ W : Opens (ComplexPoint X), W ≤ V ∧ a ∈ W ∧
      Subsingleton (RelativeCohomology ℚ
        (neighborhoodSupportComplementPair (W : Set (ComplexPoint X))
          ((⨆ i, cycleComponentAnalyticClosedSupport X (x i) : Closeds (ComplexPoint X)) : Set (ComplexPoint X))) n) := by
  classical
  let S : Fin r → Closeds (ComplexPoint X) := fun i => cycleComponentAnalyticClosedSupport X (x i)
  by_cases haS : a ∈ (⨆ i, S i)
  · obtain ⟨i, hai⟩ := (ccm5_mem_finiteClosedSup S a).mp haS
    have hother : ∀ j, j ≠ i → a ∉ S j := by
      intro j hji haj
      apply ha
      have hle : S i ⊓ S j ≤ ccm5_componentBoundary X r x := by
        unfold ccm5_componentBoundary
        apply le_sup_of_le_right
        apply le_iSup_of_le i
        apply le_iSup_of_le j
        simp only [ite_eq_right (Ne.symm hji), S, le_refl]
      exact hle ⟨hai, haj⟩
    obtain ⟨W, hWV, haW, hW⟩ := ccm5_finiteSupport_local_eq S i a hother V haV
    have hasmooth : a ∈ cycleComponentSmoothSupportAmbientOpen X (x i) := by
      intro hs
      apply ha
      exact (le_sup_of_le_left (le_iSup
        (fun i => cycleComponentSingularAnalyticClosedFiltration X (x i) 0) i)) hs
    obtain ⟨W', hW'W, haW', hvan⟩ :=
      cycleComponentSmoothSupport_exists_relativeCohomology_vanishing X (x i) (hc i)
        a hai hasmooth W haW
    refine ⟨W', hW'W.trans hWV, haW', ?_⟩
    have hp : neighborhoodSupportComplementPair (W' : Set (ComplexPoint X))
        ((⨆ i, S i : Closeds (ComplexPoint X)) : Set (ComplexPoint X)) =
      neighborhoodSupportComplementPair (W' : Set (ComplexPoint X))
        (S i : Set (ComplexPoint X)) := by
      apply congrArg (fun A : Set (W' : Set (ComplexPoint X)) =>
        TopPair.ofSubset (X := TopCat.of (W' : Set (ComplexPoint X))) A)
      ext b
      exact not_congr (hW b.1 (hW'W b.2))
    change Subsingleton (RelativeCohomology ℚ
      (neighborhoodSupportComplementPair (W' : Set (ComplexPoint X))
        ((⨆ i, S i : Closeds (ComplexPoint X)) : Set (ComplexPoint X))) n)
    rw [hp]
    exact ModuleCat.subsingleton_of_isZero (hvan n (ne_of_lt hn))
  · let W : Opens (ComplexPoint X) := V ⊓ (⨆ i, S i).compl
    refine ⟨W, inf_le_left, ⟨haV, haS⟩, ?_⟩
    exact neighborhoodSupportRelativeCohomology_subsingleton (TopCat.of (ComplexPoint X))
      ((⨆ i, S i : Closeds (ComplexPoint X)) : Set (ComplexPoint X)) n W (fun _ hb => hb.2)

open CategoryTheory.Limits in
/-- Local purity kills the lower supported cohomology sheaves of the union on the good open. -/
theorem ccm5_componentUnion_lowerSheaf_vanishing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r q : ℕ) (x : Fin r → X.left) (hc : ∀ i, Order.coheight (x i) = q)
    (n : ℕ) (hn : n < 2 * q) :
    IsZero ((((ccm5_componentBoundary X r x).compl).isOpenEmbedding.sheafPullback
      AddCommGrpCat).obj
      (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
        ((⨆ i, cycleComponentAnalyticClosedSupport X (x i) : Closeds (ComplexPoint X)) : Set (ComplexPoint X)) n)) := by
  let S : Closeds (ComplexPoint X) := ⨆ i, cycleComponentAnalyticClosedSupport X (x i)
  let U := (ccm5_componentBoundary X r x).compl
  have hI : IsZero ((((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex
      ℤᵘᵖ).obj (complexSupportInjectiveComplex X S)).homology (n : ℤ)) := by
    apply TopCat.Sheaf.openRestriction_homology_isZero_of_cofinal_sections
    intro a ha V haV
    obtain ⟨W, hWV, haW, hW⟩ :=
      ccm5_componentUnion_exists_relativeVanishing X r q x hc n hn a ha V haV
    refine ⟨W, hWV, haW, ?_⟩
    let := hW
    let e := complexSupportInjectiveSectionCohomologyEquiv X S W n
    let := e.injective.subsingleton
    exact AddCommGrpCat.isZero_of_subsingleton _
  exact IsZero.of_iso hI
    (complexSupportInjectiveCohomologySheafIsoRelative_restrict X S U n).symm

/-- Lowest-degree supported classes are detected off the component boundary.
Source: boundary localization, disjoint-support additivity and local purity. -/
theorem ccm5_primeGoodOpen_germs_injective_aux
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) :
    Function.Injective (fun u => fun a : ccm5_primeGoodOpen f x =>
      ccm5_supportGerm X
        (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
        (2 * q) a.1 u) := by
  classical
  let : ∀ V : Opens (ComplexPoint X), ParacompactSpace V := openParacompactSpace X
  let r := Fintype.card {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0}
  let y : Fin r → X.left := fun i => (ccm5_primeEnumeration f x i).1
  let S : Closeds (ComplexPoint X) := ⨆ i, cycleComponentAnalyticClosedSupport X (y i)
  let U := (ccm5_componentBoundary X r y).compl
  have hy : Function.Injective y := by
    intro i j h
    exact (ccm5_primeEnumeration f x).injective (Subtype.ext h)
  have hc : ∀ i, Order.coheight (y i) = q := fun i =>
    ccm3_flatPullbackPrime_codimension f q x hx (y i) (ccm5_primeEnumeration f x i).2
  have hS : ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x) = S := by
    apply SetLike.coe_injective
    rw [ccm5_inverseAnalyticSupport_eq_enumerated_union_aux]
    ext a
    exact (Set.mem_iUnion.trans (ccm5_mem_finiteClosedSup
      (fun i => cycleComponentAnalyticClosedSupport X (y i)) a).symm)
  change Function.Injective (fun u => fun a : U =>
    ccm5_supportGerm X
      (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
      (2 * q) a.1 u)
  rw [hS]
  intro z z' h
  apply (ccm5_componentRestriction_bijective_aux X r q y hy hc).1
  change ccm5_supportOpenRestriction (TopCat.of (ComplexPoint X))
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) S U (2 * q) z =
    ccm5_supportOpenRestriction (TopCat.of (ComplexPoint X))
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) S U (2 * q) z'
  apply (ccm5_supportedSingularClassOnOpen X S U (2 * q)).injective
  apply ccm5_relativeGerms_injective_of_lowerVanishing (TopCat.of (ComplexPoint X)) S U (2 * q)
    (fun j hj => ccm5_componentUnion_lowerSheaf_vanishing X r q y hc j hj)
  funext a
  exact (ccm5_supportGerm_via_openRestriction X S U (2 * q) a.1 a.2 z).trans
    ((congrFun h a).trans
      (ccm5_supportGerm_via_openRestriction X S U (2 * q) a.1 a.2 z').symm)

/-- Restriction preserves the germ at a point of the remaining open.
Source: `supportRelativeCohomologyGerm_restrict`. -/
theorem ccm5_supportGerm_restriction_aux
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (U : Opens (ComplexPoint X))
    (n : ℕ) (a : ComplexPoint X) (ha : a ∈ U)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (S : Set (ComplexPoint X)) n U a ha
      (relativeCohomologyMap ℚ n
        (neighborhoodSupportInclusionPairMap (show (U : Set (ComplexPoint X)) ⊆
          (⊤ : Opens (ComplexPoint X)) from le_top) (S : Set (ComplexPoint X)))
        (supportedSingularClass X S n u)) = ccm5_supportGerm X S n a u := by
  exact supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (S : Set (ComplexPoint X)) n (U := U) (V := ⊤) le_top a ha
    (supportedSingularClass X S n u)

/-- Support enlargement commutes with passage to the local relative class.
Source: `supportedSingularClass_restrict`. -/
theorem ccm5_supportGerm_enlarge_aux
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (h : S ≤ T) (n : ℕ) (a : ComplexPoint X)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    ccm5_supportGerm X T n a (supportEnlarge X h n u) =
      supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
        (T : Set (ComplexPoint X)) n ⊤ a (by trivial)
        (relativeCohomologyMap ℚ n
          (neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr h))
          (supportedSingularClass X S n u)) := by
  change supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) n ⊤ a (by trivial)
    (supportedSingularClass X T n (supportEnlarge X h n u)) = _
  rw [supportedSingularClass_restrict]

/-- The extended component class has its normalized smooth coclass germ.
Source: component normalization and naturality of the supported singular comparison. -/
theorem ccm5_componentClass_normalized_germ_aux
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (x : X.left) (hx : Order.coheight x = q)
    (a : ComplexPoint X) (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x) :
    ccm5_supportGerm X (cycleComponentAnalyticClosedSupport X x) (2 * q) a
      (cycleComponentSupportedInjectiveClass X x hx) =
      (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
        (cycleComponentSupport X x) (2 * q)).presheaf.germ
        (cycleComponentSmoothSupportAmbientOpen X x) a ha
        (cycleComponentSmoothSupportCoclassSection X x hx) := by
  change (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
      (cycleComponentSupport X x) (2 * q)).presheaf.germ ⊤ a (by trivial)
      ((supportRelativeCohomologyToSheaf (TopCat.of (ComplexPoint X))
        (cycleComponentSupport X x) (2 * q)).app (Opposite.op ⊤)
        (complexSupportInjectiveSectionCohomologyEquiv X
          (cycleComponentAnalyticClosedSupport X x) ⊤ (2 * q)
          (rationalSupportAddEquivSupportedInjectiveHomology X
            (cycleComponentAnalyticClosedSupport X x) (2 * q)
            (cycleComponentSupportedInjectiveClass X x hx)))) = _
  rw [← cycleComponentSupportedInjectiveClass_normalization]
  change _ = (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
    (cycleComponentSupport X x) (2 * q)).presheaf.germ
      (cycleComponentSmoothSupportAmbientOpen X x) a ha
      (cycleComponentSupportedClassNormalizationIso X x hx
        (cycleComponentSupportedInjectiveClass X x hx))
  rw [cycleComponentSupportedClassNormalizationIso_eq_restrict]
  have h := TopCat.Presheaf.germ_res
    (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
      (cycleComponentSupport X x) (2 * q)).presheaf
    (homOfLE (show cycleComponentSmoothSupportAmbientOpen X x ≤ ⊤ from le_top)) a ha
  exact ConcreteCategory.congr_hom h.symm _

open scoped TensorProduct in
private theorem ccm5_flat_unramified_reduced_domain
    (R A : Type*) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] [Module.Flat R A] [Algebra.FormallyUnramified R A] :
    _root_.IsReduced A := by
  let K := FractionRing R
  have : _root_.IsReduced (K ⊗[R] A) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

private theorem ccm5_smooth_reduced_domain
    (R A : Type*) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] : _root_.IsReduced A := by
  constructor
  intro u hu
  apply eq_zero_of_localization u
  intro p hp
  letI := hp
  obtain ⟨g, hg, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p)
  letI := hAlg
  letI := hTower
  letI := hEtale
  have : _root_.IsReduced (Localization.Away g) :=
    ccm5_flat_unramified_reduced_domain (MvPolynomial (Fin n) R) _
  have hz := (hu.map (algebraMap A (Localization.Away g))).eq_zero
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g)
    (Localization.Away g) u).mp hz
  obtain ⟨k, hk⟩ := m.property
  apply (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) u).mpr
  refine ⟨⟨m, ?_⟩, hm⟩
  change (m : A) ∉ p
  rw [← hk]
  exact p.primeCompl.pow_mem hg k

private theorem ccm5_smooth_reduced_integral {X Y : Scheme} (f : X ⟶ Y)
    [IsIntegral Y] [Smooth f] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U, hU, V, hV, hxV, e, _⟩ := Smooth.exists_isStandardSmooth f x
  have : Nonempty U := ⟨⟨f x, e hxV⟩⟩
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := by
    rw [← RingHom.smooth_algebraMap]
    exact f.smooth_appLE hU hV e
  have : _root_.IsReduced Γ(X, V) := ccm5_smooth_reduced_domain Γ(Y, U) Γ(X, V)
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) inferInstance

theorem CycleClassSmoothChartsProofsPart2.ccm5_inverseIdeal_isReduced {X Z : Scheme}
    (f : X ⟶ Z) [Smooth f] (x : Z) :
    IsReduced (ccm3_inverseIdeal f x).subscheme := by
  have : IsIntegral (ccm3_primeIdeal Z x).subscheme :=
    inferInstanceAs (IsIntegral (cycleComponent Z x))
  have : IsReduced (CategoryTheory.Limits.pullback f
      (ccm3_primeIdeal Z x).subschemeι) :=
    ccm5_smooth_reduced_integral (CategoryTheory.Limits.pullback.snd _ _)
  exact ObjectProperty.prop_of_iso (fun Y : Scheme => IsReduced Y)
    ((ccm3_primeIdeal Z x).comapIso f).symm inferInstance

private theorem ccm5_genericLength_eq_one_of_isReduced {X Z : Scheme}
    (f : X ⟶ Z) (x : Z) [IsReduced (ccm3_inverseIdeal f x).subscheme]
    (y : (ccm3_inverseIdeal f x).subscheme)
    (hy : closure ({y} : Set (ccm3_inverseIdeal f x).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f x).subscheme) :
    ccm3_genericLength f x y = 1 := by
  have hfield := isField_stalk_of_closure_mem_irreducibleComponents
    (ccm3_inverseIdeal f x).subscheme y hy
  letI := hfield.toField
  exact Module.length_eq_one _ _

private theorem ccm5_flatPullbackPrime_coeff_eq_one_of_isReduced
    {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Z) (x : Z.left) [IsReduced (ccm3_inverseIdeal f.left x).subscheme]
    (z : X.left) (hz : ccm3_flatPullbackPrime f.left x z ≠ 0) :
    ccm3_flatPullbackPrime f.left x z = 1 := by
  obtain ⟨y, rfl, hy⟩ := (ccm3_flatPullbackPrime_support f x z).mp hz
  rw [ccm3_flatPullbackPrime_coeff f x y hy,
    ccm5_genericLength_eq_one_of_isReduced f.left x y hy]
  rfl

private theorem ccm5_flatPullbackPrime_coeff_eq_one_of_smooth
    {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left)
    (z : X.left) (hz : ccm3_flatPullbackPrime f.left x z ≠ 0) :
    ccm3_flatPullbackPrime f.left x z = 1 := by
  have := CycleClassSmoothChartsProofsPart2.ccm5_inverseIdeal_isReduced f.left x
  exact ccm5_flatPullbackPrime_coeff_eq_one_of_isReduced f x z hz

theorem CycleClassSmoothChartsProofsPart2.ccm5_chartNormalProjectionCoclass_pullback
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (d : OpenPartialHomeomorph N (F × (Fin c → ℂ)))
    (S : Set M) (T : Set N)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ d.source, y ∈ T ↔ (d y).2 = 0)
    (V : Set M) (W : Set N) (hV : V ⊆ e.source) (hW : W ⊆ d.source)
    (φ : neighborhoodSupportComplementPair V S ⟶ neighborhoodSupportComplementPair W T)
    (hφ : ∀ y : V, (d (TopPair.Hom.fst φ y).1).2 = (e y.1).2) :
    relativeCohomologyMap ℚ (2 * c) φ
      (chartNormalProjectionCoclass F c d T hT W hW) =
        chartNormalProjectionCoclass E c e S hS V hV := by
  have hcomp : φ ≫ chartNormalProjectionPair F c d T hT W hW =
      chartNormalProjectionPair E c e S hS V hV := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      change (d (TopPair.Hom.snd φ y).1.1).2 = (e y.1.1).2
      have hw : (TopPair.Hom.snd φ y).1 = TopPair.Hom.fst φ y.1 :=
        TopPair.Hom.w_apply φ y
      rw [hw]
      exact hφ y.1
    · ext y
      exact hφ y
  unfold chartNormalProjectionCoclass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp]

private theorem ccm5_splitSubmersion_support_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {g : E → F} {A : E →L[ℂ] F} {a : E}
    (hg : HasStrictFDerivAt g A a) (B : F →L[ℂ] E)
    (hAB : A.comp B = ContinuousLinearMap.id ℂ F) :
    ∃ e : OpenPartialHomeomorph E (F × A.ker),
      a ∈ e.source ∧ (∀ y : E, (e y).1 = g y) ∧
      ∀ S : Set F, e '' (e.source ∩ g ⁻¹' S) =
        e.target ∩ S ×ˢ (Set.univ : Set A.ker) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let L := (B.splitKernelEquiv A hAB).symm
  let K : E →L[ℂ] A.ker :=
    (ContinuousLinearMap.snd ℂ F A.ker).comp L.toContinuousLinearMap
  have hd : HasStrictFDerivAt (fun y => (g y, K y)) L.toContinuousLinearMap a := by
    convert hg.prodMk K.hasStrictFDerivAt using 1
    ext y <;> rfl
  let e := hd.toOpenPartialHomeomorph _
  have ha : a ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have he : ∀ y : E, (e y).1 = g y := fun _ => rfl
  refine ⟨e, ha, he, fun S => ?_⟩
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hS⟩, rfl⟩
    exact ⟨e.map_source hy, (he y).symm ▸ hS, Set.mem_univ _⟩
  · rintro ⟨hw, hS, _⟩
    refine ⟨e.symm w, ⟨e.map_target hw, ?_⟩, e.right_inv hw⟩
    change g (e.symm w) ∈ S
    rw [← he, e.right_inv hw]
    exact hS

theorem CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_mem_smoothSupport
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (i : Fin (Fintype.card {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})) :
    a.1 ∈ cycleComponentSmoothSupportAmbientOpen X (ccm5_primeEnumeration f x i).1 := by
  intro ha
  apply a.2
  unfold ccm5_primeGoodOpen ccm5_componentBoundary
  exact (le_sup_of_le_left (le_iSup (fun i =>
    cycleComponentSingularAnalyticClosedFiltration X
      (ccm5_primeEnumeration f x i).1 0) i)) ha

theorem CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_component_disjoint
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (i j : Fin (Fintype.card {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0}))
    (hij : i ≠ j) :
    a.1 ∈ cycleComponentAnalyticClosedSupport X (ccm5_primeEnumeration f x i).1 →
      a.1 ∉ cycleComponentAnalyticClosedSupport X (ccm5_primeEnumeration f x j).1 := by
  intro hi hj
  apply a.2
  unfold ccm5_primeGoodOpen ccm5_componentBoundary
  have hle : cycleComponentAnalyticClosedSupport X (ccm5_primeEnumeration f x i).1 ⊓
      cycleComponentAnalyticClosedSupport X (ccm5_primeEnumeration f x j).1 ≤
      (⨆ i, ⨆ j, if i = j then ⊥ else
        cycleComponentAnalyticClosedSupport X (ccm5_primeEnumeration f x i).1 ⊓
          cycleComponentAnalyticClosedSupport X (ccm5_primeEnumeration f x j).1) := by
    apply le_iSup_of_le i
    apply le_iSup_of_le j
    rw [if_neg hij]
  exact (le_sup_of_le_right hle) ⟨hi, hj⟩

theorem CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_unique_component
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (ha : a.1 ∈ ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x)) :
    ∃! z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
      a.1 ∈ cycleComponentAnalyticClosedSupport X z.1 := by
  change a.1 ∈ (ccm4_inverseAnalyticSupport f
    (cycleComponentAnalyticClosedSupport Z x) : Set (ComplexPoint X)) at ha
  rw [ccm5_inverseAnalyticSupport_eq_component_union_aux] at ha
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp ha
  refine ⟨z, hz, fun w hw => ?_⟩
  by_contra hne
  have hij : (ccm5_primeEnumeration f x).symm z ≠
      (ccm5_primeEnumeration f x).symm w := by
    intro h
    exact hne ((ccm5_primeEnumeration f x).symm.injective h).symm
  have h := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_component_disjoint f x a _ _ hij
  simp only [Equiv.apply_symm_apply] at h
  exact h hz hw

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem ccm5_supportGerm_enlarge_eq_zero_of_not_mem
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (h : S ≤ T) (n : ℕ)
    (a : ComplexPoint X) (ha : a ∉ S)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    ccm5_supportGerm X T n a (supportEnlarge X h n u) = 0 := by
  rw [ccm5_supportGerm_enlarge_aux]
  let W : Opens (ComplexPoint X) := S.compl
  have haW : a ∈ W := ha
  have hW : W ≤ ⊤ := le_top
  rw [← supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) n hW a haW]
  have hcomp :
      neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from hW) (T : Set (ComplexPoint X)) ≫
        neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr h) =
      neighborhoodSupportEnlargePairMap (W : Set (ComplexPoint X))
        (SetLike.coe_subset_coe.mpr h) ≫
        neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
          (⊤ : Opens (ComplexPoint X)) from hW) (S : Set (ComplexPoint X)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp,
    relativeCohomologyMap_comp, LinearMap.comp_apply]
  let := neighborhoodSupportRelativeCohomology_subsingleton
    (TopCat.of (ComplexPoint X)) (S : Set (ComplexPoint X)) n W (fun _ hy => hy)
  have hz : relativeCohomologyMap ℚ n
      (neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from hW) (S : Set (ComplexPoint X)))
      (supportedSingularClass X S n u) = 0 := Subsingleton.elim _ _
  rw [hz, map_zero]
  simp only [supportRelativeCohomologyGerm, map_zero]

private theorem ccm5_analytic_splitSubmersion_support_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {g : E → F} {a : E} (hg : AnalyticAt ℂ g a)
    (B : F →L[ℂ] E)
    (hAB : (fderiv ℂ g a).comp B = ContinuousLinearMap.id ℂ F) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv ℂ g a).ker),
      a ∈ e.source ∧ (∀ y : E, (e y).1 = g y) ∧
      AnalyticAt ℂ e a ∧ AnalyticAt ℂ e.symm (e a) ∧
      ∀ S : Set F, e '' (e.source ∩ g ⁻¹' S) =
        e.target ∩ S ×ˢ (Set.univ : Set (fderiv ℂ g a).ker) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let A := fderiv ℂ g a
  let L := (B.splitKernelEquiv A hAB).symm
  let K : E →L[ℂ] A.ker :=
    (ContinuousLinearMap.snd ℂ F A.ker).comp L.toContinuousLinearMap
  have hd : HasStrictFDerivAt (fun y => (g y, K y)) L.toContinuousLinearMap a := by
    convert hg.hasStrictFDerivAt.prodMk K.hasStrictFDerivAt using 1
    ext y <;> rfl
  let e := hd.toOpenPartialHomeomorph _
  have ha : a ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have he : ∀ y : E, (e y).1 = g y := fun _ => rfl
  have heA : AnalyticAt ℂ e a := hg.prod (K.analyticAt a)
  have heI : AnalyticAt ℂ e.symm (e a) :=
    e.analyticAt_symm' ha heA hd.hasFDerivAt.fderiv
  refine ⟨e, ha, he, heA, heI, fun S => ?_⟩
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hS⟩, rfl⟩
    exact ⟨e.map_source hy, (he y).symm ▸ hS, Set.mem_univ _⟩
  · rintro ⟨hw, hS, _⟩
    refine ⟨e.symm w, ⟨e.map_target hw, ?_⟩, e.right_inv hw⟩
    change g (e.symm w) ∈ S
    rw [← he, e.right_inv hw]
    exact hS

theorem CycleClassSmoothChartsProofsPart2.ccm5_smooth_chart_local_product
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Z.hom]
    [Smooth f.left] (z : ComplexPoint X) :
    let g := inclusionInComplexCharts Z X f d e z
    let A := fderiv ℂ g (localChart X d z z)
    ∃ φ : OpenPartialHomeomorph (Fin d → ℂ) ((Fin e → ℂ) × A.ker),
      localChart X d z z ∈ φ.source ∧ (∀ y, (φ y).1 = g y) ∧
      AnalyticAt ℂ φ (localChart X d z z) ∧
      AnalyticAt ℂ φ.symm (φ (localChart X d z z)) ∧
      ∀ S : Set (Fin e → ℂ), φ '' (φ.source ∩ g ⁻¹' S) =
        φ.target ∩ S ×ˢ (Set.univ : Set A.ker) := by
  dsimp only
  let A := fderiv ℂ (inclusionInComplexCharts Z X f d e z) (localChart X d z z)
  have hsurj := ccm5_smooth_chart_derivative_surjective_aux X Z f d e z
  obtain ⟨B, hB⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  let B' : (Fin e → ℂ) →L[ℂ] (Fin d → ℂ) := B.toContinuousLinearMap
  have hAB : A.comp B' = ContinuousLinearMap.id ℂ (Fin e → ℂ) := by
    apply ContinuousLinearMap.ext
    intro y
    exact DFunLike.congr_fun hB y
  exact ccm5_analytic_splitSubmersion_support_chart
    (analyticAt_inclusionInComplexCharts Z X f d e z) B' hAB

theorem CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_sum_eq_component
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    (∑ᶠ w : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
      ccm5_supportGerm X
        (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
        (2 * q) a.1
        (ccm3_flatPullbackPrime f.left x w.1 •
          supportEnlarge X (ccm4_flatPullbackPrime_support_le_aux f x w.1 w.2) (2 * q)
            (cycleComponentSupportedInjectiveClass X w.1
              (ccm3_flatPullbackPrime_codimension f q x hx w.1 w.2)))) =
      ccm5_supportGerm X
        (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
        (2 * q) a.1
        (supportEnlarge X (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2) (2 * q)
          (cycleComponentSupportedInjectiveClass X z.1
            (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2))) := by
  classical
  rw [finsum_eq_single _ z]
  · rw [ccm5_flatPullbackPrime_coeff_eq_one_of_smooth f x z.1 z.2, one_smul]
  · intro w hw
    rw [ccm5_flatPullbackPrime_coeff_eq_one_of_smooth f x w.1 w.2, one_smul]
    apply ccm5_supportGerm_enlarge_eq_zero_of_not_mem
    have hij : (ccm5_primeEnumeration f x).symm z ≠
        (ccm5_primeEnumeration f x).symm w := by
      intro h
      exact hw ((ccm5_primeEnumeration f x).symm.injective h).symm
    have h := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_component_disjoint f x a _ _ hij
    simpa only [Equiv.apply_symm_apply] using h (by
      simpa only [Equiv.apply_symm_apply] using hz)

end HodgeLean.Adapters
