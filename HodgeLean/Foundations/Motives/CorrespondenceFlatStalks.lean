module

public import HodgeLean.Foundations.Motives.CorrespondenceDescent
public import HodgeLean.Adapters.IntersectionProductScaf
public import HodgeLean.Foundations.Motives.CorrespondenceFractionOrders

@[expose] public section

/-! # Local rings at generic inverse-image points
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- At an integral inverse image's generic point, the extended target maximal ideal
is the source maximal ideal.
Source: Fulton, Intersection Theory, second edition, §1.7; the stalk presentation of a scheme inverse image. -/
theorem generic_inverse_maximalIdeal_map {X Y : Scheme} [IsNoetherian Y]
    (p : X ⟶ Y) (hp : Function.Surjective p) (w : Y)
    [IsIntegral (ccm3_inverseIdeal p w).subscheme] :
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p (a2g_genPt p w)))).map
        (p.stalkMap (a2g_genPt p w)).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (a2g_genPt p w)) := by
  let I := ccm3_inverseIdeal p w
  let η := genericPoint I.subscheme
  have hη : closure ({η} : Set I.subscheme) ∈ irreducibleComponents I.subscheme := by
    rw [(genericPoint_spec I.subscheme).def, irreducibleComponents_eq_singleton]
    rfl
  letI : Field (I.subscheme.presheaf.stalk η) :=
    (isField_stalk_of_closure_mem_irreducibleComponents I.subscheme η hη).toField
  have hker := IsLocalRing.ker_eq_maximalIdeal (I.subschemeι.stalkMap η).hom
    (I.subschemeι.stalkMap_surjective η)
  have hk := a3sv_inverseStalk_kernel p w η
  have hself : a3i_stalkIdeal Y (p (a2g_genPt p w)) w =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (p (a2g_genPt p w))) := by
    rw [a2g_genPt_spec p hp w]
    exact a3c_stalkIdeal_self Y w
  change RingHom.ker (I.subschemeι.stalkMap η).hom =
    (a3i_stalkIdeal Y (p (a2g_genPt p w)) w).map (p.stalkMap (a2g_genPt p w)).hom at hk
  rw [hself] at hk
  exact hk.symm.trans hker

/-- Flat inverse image with integral prime inverse images preserves quotient lengths
at the generic inverse-image point.
Source: Fulton, Intersection Theory, second edition, §1.7; Mathlib, IsLocalRing.length_baseChange. -/
theorem generic_inverse_quotient_length {X Y : Scheme} [IsNoetherian Y]
    (p : X ⟶ Y) [Flat p] (hp : Function.Surjective p) (w : Y)
    [IsIntegral (ccm3_inverseIdeal p w).subscheme]
    (J : Ideal (Y.presheaf.stalk (p (a2g_genPt p w)))) :
    Module.length (X.presheaf.stalk (a2g_genPt p w))
        (X.presheaf.stalk (a2g_genPt p w) ⧸ J.map (p.stalkMap (a2g_genPt p w)).hom) =
      Module.length (Y.presheaf.stalk (p (a2g_genPt p w)))
        (Y.presheaf.stalk (p (a2g_genPt p w)) ⧸ J) := by
  let z := a2g_genPt p w
  letI := (p.stalkMap z).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (p z)) (X.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap z).hom)
  haveI : Module.Flat (Y.presheaf.stalk (p z)) (X.presheaf.stalk z) := Flat.stalkMap p z
  have h := IntersectionProductScaf_flat_local_quotient_length
    (A := Y.presheaf.stalk (p z)) (B := X.presheaf.stalk z) J
  have hm : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p z))).map
      (algebraMap (Y.presheaf.stalk (p z)) (X.presheaf.stalk z)) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk z) := generic_inverse_maximalIdeal_map p hp w
  rw [hm] at h
  have hlen : Module.length (X.presheaf.stalk z)
      (X.presheaf.stalk z ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk z)) = 1 := by
    apply Module.length_eq_one_iff.mpr
    apply isSimpleModule_iff_isCoatom.mpr
    exact Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _)
  rw [hlen, mul_one] at h
  exact h

/-- The local length order of an element is preserved at a generic integral flat inverse image. -/
theorem generic_inverse_ord {X Y : Scheme} [IsNoetherian Y]
    (p : X ⟶ Y) [Flat p] (hp : Function.Surjective p) (w : Y)
    [IsIntegral (ccm3_inverseIdeal p w).subscheme]
    (a : Y.presheaf.stalk (p (a2g_genPt p w))) :
    Ring.ord (X.presheaf.stalk (a2g_genPt p w)) ((p.stalkMap (a2g_genPt p w)).hom a) =
      Ring.ord (Y.presheaf.stalk (p (a2g_genPt p w))) a := by
  have h := generic_inverse_quotient_length p hp w (Ideal.span {a})
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

/-- Rational-function orders agree at codimension-one generic integral flat inverse images.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem generic_inverse_scheme_ord {X Y : Scheme}
    [IsNoetherian X] [IsNoetherian Y] [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Y) [Flat p] (hp : Function.Surjective p)
    (hdom : p (genericPoint X) = genericPoint Y) (w : Y)
    [IsIntegral (ccm3_inverseIdeal p w).subscheme]
    (hx : Order.coheight (a2g_genPt p w) = 1)
    (hy : Order.coheight (p (a2g_genPt p w)) = 1) (φ : Y.functionField) :
    X.ord (a2r_ffHom p hdom φ) (a2g_genPt p w) =
      Y.ord φ (p (a2g_genPt p w)) := by
  let z := a2g_genPt p w
  letI : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hx.le
  letI : Ring.KrullDimLE 1 (Y.presheaf.stalk (p z)) := krullDimLE_of_coheight_le hy.le
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx,
    Scheme.ord_eq_ordHom_of_coheight_eq_one hy]
  change a2r_ordZ (X.presheaf.stalk z) X.functionField (a2r_ffHom p hdom φ) =
    a2r_ordZ (Y.presheaf.stalk (p z)) Y.functionField φ
  apply ordZ_map_of_local_orders (p.stalkMap z).hom (a2r_ffHom p hdom)
  · intro a
    exact (congrArg (fun F : Y.presheaf.stalk (p z) →+* X.functionField => F a)
      (a2r_stalkHom_comp p hdom z)).symm
  · exact generic_inverse_ord p hp w

/-- Flat morphisms cannot raise codimension on the target.
Source: Stacks Project, Tag 00ON, the flat local dimension formula. -/
theorem flat_coheight_image_le {X Y : Scheme}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] (x : X) :
    Order.coheight (f x) ≤ Order.coheight x := by
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (f.stalkMap x).hom.toAlgebra
  let p : Ideal R := IsLocalRing.maximalIdeal R
  let P : Ideal S := IsLocalRing.maximalIdeal S
  haveI : Module.Flat R S := Flat.stalkMap f x
  haveI : P.LiesOver p := ⟨by
    change p = P.comap (f.stalkMap x).hom
    exact (congrArg PrimeSpectrum.asIdeal
      (IsLocalRing.comap_closedPoint (f.stalkMap x).hom)).symm⟩
  have he := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
  have hle : p.height ≤ P.height := by
    rw [he]
    exact le_add_of_nonneg_right (zero_le : (0 : ℕ∞) ≤ _)
  have hdim : (Order.coheight (f x) : WithBot ℕ∞) ≤ Order.coheight x := calc
    (Order.coheight (f x) : WithBot ℕ∞) = ringKrullDim R :=
      (ringKrullDim_stalk_eq_coheight (f x)).symm
    _ = p.height := IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
    _ ≤ P.height := WithBot.coe_le_coe.mpr hle
    _ = ringKrullDim S := IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    _ = Order.coheight x := ringKrullDim_stalk_eq_coheight x
  exact WithBot.coe_le_coe.mp hdim

/-- A point of the expected codimension in an integral flat inverse image is its generic point. -/
theorem generic_inverse_eq_of_coheight {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (f : X ⟶ Y) [Flat f.left] (x : X.left)
    [IsIntegral (ccm3_inverseIdeal f.left (f.left x)).subscheme]
    (p : ℕ) (hp : Order.coheight (f.left x) = p) (hx : Order.coheight x ≤ p) :
    a2g_genPt f.left (f.left x) = x := by
  classical
  let I := ccm3_inverseIdeal f.left (f.left x)
  have hnonzero : ccm3_flatPullbackPrime f.left (f.left x)
      (a2g_genPt f.left (f.left x)) ≠ 0 := by
    change a2g_fundCycle I.subschemeι (I.subschemeι (genericPoint I.subscheme)) ≠ 0
    rw [a2g_fundCycle_of_isIntegral]
    simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  have hg := ccm3_flatPullbackPrime_codimension f p (f.left x) hp _ hnonzero
  apply a3y_eq_of_specializes ?_ (hx.trans hg.ge)
  have hmem : x ∈ I.support := by
    change x ∈ ((ccm3_inverseIdeal f.left (f.left x)).support : Set X.left)
    rw [a2g_support_inverseIdeal]
    exact subset_closure (Set.mem_singleton (f.left x))
  let u : I.subscheme := ⟨x, hmem⟩
  exact ((genericPoint_spec I.subscheme).specializes (Set.mem_univ u)).map I.subschemeι.continuous

end HodgeLean.Foundations.Motives
