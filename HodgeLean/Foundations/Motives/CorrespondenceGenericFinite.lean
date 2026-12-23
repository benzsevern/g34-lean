module

public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Generic finite fibres of equal-dimensional proper maps
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A morphism of complex schemes locally of finite type cannot increase the dimension of a point closure.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20; transcendence-degree additivity. -/
theorem height_image_le {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) (x : X.left) :
    Order.height (f.left x) ≤ Order.height x := by
  letI : Algebra ℂ (X.left.residueField x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.Γevaluation x).hom.toAlgebra
  letI : Algebra ℂ (Y.left.residueField (f.left x)) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appTop ≫
      Y.left.Γevaluation (f.left x)).hom.toAlgebra
  letI : Algebra (Y.left.residueField (f.left x)) (X.left.residueField x) :=
    (f.left.residueFieldMap x).hom.toAlgebra
  haveI : IsScalarTower ℂ (Y.left.residueField (f.left x)) (X.left.residueField x) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change _ = f.left.residueFieldMap x (Y.left.Γevaluation (f.left x) (Y.hom.appTop _))
    rw [Scheme.Γevaluation_naturality_apply]
    change _ = X.left.Γevaluation x ((Y.hom.appTop ≫ f.left.appTop) _)
    rw [← Scheme.Hom.comp_appTop, Over.w f]
    rfl
  obtain ⟨_, n, hn, htr⟩ := a1d_height_eq_trdeg x
  obtain ⟨_, m, hm, htr'⟩ := a1d_height_eq_trdeg (f.left x)
  have hadd := trdeg_add_eq ℂ (Y.left.residueField (f.left x)) (A := X.left.residueField x)
  rw [htr, htr'] at hadd
  have hc : (m : Cardinal) ≤ n := by
    rw [← hadd]
    exact le_add_of_nonneg_right (zero_le : (0 : Cardinal) ≤ _)
  have hmn : m ≤ n := by exact_mod_cast hc
  rw [hm, hn]
  exact_mod_cast hmn

/-- With equal dimensions, the only point over the target generic point is the source generic point.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20. -/
theorem point_over_generic_of_equal_dimensions {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y)
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left))
    (x : X.left) (hx : f.left x = genericPoint Y.left) : x = genericPoint X.left := by
  have hle : Order.height (genericPoint X.left) ≤ Order.height x := by
    rw [← hdim, ← hx]
    exact height_image_le f x
  have hs := (genericPoint_spec X.left).specializes (Set.mem_univ x)
  have hord : x ≤ genericPoint X.left := Scheme.le_iff_specializes.mpr hs
  have he : Order.height x = Order.height (genericPoint X.left) :=
    le_antisymm (Order.height_mono hord) hle
  have ht : Order.height (genericPoint X.left) ≠ ⊤ := by
    obtain ⟨_, n, hn, _⟩ := a1d_height_eq_trdeg (genericPoint X.left)
    rw [hn]
    exact ENat.natCast_ne_top n
  have hsum := a2r_height_add_coheight X x
  rw [he] at hsum
  have hz : Order.coheight x = 0 :=
    WithTop.add_left_cancel ht (hsum.trans (add_zero _).symm)
  have hrev : genericPoint X.left ≤ x := (Order.coheight_eq_zero.mp hz) hord
  exact ((Scheme.le_iff_specializes.mp hrev).antisymm hs).eq

/-- Equal-dimensional integral schemes have finite fibres over the target generic point.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20. -/
theorem generic_fibre_finite {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y)
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left)) :
    (f.left ⁻¹' {genericPoint Y.left}).Finite := by
  apply (Set.finite_singleton (genericPoint X.left)).subset
  intro x hx
  exact Set.mem_singleton_iff.mpr
    (point_over_generic_of_equal_dimensions f hdim x (Set.mem_singleton_iff.mp hx))

/-- An equal-dimensional proper map of integral complex schemes has finite affine coordinates near the target generic point.
Source: EGA IV, 8.11.1; Fulton, Intersection Theory, second edition, §1.7. -/
theorem proper_generic_finite_affine_sections {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left)) :
    ∃ V : Y.left.Opens, genericPoint Y.left ∈ V ∧ IsAffineOpen V ∧
      IsAffineOpen (f.left ⁻¹ᵁ V) ∧ (f.left.app V).hom.Finite := by
  exact a3sv_exists_finite_affine_sections f.left (genericPoint Y.left)
    (generic_fibre_finite f hdim)

/-- A prime cycle with positive pushforward degree has finite affine coordinates on its image component.
Source: Fulton, Intersection Theory, second edition, §1.4 and §1.7. -/
theorem positive_degree_component_finite_affine {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left)
    (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ V : (a2r_component Y (f.left w)).left.Opens,
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧ IsAffineOpen V ∧
          IsAffineOpen (h.left ⁻¹ᵁ V) ∧ (h.left.app V).hom.Finite := by
  obtain ⟨h, hcomm⟩ := a2r_exists_restrict f w
  haveI : IsProper (cycleComponentι X.left w ≫ f.left) := inferInstance
  haveI : IsProper (h.left ≫ cycleComponentι Y.left (f.left w)) := hcomm ▸ inferInstance
  haveI : IsProper h.left := IsProper.of_comp h.left (cycleComponentι Y.left (f.left w))
  refine ⟨h, hcomm, proper_generic_finite_affine_sections h ?_⟩
  change Order.height (genericPoint (cycleComponent Y.left (f.left w))) =
    Order.height (genericPoint (cycleComponent X.left w))
  rw [a2r_height_cycleComponent_genericPoint, a2r_height_cycleComponent_genericPoint]
  exact (a1p_degree_pos_iff f w).mp hdeg

end HodgeLean.Foundations.Motives
