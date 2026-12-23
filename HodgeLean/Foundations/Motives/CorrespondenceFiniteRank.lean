module

public import HodgeLean.Foundations.Motives.CorrespondenceFibreLengths
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

@[expose] public section

/-! # Finite flat ranks in affine stalk coordinates
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The rank in affine stalk coordinates equals the coordinate algebra's rank at the point prime.
Source: Mathlib, Module.rankAtStalk_baseChange. -/
theorem affineStalkAlgebra_finrank_eq_rankAtStalk
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) (hf : (f.app V).hom.Finite) :
    letI := (f.app V).hom.toAlgebra
    Module.finrank (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) =
      Module.rankAtStalk Γ(X, f ⁻¹ᵁ V) (hV.primeIdealOf ⟨y, hy⟩) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk y
  letI := (f.app V).hom.toAlgebra
  haveI : Module.Finite R S := RingHom.finite_algebraMap.mp (show (algebraMap R S).Finite from hf)
  haveI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (by
    change (f.app V).hom.Flat
    simpa only [Scheme.Hom.appLE_eq_app] using f.flat_appLE hV hW le_rfl)
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  let B := A ⊗[R] S
  let P := hV.primeIdealOf ⟨y, hy⟩
  haveI : IsLocalization.AtPrime A P.asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  haveI : Module.Free A B := flat_finite_affineStalkAlgebra_free f V hV hW y hy hf
  have hp : (IsLocalRing.closedPoint A).comap (algebraMap R A) = P :=
    PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal A P.asIdeal)
  have h := Module.rankAtStalk_baseChange (R := R) (M := S) (IsLocalRing.closedPoint A)
  rw [Module.rankAtStalk_eq_finrank_of_free, hp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- On affine schemes the intrinsic finite-flat rank is the rank of the affine stalk algebra.
Source: Mathlib, Scheme.Hom.finrank_SpecMap_eq_finrank. -/
theorem affine_finrank_eq_affineStalkAlgebra
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) [Flat f] [IsFinite f]
    (y : Y) :
    f.finrank y = Module.finrank (Y.presheaf.stalk y)
      (a3sv_affineStalkAlgebra f ⊤ y (by trivial)) := by
  haveI : Flat (Spec.map f.appTop) := Flat.SpecMap_iff.mpr f.flat_appTop
  haveI : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff f.appTop).mpr f.finite_appTop
  have hs : IsPullback X.isoSpec.hom f (Spec.map f.appTop) Y.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality f⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hs y,
    Scheme.Hom.finrank_SpecMap_eq_finrank f.finite_appTop f.flat_appTop]
  have hW : IsAffineOpen (f ⁻¹ᵁ (⊤ : Y.Opens)) := by
    simpa using isAffineOpen_top X
  have h := affineStalkAlgebra_finrank_eq_rankAtStalk f ⊤ (isAffineOpen_top Y) hW y
    (by trivial) f.finite_appTop
  rw [a3sv_affine_primeIdealOf] at h
  exact h.symm

/-- On an affine target, intrinsic finite-flat rank gives every generic pushed fundamental-cycle coefficient.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem finite_flat_fundCycle_coefficient_rank
    {X Y : Scheme.{u}} [IsAffine Y]
    [NoetherianSpace X] [NoetherianSpace Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] [IsFinite f] (y : Y) (hy : y ∈ genericPoints Y) :
    a1p_pushforward f (a2g_fundCycle (𝟙 X)) y =
      (f.finrank y : ℚ) * a2g_fundCycle (𝟙 Y) y := by
  haveI : IsAffine X := isAffine_of_isAffineHom f
  have hW : IsAffineOpen (f ⁻¹ᵁ (⊤ : Y.Opens)) := by simpa using isAffineOpen_top X
  rw [affine_finrank_eq_affineStalkAlgebra f y]
  exact pushforward_fundCycle_coefficient_at_generic f ⊤ (isAffineOpen_top Y) hW y
    (by trivial) hy f.finite_appTop

/-- A dominant integral finite flat map has generic rank equal to its cycle pushforward degree.
Source: Fulton, Intersection Theory, second edition, §1.4 and §1.7. -/
theorem affine_finrank_generic_degree
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsAffine Y]
    (f : X ⟶ Y) [Flat f] [IsFinite f]
    (hdom : f (genericPoint X) = genericPoint Y) :
    f.finrank (genericPoint Y) = a1p_degree f (genericPoint X) := by
  haveI : IsAffine X := isAffine_of_isAffineHom f
  have hW : IsAffineOpen (f ⁻¹ᵁ (⊤ : Y.Opens)) := by simpa using isAffineOpen_top X
  calc
    f.finrank (genericPoint Y) = f.finrank (f (genericPoint X)) := congrArg f.finrank hdom.symm
    _ = Module.finrank (Y.presheaf.stalk (f (genericPoint X)))
        (a3sv_affineStalkAlgebra f ⊤ (f (genericPoint X)) (by trivial)) :=
      affine_finrank_eq_affineStalkAlgebra f _
    _ = a1p_degree f (genericPoint X) :=
      affineStalkAlgebra_generic_rank_degree f hdom ⊤ (isAffineOpen_top Y) hW
        (by trivial) f.finite_appTop

/-- A finite flat affine base change retains the original integral generic degree in fundamental-cycle coefficients.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem finite_flat_base_change_generic_coefficient
    {X Y X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsAffine Y] [IsAffine Y']
    [NoetherianSpace X'] [NoetherianSpace Y'] [IsLocallyNoetherian Y']
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [Flat f] [IsFinite f] [QuasiCompact f']
    (hs : IsPullback g' f' f g) (hdom : f (genericPoint X) = genericPoint Y)
    (y' : Y') (hy' : y' ∈ genericPoints Y') (hgy : g y' = genericPoint Y) :
    a1p_pushforward f' (a2g_fundCycle (𝟙 X')) y' =
      (a1p_degree f (genericPoint X) : ℚ) * a2g_fundCycle (𝟙 Y') y' := by
  haveI : Flat f' := MorphismProperty.of_isPullback hs (inferInstance : Flat f)
  haveI : IsFinite f' := MorphismProperty.of_isPullback hs (inferInstance : IsFinite f)
  rw [finite_flat_fundCycle_coefficient_rank f' y' hy',
    Scheme.Hom.finrank_of_isPullback g' f' f g hs y', hgy, affine_finrank_generic_degree f hdom]

/-- The rank of an integral finite flat affine map is its generic cycle degree at every target point.
Source: Mathlib, Scheme.Hom.isLocallyConstant_finrank; Fulton, Intersection Theory, §1.4. -/
theorem affine_finrank_eq_degree
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsAffine Y]
    (f : X ⟶ Y) [Flat f] [IsFinite f] [LocallyOfFinitePresentation f]
    (hdom : f (genericPoint X) = genericPoint Y) (y : Y) :
    f.finrank y = a1p_degree f (genericPoint X) := by
  exact (f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (genericPoint Y)).trans
    (affine_finrank_generic_degree f hdom)

/-- A flat morphism maps component generic points to component generic points.
Source: Mathlib, Flat.generalizingMap; Fulton, Intersection Theory, §1.7. -/
theorem flat_image_mem_genericPoints {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (x : X) (hx : x ∈ genericPoints X) : f x ∈ genericPoints Y := by
  apply (IntersectionProductScaf_component_iff_generalizations Y (f x)).mpr
  intro z hz
  obtain ⟨w, hwx, hfw⟩ := (Flat.generalizingMap f) hz
  have hw : w = x := IntersectionProductScaf_component_generalization x hx w hwx
  simpa only [hw] using hfw.symm

/-- Flat pushforward of a fundamental cycle has zero coefficient outside target generic components.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flat_pushforward_fundCycle_zero_of_not_generic
    {X Y : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ Y) [QuasiCompact f] [Flat f]
    (y : Y) (hy : y ∉ genericPoints Y) :
    a1p_pushforward f (a2g_fundCycle (𝟙 X)) y = 0 := by
  classical
  by_contra hn
  obtain ⟨x, hfx, hcx⟩ := a2r_exists_of_pushforward_ne_zero f (a2g_fundCycle (𝟙 X)) y hn
  have hx : x ∈ genericPoints X := by
    by_contra hx
    have he := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 X)
      Function.injective_id (a2g_finite_genericPoints X) x
    change a2g_fundCycle (𝟙 X) x = _ at he
    rw [ite_eq_right hx] at he
    exact hcx he
  exact hy (hfx ▸ flat_image_mem_genericPoints f x hx)

/-- An affine base change of an integral finite flat map pushes its fundamental cycle to the original degree times the target fundamental cycle.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem finite_flat_base_change_fundCycle
    {X Y X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsAffine Y] [IsAffine Y']
    [NoetherianSpace X'] [NoetherianSpace Y'] [IsLocallyNoetherian Y']
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [Flat f] [IsFinite f] [LocallyOfFinitePresentation f] [QuasiCompact f']
    (hs : IsPullback g' f' f g) :
    a1p_pushforward f' (a2g_fundCycle (𝟙 X')) =
      a3m_smul (a1p_degree f (genericPoint X) : ℚ) (a2g_fundCycle (𝟙 Y')) := by
  classical
  haveI : Flat f' := MorphismProperty.of_isPullback hs (inferInstance : Flat f)
  haveI : IsFinite f' := MorphismProperty.of_isPullback hs (inferInstance : IsFinite f)
  have hxgen : genericPoint X ∈ genericPoints X := by
    rw [genericPoints_eq_singleton]
    exact Set.mem_singleton _
  have hdom := flat_image_mem_genericPoints f (genericPoint X) hxgen
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hdom
  ext y'
  rw [a3m_smul_apply]
  by_cases hy' : y' ∈ genericPoints Y'
  · rw [finite_flat_fundCycle_coefficient_rank f' y' hy',
      Scheme.Hom.finrank_of_isPullback g' f' f g hs y', affine_finrank_eq_degree f hdom]
  · have he := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 Y')
      Function.injective_id (a2g_finite_genericPoints Y') y'
    change a2g_fundCycle (𝟙 Y') y' = _ at he
    rw [ite_eq_right hy'] at he
    rw [flat_pushforward_fundCycle_zero_of_not_generic f' y' hy', he, mul_zero]

end HodgeLean.Foundations.Motives
