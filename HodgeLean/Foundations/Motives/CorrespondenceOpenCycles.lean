module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteRank
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatNeighbourhood

@[expose] public section

/-! # Fundamental-cycle coefficients on open charts
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
universe u

set_option backward.isDefEq.respectTransparency false in
/-- An open immersion preserves intrinsic stalk length at every point.
Source: Mathlib, IsOpenImmersion.stalkMap_isIso; Module.length_eq_of_surjective. -/
theorem openImmersion_stalk_length {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (u : U) :
    Module.length (X.presheaf.stalk (j u)) (X.presheaf.stalk (j u)) =
      Module.length (U.presheaf.stalk u) (U.presheaf.stalk u) := by
  let A := X.presheaf.stalk (j u)
  let B := U.presheaf.stalk u
  letI : Algebra A B := (j.stalkMap u).hom.toAlgebra
  have hb : Function.Bijective (algebraMap A B) :=
    ConcreteCategory.bijective_of_isIso (j.stalkMap u)
  let e : A ≃ₗ[A] B := LinearEquiv.ofBijective (Algebra.linearMap A B) hb
  exact e.length_eq.trans (Module.length_eq_of_surjective (R := B) hb.2)

/-- Fundamental-cycle coefficients agree through an open immersion.
Source: Fulton, Intersection Theory, second edition, §1.5. -/
theorem fundCycle_open_apply {U X : Scheme.{u}}
    [NoetherianSpace U] [NoetherianSpace X] (j : U ⟶ X) [IsOpenImmersion j] (u : U) :
    a2g_fundCycle (𝟙 U) u = a2g_fundCycle (𝟙 X) (j u) := by
  classical
  have hu := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 U)
    Function.injective_id (a2g_finite_genericPoints U) u
  have hx := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 X)
    Function.injective_id (a2g_finite_genericPoints X) (j u)
  change a2g_fundCycle (𝟙 U) u = _ at hu
  change a2g_fundCycle (𝟙 X) (j u) = _ at hx
  rw [hu, hx]
  by_cases hg : u ∈ genericPoints U
  · rw [ite_eq_left hg, ite_eq_left (flat_image_mem_genericPoints j u hg),
      openImmersion_stalk_length j u]
  · have hng : j u ∉ genericPoints X := fun h => hg
      (IntersectionProductScaf_component_of_injective j j.isEmbedding.injective u h)
    rw [ite_eq_right hg, ite_eq_right hng]

/-- Restriction to an open target preserves every point's residue-field pushforward degree.
Source: Fulton, Intersection Theory, second edition, §1.4; multiplicativity in residue-field towers. -/
theorem degree_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (x : (f ⁻¹ᵁ U).toScheme) : a1p_degree (f ∣_ U) x = a1p_degree f x.val := by
  have hj : a1p_degree (f ⁻¹ᵁ U).ι x = 1 :=
    a1x_degree_eq_one_of_surjective _ _
      (ConcreteCategory.bijective_of_isIso ((f ⁻¹ᵁ U).ι.residueFieldMap x)).2
  have hk : a1p_degree U.ι ((f ∣_ U) x) = 1 :=
    a1x_degree_eq_one_of_surjective _ _
      (ConcreteCategory.bijective_of_isIso (U.ι.residueFieldMap ((f ∣_ U) x))).2
  have h := congrArg (fun q => a1p_degree q x) (morphismRestrict_ι f U)
  rw [a1p_degree_comp, a1p_degree_comp, hj, hk, one_mul, mul_one] at h
  exact h

/-- The fibre over a point agrees with the fibre in any open target neighbourhood.
Source: Mathlib, morphismRestrict_base_coe. -/
def fibre_morphismRestrict_equiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (y : Y) (hy : y ∈ U) :
    {x : (f ⁻¹ᵁ U).toScheme // (f ∣_ U) x = (⟨y, hy⟩ : U.toScheme)} ≃
      {x : X // f x = y} where
  toFun x := ⟨x.val.val,
    (morphismRestrict_base_coe f U x.val).symm.trans (congrArg Subtype.val x.property)⟩
  invFun x := ⟨⟨x.val, by change f x.val ∈ U; rw [x.property]; exact hy⟩, by
    apply Subtype.ext
    exact (morphismRestrict_base_coe f U _).trans x.property⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl

/-- Pushforward coefficients are sums over the point fibre subtype.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem pushforward_apply_fibre {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    {R : Type*} [Semiring R] (c : AlgebraicCycle X R) (y : Y) :
    a1p_pushforward f c y = ∑ᶠ t : {x : X // f x = y}, c t.val * (a1p_degree f t.val : R) := by
  change (∑ᶠ x ∈ f ⁻¹' {y}, c x * (a1p_degree f x : R)) = _
  exact (finsum_subtype_eq_finsum_cond (fun x => f x = y)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A fundamental-cycle pushforward coefficient can be computed in any open target neighbourhood.
Source: Fulton, Intersection Theory, second edition, §1.4 and §1.5. -/
theorem pushforward_fundCycle_morphismRestrict_apply {X Y : Scheme.{u}}
    [NoetherianSpace X] (f : X ⟶ Y) [QuasiCompact f]
    (U : Y.Opens) (y : Y) (hy : y ∈ U) :
    a1p_pushforward (f ∣_ U) (a2g_fundCycle (𝟙 (f ⁻¹ᵁ U).toScheme))
        (⟨y, hy⟩ : U.toScheme) = a1p_pushforward f (a2g_fundCycle (𝟙 X)) y := by
  haveI : NoetherianSpace (f ⁻¹ᵁ U).toScheme :=
    (f ⁻¹ᵁ U).ι.isEmbedding.isInducing.noetherianSpace
  rw [pushforward_apply_fibre (f ∣_ U) (a2g_fundCycle (𝟙 (f ⁻¹ᵁ U).toScheme))
      (⟨y, hy⟩ : U.toScheme), pushforward_apply_fibre f (a2g_fundCycle (𝟙 X)) y]
  let e := fibre_morphismRestrict_equiv f U y hy
  apply finsum_eq_of_bijective e e.bijective
  intro x
  have hc := fundCycle_open_apply (f ⁻¹ᵁ U).ι x.val
  have hd := degree_morphismRestrict f U x.val
  exact congrArg₂ (fun (a : ℚ) (n : ℕ) => a * (n : ℚ)) hc hd

/-- A nonempty open target restriction preserves the original integral source's generic degree.
Source: Fulton, Intersection Theory, second edition, §1.4; Mathlib, genericPoint_eq_of_isOpenImmersion. -/
theorem generic_degree_morphismRestrict {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (U : Y.Opens) [Nonempty (f ⁻¹ᵁ U)] :
    a1p_degree (f ∣_ U) (genericPoint (f ⁻¹ᵁ U).toScheme) =
      a1p_degree f (genericPoint X) := by
  rw [degree_morphismRestrict]
  change a1p_degree f ((f ⁻¹ᵁ U).ι (genericPoint (f ⁻¹ᵁ U).toScheme)) = _
  rw [genericPoint_eq_of_isOpenImmersion]

end HodgeLean.Foundations.Motives
