module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.OpenPullbackAdjunction

@[expose] public section

/-! # The original adjunction unit on an open contained in an immersion -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Curves.Picard.LineBundles

/-- On an open contained in the image of an open immersion, the original
pullback unit is bijective on sections. -/
theorem openImmersion_sectionUnit_bijective {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (U : X.Opens)
    (hU : U ≤ j.opensRange) :
    Function.Bijective (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).app U) := by
  have himage : j ''ᵁ (j ⁻¹ᵁ U) = U := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hU]
  haveI : IsIso (homOfLE (j.image_preimage_le U)) := by
    have he : homOfLE (j.image_preimage_le U) = eqToHom himage := Subsingleton.elim _ _
    rw [he]
    infer_instance
  have h := congrArg (fun f : M ⟶ (Scheme.Modules.pushforward j).obj (M.restrict j) =>
    f.app U) (restrictPullback_unit_inv j M)
  have hc : Function.Bijective
      (fun s : Γ(M, U) =>
        (((Scheme.Modules.restrictFunctorIsoPullback j).app M).inv.app (j ⁻¹ᵁ U))
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).app U s)) := by
    have hb := ConcreteCategory.bijective_of_isIso
      (M.presheaf.map (homOfLE (j.image_preimage_le U)).op)
    change Function.Bijective
      (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
        (Scheme.Modules.pushforward j).map
          ((Scheme.Modules.restrictFunctorIsoPullback j).app M).inv).app U)
    rw [h]
    exact hb
  have he := ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictFunctorIsoPullback j).app M).inv.app (j ⁻¹ᵁ U))
  exact (he.of_comp_iff' _).mp hc

/-- The affine spectrum chart retains all original module sections through
its original pullback unit. -/
theorem affineChart_sectionUnit_bijective {X : Scheme.{u}}
    (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective
      (((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U) :=
  openImmersion_sectionUnit_bijective hU.fromSpec M U (by rw [hU.opensRange_fromSpec])

#print axioms openImmersion_sectionUnit_bijective
#print axioms affineChart_sectionUnit_bijective
end HodgeLean.Foundations.Library.BaseChange
