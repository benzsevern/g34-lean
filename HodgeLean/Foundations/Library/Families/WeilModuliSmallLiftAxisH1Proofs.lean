module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Defs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Cech
import HodgeLean.Foundations.Library.Families.StructureH1Kunneth
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1

theorem structureCechH1_comparison_aux : StructureCechH1Comparison.{u} := by
  exact WeilModuliSmallLiftAxisH1Cech.comparison

#print axioms structureCechH1_comparison_aux

theorem structureH1_identityAxes_jointlyInjective_aux {B A : Scheme.{0}}
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    (e : B ⟶ A) (he : e ≫ f = 𝟙 B) (W : B.Opens) (hW : IsAffineOpen W) :
    Function.Injective (structureH1AxisRestrictions f e he W) := by
  let k : pullback f f ⟶ B := pullback.fst f f ≫ f
  let g := f ∣_ W
  let p := WeilModuliSmallLiftRosatiRigid.restrictOver (pullback.fst f f)
    (rfl : pullback.fst f f ≫ f = k) W
  let q := WeilModuliSmallLiftRosatiRigid.restrictOver (pullback.snd f f) (pullback.condition.symm :
    pullback.snd f f ≫ f = k) W
  let a := WeilModuliSmallLiftRosatiRigid.restrictOver
    (WeilModuliSmallLiftStructure.identityLeftAxis f e he)
    (WeilModuliSmallLiftRosatiRigid.identityLeftAxis_over f e he) W
  let b := WeilModuliSmallLiftRosatiRigid.restrictOver
    (WeilModuliSmallLiftStructure.identityRightAxis f e he)
    (WeilModuliSmallLiftRosatiRigid.identityRightAxis_over f e he) W
  change Function.Injective ((structureH1Pullback a).prod (structureH1Pullback b))
  have hp : p ≫ (f ⁻¹ᵁ W).ι = (k ⁻¹ᵁ W).ι ≫ pullback.fst f f :=
    WeilModuliSmallLiftRosatiRigid.restrictOver_ι ..
  have hq : q ≫ (f ⁻¹ᵁ W).ι = (k ⁻¹ᵁ W).ι ≫ pullback.snd f f :=
    WeilModuliSmallLiftRosatiRigid.restrictOver_ι ..
  have ha : a ≫ (k ⁻¹ᵁ W).ι =
      (f ⁻¹ᵁ W).ι ≫ WeilModuliSmallLiftStructure.identityLeftAxis f e he :=
    WeilModuliSmallLiftRosatiRigid.restrictOver_ι ..
  have hb : b ≫ (k ⁻¹ᵁ W).ι =
      (f ⁻¹ᵁ W).ι ≫ WeilModuliSmallLiftStructure.identityRightAxis f e he :=
    WeilModuliSmallLiftRosatiRigid.restrictOver_ι ..
  have hpW : p ≫ g = k ∣_ W := by
    apply (cancel_mono W.ι).mp
    simp only [Category.assoc, g, morphismRestrict_ι, reassoc_of% hp, k]
  have hqW : q ≫ g = k ∣_ W := by
    apply (cancel_mono W.ι).mp
    simp only [Category.assoc, g, morphismRestrict_ι, reassoc_of% hq, k, pullback.condition]
  have hleft : IsPullback p (k ⁻¹ᵁ W).ι (f ⁻¹ᵁ W).ι (pullback.fst f f) := by
    refine .of_right ?_ hp (isPullback_morphismRestrict f W)
    rw [hpW]
    exact isPullback_morphismRestrict k W
  have hprod : IsPullback p q g g := by
    refine .of_bot ?_ (hpW.trans hqW.symm) (isPullback_morphismRestrict f W)
    rw [hq, morphismRestrict_ι]
    exact hleft.paste_vert (IsPullback.of_hasPullback f f)
  have hpa : a ≫ p = 𝟙 _ := by
    apply (cancel_mono (f ⁻¹ᵁ W).ι).mp
    simp only [Category.assoc, hp, reassoc_of% ha,
      WeilModuliSmallLiftStructure.identityLeftAxis, pullback.lift_fst, Category.comp_id,
      Category.id_comp]
  have hqb : b ≫ q = 𝟙 _ := by
    apply (cancel_mono (f ⁻¹ᵁ W).ι).mp
    simp only [Category.assoc, hq, reassoc_of% hb,
      WeilModuliSmallLiftStructure.identityRightAxis, pullback.lift_snd, Category.comp_id,
      Category.id_comp]
  have haq : a ≫ q ≫ (f ⁻¹ᵁ W).ι = (f ⁻¹ᵁ W).ι ≫ f ≫ e := by
    rw [hq, reassoc_of% ha, WeilModuliSmallLiftStructure.identityLeftAxis, pullback.lift_snd]
  have hbp : b ≫ p ≫ (f ⁻¹ᵁ W).ι = (f ⁻¹ᵁ W).ι ≫ f ≫ e := by
    rw [hp, reassoc_of% hb, WeilModuliSmallLiftStructure.identityRightAxis, pullback.lift_fst]
  have hcross : p ≫ a ≫ q = q ≫ (b ≫ p) ≫ a ≫ q := by
    apply (cancel_mono (f ⁻¹ᵁ W).ι).mp
    simp only [Category.assoc, haq]
    rw [reassoc_of% hbp, reassoc_of% he, reassoc_of% hp,
      reassoc_of% hq, pullback.condition_assoc]
  letI : IsAffine W.toScheme := hW
  letI : GeometricallyIntegral g := geometricallyIntegral_of_smooth_of_geometricallyConnected g
  have h₀ {T : Scheme.{0}} (t : T ⟶ W.toScheme) :
      Function.Bijective (pullback.snd g t).appTop :=
    bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected _ ⊤
  exact StructureH1Kunneth.axisRestrictions_injective_of_projection_sum p q a b
    hpa hqb hcross (StructureH1Kunneth.structureH1_projection_sum_surjective g g p q hprod h₀ h₀)

#print axioms structureH1_identityAxes_jointlyInjective_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1
