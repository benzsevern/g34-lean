module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Defs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
import all HodgeLean.Foundations.Library.Families.StructureH1Kunneth
import HodgeLean.Foundations.Library.Families.StructureCechProduct
import all HodgeLean.Foundations.Library.Families.StructureCechProductStepsProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected

/-! # Proof target for inversion on degree-one structure sheaf cohomology -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open HodgeLean.Foundations.Program (RelativeAbelianScheme)

universe u

namespace HodgeLean.Foundations.Library.Families.StructureH1Kunneth

open WeilModuliSmallLiftAxisH1 (StructureH1 structureH1Pullback)

theorem structureH1_pullback_inv_eq_neg_aux {S : Scheme.{u}} [IsAffine S]
    (A : RelativeAbelianScheme S) (x : StructureH1 A.total.left) :
    structureH1Pullback ι[A.total].left x = -x := by
  have baseZero (y : StructureH1 S) : y = 0 := by
    let K : S.OrderedAffineCover :=
      { «ι» := PUnit
        U _ := ⊤
        isAffineOpen _ := isAffineOpen_top S
        iSup_eq_top := iSup_const }
    obtain ⟨compare, surjective, _, _⟩ := StructureCechProduct.structureCechH1_affineCover_surjective.{u}
    obtain ⟨z, hz⟩ := surjective S K y
    have hz₀ : z = 0 := by
      apply Subtype.ext
      funext a b
      obtain rfl : b = a := Subsingleton.elim _ _
      exact StructureCechProduct.cocycle_diagonal_zero z.2 _
    rw [← hz, hz₀, map_zero]
  let X := A.total
  letI : GrpObj X := A.group
  letI : Smooth X.hom := A.smooth
  letI : IsProper X.hom := A.proper
  letI : GeometricallyIntegral X.hom := A.geometricallyIntegral
  letI : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  let e : S ⟶ X.left := η[X].left
  let z : X ⟶ X := toUnit X ≫ η[X]
  let p := (fst X X).left
  let q := (snd X X).left
  let m := μ[X].left
  let a := lift (𝟙 X) z
  let b := lift z (𝟙 X)
  have he : e ≫ X.hom = 𝟙 S := Over.w η[X]
  have hz : z.left = X.hom ≫ e := rfl
  have hzero : structureH1Pullback z.left x = 0 := by
    rw [hz, pullback_comp, baseZero (structureH1Pullback e x), map_zero]
  have hap : a.left ≫ p = 𝟙 X.left :=
    congrArg (fun g : X ⟶ X => g.left) (lift_fst (𝟙 X) z)
  have haq : a.left ≫ q = z.left :=
    congrArg (fun g : X ⟶ X => g.left) (lift_snd (𝟙 X) z)
  have hbp : b.left ≫ p = z.left :=
    congrArg (fun g : X ⟶ X => g.left) (lift_fst z (𝟙 X))
  have hbq : b.left ≫ q = 𝟙 X.left :=
    congrArg (fun g : X ⟶ X => g.left) (lift_snd z (𝟙 X))
  have ham : a.left ≫ m = 𝟙 X.left :=
    congrArg (fun g : X ⟶ X => g.left) (MonObj.lift_comp_one_right (𝟙 X) (toUnit X))
  have hbm : b.left ≫ m = 𝟙 X.left :=
    congrArg (fun g : X ⟶ X => g.left) (MonObj.lift_comp_one_left (toUnit X) (𝟙 X))
  have hcross : p ≫ a.left ≫ q = q ≫ (b.left ≫ p) ≫ a.left ≫ q := by
    have hpq : p ≫ X.hom = q ≫ X.hom :=
      (Over.w (fst X X)).trans (Over.w (snd X X)).symm
    simpa only [haq, hbp, hz, Category.assoc, reassoc_of% he, Category.id_comp] using
      (congrArg (fun g => g ≫ e) hpq)
  have hsquare : IsPullback p q X.hom X.hom := IsPullback.of_hasPullback _ _
  have degreeZero {T : Scheme.{u}} (t : T ⟶ S) :
      Function.Bijective (pullback.snd X.hom t).appTop :=
    bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected _ ⊤
  have haxes := axisRestrictions_injective_of_projection_sum p q a.left b.left
    hap hbq hcross (structureH1_projection_sum_surjective X.hom X.hom p q hsquare degreeZero degreeZero)
  have hadd : structureH1Pullback m x = structureH1Pullback p x + structureH1Pullback q x := by
    apply haxes
    apply Prod.ext
    · change structureH1Pullback a.left (structureH1Pullback m x) =
        structureH1Pullback a.left (structureH1Pullback p x + structureH1Pullback q x)
      simp only [map_add, ← pullback_comp, ham, hap, haq, pullback_id, hzero, add_zero]
    · change structureH1Pullback b.left (structureH1Pullback m x) =
        structureH1Pullback b.left (structureH1Pullback p x + structureH1Pullback q x)
      simp only [map_add, ← pullback_comp, hbm, hbp, hbq, pullback_id, hzero, zero_add]
  let d := lift (𝟙 X) ι[X]
  have hdp : d.left ≫ p = 𝟙 X.left :=
    congrArg (fun g : X ⟶ X => g.left) (lift_fst (𝟙 X) ι[X])
  have hdq : d.left ≫ q = ι[X].left :=
    congrArg (fun g : X ⟶ X => g.left) (lift_snd (𝟙 X) ι[X])
  have hdm : d.left ≫ m = z.left :=
    congrArg (fun g : X ⟶ X => g.left) (GrpObj.right_inv X)
  have h := congrArg (structureH1Pullback d.left) hadd
  simp only [map_add, ← pullback_comp, hdp, hdq, hdm, pullback_id, hzero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

#print axioms structureH1_pullback_inv_eq_neg_aux

end HodgeLean.Foundations.Library.Families.StructureH1Kunneth
