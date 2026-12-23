module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorRightBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleSection
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosedSectionEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceSheafDifferentialSectionClosed
public import Mathlib.Algebra.GroupWithZero.Action.Units

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- An actual global cocycle tensored with a right boundary has zero tensor cohomology class. -/
theorem additiveSheafTensorGlobalCycle_right_boundary_homology (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (b : (J.X q).obj.obj (op ⊤)) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).homologyπ
        ((p + (q + 1) : ℕ) : ℤ)
        (additiveSheafTensorGlobalCycle Y I J p (q + 1) z
          (extendedGlobalCycleOfSection Y J (q + 1) ((J.d q (q + 1)).hom.app (op ⊤) b)
            (additiveSheafComplex_differential_section_closed Y J q (q + 1) b))) = 0 := by
  let T := additiveSheafTensorComplex Y I J
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (T.extend ComplexShape.embeddingUpNat)
  let v := additiveSheafTensorGlobalSection Y I J p q (extendedGlobalCycleSection Y I p z) b
  let c := additiveSheafTensorGlobalCycle Y I J p (q + 1) z
    (extendedGlobalCycleOfSection Y J (q + 1) ((J.d q (q + 1)).hom.app (op ⊤) b)
      (additiveSheafComplex_differential_section_closed Y J q (q + 1) b))
  let d := extendedGlobalCycleOfSection Y T (p + (q + 1))
    ((T.d (p + q) (p + (q + 1))).hom.app (op ⊤) v)
    (additiveSheafComplex_differential_section_closed Y T (p + q) (p + (q + 1)) v)
  let r : ℤ := ((-1 : ℤˣ) ^ p : ℤˣ)
  have hc : d = r • c := by
    let e := extendedGlobalCycleSectionAddEquiv Y T (p + (q + 1))
    apply e.injective
    apply Subtype.ext
    change extendedGlobalCycleSection Y T (p + (q + 1)) d =
      extendedGlobalCycleSection Y T (p + (q + 1)) (r • c)
    have hs := congrArg Subtype.val (map_zsmul e.toAddMonoidHom r c)
    change extendedGlobalCycleSection Y T (p + (q + 1)) (r • c) =
      r • extendedGlobalCycleSection Y T (p + (q + 1)) c at hs
    rw [hs]
    dsimp only [d, c, T]
    simp only [additiveSheafTensorGlobalCycle_section, extendedGlobalCycleOfSection_section]
    simpa only [Units.smul_def] using
      (additiveSheafTensorGlobalSection_right_boundary Y I J p q
        (extendedGlobalCycleSection Y I p z) b (extendedGlobalCycleSection_closed Y I p z))
  have hd : G.homologyπ ((p + (q + 1) : ℕ) : ℤ) d = 0 :=
    extendedGlobalCycleOfSection_homologyπ_boundary Y T (p + q) (p + (q + 1)) v
      (additiveSheafComplex_differential_section_closed Y T (p + q) (p + (q + 1)) v)
  have hz : G.homologyπ ((p + (q + 1) : ℕ) : ℤ) (r • c) = 0 := by rw [← hc]; exact hd
  have hr : IsUnit r := Units.isUnit ((-1 : ℤˣ) ^ p)
  exact hr.smul_eq_zero.mp
    ((map_zsmul (G.homologyπ ((p + (q + 1) : ℕ) : ℤ)).hom r c).symm.trans hz)

end HodgeLean.Foundations.Motives
