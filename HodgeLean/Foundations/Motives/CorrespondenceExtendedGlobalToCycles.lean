module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleOfSectionEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSheafDifferentialSectionClosed
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual boundary-cycle map agrees with the global cocycle constructor on the transported differential section. -/
theorem extendedGlobal_toCycles_eq_cycleOfSection (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (i n : ℕ)
    (x : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).X (i : ℤ)) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).toCycles (i : ℤ) (n : ℤ) x =
    extendedGlobalCycleOfSection Y I n
      ((I.d i n).hom.app (op ⊤)
        (((I.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).hom.hom.app (op ⊤)) x))
      (additiveSheafComplex_differential_section_closed Y I i n
        (((I.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).hom.hom.app (op ⊤)) x)) := by
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  apply (AddCommGrpCat.mono_iff_injective (G.iCycles (n : ℤ))).mp inferInstance
  have hx := ConcreteCategory.congr_hom (G.toCycles_i (i : ℤ) (n : ℤ)) x
  change G.iCycles (n : ℤ) (G.toCycles (i : ℤ) (n : ℤ) x) = G.d (i : ℤ) (n : ℤ) x at hx
  rw [hx, extendedGlobalCycleOfSection_iCycles]
  change ((I.extend ComplexShape.embeddingUpNat).d
    (ComplexShape.embeddingUpNat.f i) (ComplexShape.embeddingUpNat.f n)).hom.app (op ⊤) x = _
  rw [I.extend_d_eq ComplexShape.embeddingUpNat (i := i) (j := n) rfl rfl]
  rfl

end HodgeLean.Foundations.Motives
