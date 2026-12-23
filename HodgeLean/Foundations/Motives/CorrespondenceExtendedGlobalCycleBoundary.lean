module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleOfSectionEvaluation
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- An actual global cocycle constructed from a differential section has zero cohomology class. -/
theorem extendedGlobalCycleOfSection_homologyπ_boundary (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (i n : ℕ)
    (s : (I.X i).obj.obj (op ⊤))
    (hs : (I.d n (n + 1)).hom.app (op ⊤) ((I.d i n).hom.app (op ⊤) s) = 0) :
    (TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)).homologyπ (n : ℤ)
      (extendedGlobalCycleOfSection Y I n ((I.d i n).hom.app (op ⊤) s) hs) = 0 := by
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  let x := ((I.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).inv.hom.app (op ⊤)) s
  have hc : extendedGlobalCycleOfSection Y I n ((I.d i n).hom.app (op ⊤) s) hs =
      G.toCycles (i : ℤ) (n : ℤ) x := by
    apply (AddCommGrpCat.mono_iff_injective (G.iCycles (n : ℤ))).mp inferInstance
    rw [extendedGlobalCycleOfSection_iCycles]
    have hx := ConcreteCategory.congr_hom (G.toCycles_i (i : ℤ) (n : ℤ)) x
    change G.iCycles (n : ℤ) (G.toCycles (i : ℤ) (n : ℤ) x) = G.d (i : ℤ) (n : ℤ) x at hx
    rw [hx]
    change _ = ((I.extend ComplexShape.embeddingUpNat).d
      (ComplexShape.embeddingUpNat.f i) (ComplexShape.embeddingUpNat.f n)).hom.app (op ⊤) x
    rw [I.extend_d_eq ComplexShape.embeddingUpNat (i := i) (j := n) rfl rfl]
    have he := ConcreteCategory.congr_hom
      (congrArg (fun f : I.X i ⟶ I.X i => f.hom.app (op ⊤))
        (I.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).inv_hom_id) s
    change ((I.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).hom.hom.app (op ⊤)) x = s at he
    change _ = ((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤))
      ((I.d i n).hom.app (op ⊤)
        (((I.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).hom.hom.app (op ⊤)) x))
    rw [he]
  rw [hc]
  exact ConcreteCategory.congr_hom (G.toCycles_comp_homologyπ (i : ℤ) (n : ℤ)) x

end HodgeLean.Foundations.Motives
