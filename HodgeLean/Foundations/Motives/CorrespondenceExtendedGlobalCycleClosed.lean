module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSection
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The section extracted from an actual global cocycle is killed by the original differential. -/
theorem extendedGlobalCycleSection_closed (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ)) :
    (I.d n (n + 1)).hom.app (op ⊤) (extendedGlobalCycleSection Y I n z) = 0 := by
  let E := I.extend ComplexShape.embeddingUpNat
  let G := TopCat.Sheaf.globalSectionsComplexInt Y E
  let a := G.iCycles (n : ℤ) z
  have h : (E.d (n : ℤ) ((n + 1 : ℕ) : ℤ)).hom.app (op ⊤) a = 0 :=
    ConcreteCategory.congr_hom (G.iCycles_d (n : ℤ) ((n + 1 : ℕ) : ℤ)) z
  change ((I.extend ComplexShape.embeddingUpNat).d
    (ComplexShape.embeddingUpNat.f n) (ComplexShape.embeddingUpNat.f (n + 1))).hom.app
      (op ⊤) a = 0 at h
  rw [I.extend_d_eq ComplexShape.embeddingUpNat (i := n) (j := n + 1) rfl rfl] at h
  let S := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y
  let e := S.mapIso (I.extendXIso ComplexShape.embeddingUpNat (i := n + 1) rfl)
  change e.inv ((I.d n (n + 1)).hom.app (op ⊤) (extendedGlobalCycleSection Y I n z)) = 0 at h
  apply (AddCommGrpCat.mono_iff_injective e.inv).mp inferInstance
  change e.inv ((I.d n (n + 1)).hom.app (op ⊤) (extendedGlobalCycleSection Y I n z)) = e.inv 0
  simpa only [map_zero] using h

end HodgeLean.Foundations.Motives
