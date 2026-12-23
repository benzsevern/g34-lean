module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSheafifiedGlobalCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSectionNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosedSectionEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationComplexUnitNaturality

@[expose] public section

/-! # Naturality of the actual cocycle of a closed presheaf section
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Mapping a sheafified section cocycle agrees with sheafifying its image section. -/
theorem presheafSheafifiedGlobalCycle_naturality (Y : TopCat.{0})
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ} (f : K ⟶ L)
    (n : ℕ) (a : (K.X n).obj (op ⊤))
    (ha : (K.d n (n + 1)).app (op ⊤) a = 0)
    (hb : (L.d n (n + 1)).app (op ⊤) ((f.f n).app (op ⊤) a) = 0) :
    HomologicalComplex.cyclesMap
      (extendedGlobalSectionsMap Y ((additiveSheafificationComplexFunctor Y).map f)) (n : ℤ)
      (presheafSheafifiedGlobalCycle Y K n a ha) =
    presheafSheafifiedGlobalCycle Y L n ((f.f n).app (op ⊤) a) hb := by
  apply (extendedGlobalCycleSectionAddEquiv Y ((additiveSheafificationComplexFunctor Y).obj L) n).injective
  apply Subtype.ext
  change extendedGlobalCycleSection Y _ n _ = extendedGlobalCycleSection Y _ n _
  rw [extendedGlobalCycleSection_naturality]
  simp only [presheafSheafifiedGlobalCycle, extendedGlobalCycleOfSection_section]
  exact congrArg (fun u => (u.f n).app (op ⊤) a)
    (additivePresheafComplexSheafificationUnit_naturality Y f)

end HodgeLean.Foundations.Motives
