module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicRelativeLawDefs
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange

/-! # The pulled-back sections with their original level indices -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsLevelBasis)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "spec(" α ")" => Spec.map (CommRingCat.ofHom α)

namespace G34RetainedCubicLevelDefs

/-- Pull back each section via the FLT point equivalence over the new base.
Source: FLT at 6e837e75 (2026), Definition `RelativeGroupLaw.baseChangePointOfBase`
and the level sections of `PolarisedAbelianScheme` (checked against source). -/
def baseChangedSections {d n : ℕ} (X : PolarisedAbelianScheme 8 d n ℂ)
    {k : Type} [CommRing k] (α : ℂ →+* k) (l : Fin 16) :
    SchemeHomOver (𝟙 (Spec ↧k)) (pullback.snd X.f (spec(α))) :=
  RelativeGroupLaw.baseChangePointOfBase (spec(α))
    (schemeHomOverComp (spec(α)) (by rw [Category.id_comp, Category.comp_id]) (X.P l))

example {d n : ℕ} (X : PolarisedAbelianScheme 8 d n ℂ) (l : Fin 16) :
    (baseChangedSections X (RingHom.id ℂ) l).1 ≫ pullback.fst X.f (spec(RingHom.id ℂ)) =
      spec(RingHom.id ℂ) ≫ (X.P l).1 := pullback.lift_fst _ _ _

#print axioms baseChangedSections

end G34RetainedCubicLevelDefs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
