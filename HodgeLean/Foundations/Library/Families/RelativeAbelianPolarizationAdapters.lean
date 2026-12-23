module

public import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroGroupCut
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationAdaptersProofs

/-! # Adapters to the affine polarization consumers

Implications from the relative cube and square to their FLT formulations. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra AlgebraicGeometry.RelPicard
open HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)
open scoped CategoryTheory.MonObj

universe u
namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationAdapters

/-- The relative cube on affine-base FLT test points.
Source: Lan, *Arithmetic Compactifications* (2021 revision), Prop. 3.2.3.1 (checked against source). -/
public theorem affine_cube_of_relative_cube {B : Type u} [CommRing B] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of B)} (G : RelativeGroupLaw B f)
    (hc : G.IsCommutative) (hA : AbelianSchemePropertyBundle B f)
    (M : A.Modules) (hM : M.IsInvertible)
    {Y : Scheme.{u}} (s : Y ⟶ Spec (CommRingCat.of B)) (a b c : SchemeHomOver s f) :
    let P (z : SchemeHomOver s f) := (Scheme.Modules.pullback z.1).obj M
    Nonempty (((P (G.mul s (G.mul s a b) c) ⊗ P a) ⊗ (P b ⊗ P c)) ≅
      ((P (G.mul s a b) ⊗ P (G.mul s a c)) ⊗ (P (G.mul s b c) ⊗ P (G.one s)))) :=
  affine_cube_of_relative_cube_aux G hc hA M hM s a b c

/-- The relative square expressed using FLT's translations on a base change.
Source: Lan, *Arithmetic Compactifications* (2021 revision), Constr. 1.3.2.7 and Proposition 3.2.3.1 (checked against source). -/
public theorem affine_square_of_relative_square {B : Type u} [CommRing B] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of B)} (G : RelativeGroupLaw B f)
    (hc : G.IsCommutative) (hA : AbelianSchemePropertyBundle B f)
    (M : A.Modules) (hM : M.IsInvertible)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of B)) (x y : SchemeHomOver t f) :
    let P := (Scheme.Modules.pullback (pullback.fst f t)).obj M
    let E (z : SchemeHomOver t f) := (Scheme.Modules.pullback (G.mulRight t z)).obj M
    Scheme.Modules.LocallyIsoOver (pullback.snd f t) (E (G.mul t x y) ⊗ P) (E x ⊗ E y) :=
  affine_square_of_relative_square_aux G hc hA M hM t x y

#print axioms affine_cube_of_relative_cube
#print axioms affine_square_of_relative_square

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationAdapters
