module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructureDefs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure

theorem birigidified_line_iso_of_smallLift_aux {B B₀ A A₀ : Scheme.{0}}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    (e : B ⟶ A) (he : e ≫ f = 𝟙 B) (he_one : e = (η[Over.mk f]).left)
    (f₀ : A₀ ⟶ B₀) (c : A₀ ⟶ A) (hc : IsPullback c f₀ f σ)
    (M N : (pullback f f).Modules) (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hleft : LineIsoLocally f ((Scheme.Modules.pullback (identityLeftAxis f e he)).obj M)
      ((Scheme.Modules.pullback (identityLeftAxis f e he)).obj N))
    (hright : LineIsoLocally f ((Scheme.Modules.pullback (identityRightAxis f e he)).obj M)
      ((Scheme.Modules.pullback (identityRightAxis f e he)).obj N))
    (hred : LineIsoLocally (pullback.fst f₀ f₀ ≫ f₀)
      ((Scheme.Modules.pullback (pullback.map f₀ f₀ f f c c σ hc.w.symm hc.w.symm)).obj M)
      ((Scheme.Modules.pullback (pullback.map f₀ f₀ f f c c σ hc.w.symm hc.w.symm)).obj N)) :
    LineIsoLocally (pullback.fst f f ≫ f) M N :=
  WeilModuliSmallLiftRosatiRigid.lineIsoLocally_of_axes_and_reduction
    σ hσ f e he he_one f₀ c hc M N hM hN hleft hright (hred := hred)

#print axioms birigidified_line_iso_of_smallLift_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure
