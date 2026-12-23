module

public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNResidueIntersection
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNObjects
public import HodgeLean.Foundations.Program.SchoenCycleS3ConormalIsoTransport

@[expose] public section

/-! # The untwisted structure module of the actual retained intersection -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Library.JointSelected
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.ResidueSelected
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24

/-- The original immersion of the actual residual intersection transports
its structure module to the specified untwisted hyperplane quotient.
The specified residue index and the unit structure module are retained.
Source: Hartshorne, Algebraic Geometry, II.5 and II.7.13. -/
theorem paired_c3_route_n_intersection_structure
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) :
    letI := P.C.sliceImmersion i.succ
    let E := (P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (P.T.b i).left
    let I := (P.C.slices i.castSucc).left.ker.comap (P.T.b i).left
    let Z := residualIntersection (P.C.slices i.succ) (E ⊔ I)
    Nonempty ((Scheme.Modules.pullback
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (R.P.k + 1))).hom).obj
      ((Scheme.Modules.pushforward (residualIntersectionFirst
        (P.C.slices i.succ) (E ⊔ I)).left).obj
          (SheafOfModules.unit Z.left.ringCatSheaf)) ≅
      pairedC3HyperplaneQuotient R.P.k (P.C.residue.indices i)) := by
  letI := P.C.sliceImmersion i.succ
  dsimp only
  obtain ⟨e, he⟩ := paired_c3_route_n_residue_intersection R P i
  let H := s2e_s2b_residueIdeal R.P.k (P.C.residue.indices i)
  let E := (P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (P.T.b i).left
  let I := (P.C.slices i.castSucc).left.ker.comap (P.T.b i).left
  let Z := residualIntersection (P.C.slices i.succ) (E ⊔ I)
  haveI : IsIso (SheafOfModules.unitToPushforwardObjUnit e.hom.toRingCatSheafHom) :=
    s2e_unitPushforward_isIso e.hom
  let ef := (Scheme.Modules.pushforwardCongr he.symm).app
      (SheafOfModules.unit Z.left.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforwardComp e.hom H.subschemeι).symm.app
      (SheafOfModules.unit Z.left.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforward H.subschemeι).mapIso
      (asIso (SheafOfModules.unitToPushforwardObjUnit e.hom.toRingCatSheafHom)).symm
  exact ⟨(Scheme.Modules.pullback
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (R.P.k + 1))).hom).mapIso ef⟩

#print axioms paired_c3_route_n_intersection_structure
end HodgeLean.Foundations.Program.G32Native
