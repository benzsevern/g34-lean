module

public import HodgeLean.Foundations.LefschetzOneOne.ModuleDefs

/-! # Proofs for the transport of analytified module sections along an isomorphism

Route: (1) holomorphic functions pull back along the complex
points of a morphism (`analyticPullback`); (4) for the homeomorphism of complex points of `e`,
pushforward along `e.hom` is left adjoint to pushforward along `e.inv`
(`SheafOfModules.pushforwardPushforwardAdj`); (2)-(3) the square
`e.inv.left ∘ analyticToZariski Y = analyticToZariski X ∘ Point.map e.inv` identifies the two
composite right adjoints (`Point.evaluate_map`), so the left adjoints agree
(`Adjunction.leftAdjointUniq`), and the sections of a pushforward on `U` are those on the preimage.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.LefschetzOneOne

/-- Preimage of opens along a continuous map of complex points is a continuous functor of sites. -/
private instance isContinuous_pointMap {X Y : Over (Spec ↧ℂ)}
    {f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y)} :
    (TopologicalSpace.Opens.map f).IsContinuous
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map f)
    (coverPreserving_opens_map f)

/-- The map of complex points of `f`, as a morphism of topological spaces. -/
private noncomputable abbrev pointHom {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
  TopCat.ofHom (Point.continuousMap f)

/-- Sub-step (1): holomorphic functions pull back along the map of complex points of `f`. -/
private noncomputable def analyticPullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : X ⟶ Y) :
    analyticRing Y ⟶ ((TopologicalSpace.Opens.map (pointHom f)).sheafPushforwardContinuous
      RingCat (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).obj (analyticRing X) where
  hom :=
    { app := fun U ↦ RingCat.ofHom
        { toFun := fun g ↦ ⟨fun x ↦ g.1 ⟨Point.map f x.1, x.2⟩, (f4_map_isHom f).2 _ U.unop.isOpen _
            (show (f4_analytification Y).atlas.holSubring (U.unop : Set (ComplexPoint Y)) from g).2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }

/-- The complex points of `e` and of its inverse are inverse to each other. -/
private theorem point_map_inv_hom {X Y : Over (Spec ↧ℂ)} (e : X ≅ Y) (x : ComplexPoint X) :
    Point.map e.inv (Point.map e.hom x) = x := by
  change Point.map (e.hom ≫ e.inv) x = x
  rw [e.hom_inv_id]
  rfl

/-- The isomorphism of complex-point spaces induced by `e`. -/
private noncomputable def pointIso {X Y : Over (Spec ↧ℂ)} (e : X ≅ Y) :
    TopCat.of (ComplexPoint X) ≅ TopCat.of (ComplexPoint Y) where
  hom := pointHom e.hom
  inv := pointHom e.inv
  hom_inv_id := ConcreteCategory.hom_ext _ _ (point_map_inv_hom e)
  inv_hom_id := ConcreteCategory.hom_ext _ _ (point_map_inv_hom e.symm)

/-- Sub-step (4): pushforward along the complex points of `e` is left adjoint to pushforward
along those of `e.inv`. -/
private noncomputable def pushPushAdj {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (e : X ≅ Y) :
    SheafOfModules.pushforward.{0} (analyticPullback e.hom) ⊣
      SheafOfModules.pushforward.{0} (analyticPullback e.inv) :=
  SheafOfModules.pushforwardPushforwardAdj
    (show TopologicalSpace.Opens.map (pointHom e.hom) ⊣ TopologicalSpace.Opens.map (pointHom e.inv)
      from (TopologicalSpace.Opens.mapMapIso (pointIso e)).toAdjunction)
    (analyticPullback e.hom) (analyticPullback e.inv)
    (by
      ext U g
      refine Subtype.ext (funext fun x ↦ ?_)
      exact congrArg g.1 (Subtype.ext (point_map_inv_hom e x.1).symm))
    (by
      ext U g
      refine Subtype.ext (funext fun x ↦ ?_)
      exact congrArg g.1 (Subtype.ext (point_map_inv_hom e.symm x.1)))

/-- The analytification map is continuous on the open-set sites. -/
private instance isContinuous_analyticToZariski {X : Over (Spec ↧ℂ)} :
    (TopologicalSpace.Opens.map (analyticToZariski X)).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
    (coverPreserving_opens_map _)

/-- `analytificationRingMap`, typed as a morphism into the continuous pushforward. -/
private noncomputable abbrev zariskiRingMap (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    X.left.ringCatSheaf ⟶
      ((TopologicalSpace.Opens.map (analyticToZariski X)).sheafPushforwardContinuous
      RingCat (Opens.grothendieckTopology X.left)
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).obj (analyticRing X) :=
  analytificationRingMap X

/-- The presheaf pushforward along `zariskiRingMap` has a left adjoint (Mathlib's instance, at
the type it is stated for). -/
private instance isRightAdjoint_zariskiRingMap {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (PresheafOfModules.pushforward.{0} (zariskiRingMap X).hom).IsRightAdjoint :=
  inferInstanceAs (PresheafOfModules.pushforward.{0}
    (show X.left.ringCatSheaf.obj ⟶ (TopologicalSpace.Opens.map (analyticToZariski X)).op ⋙
      (analyticRing X).obj from (zariskiRingMap X).hom)).IsRightAdjoint

/-- Sub-steps (2) and (3): the square `e.inv.left ∘ analyticToZariski Y =
analyticToZariski X ∘ Point.map e.inv`, with its ring maps (`Point.evaluate_map`), identifies the
two composite pushforwards. -/
private noncomputable def pushforwardSquareIso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (e : X ≅ Y) :
    SheafOfModules.pushforward.{0} (zariskiRingMap Y) ⋙ Scheme.Modules.pushforward e.inv.left ≅
      SheafOfModules.pushforward.{0} (analyticPullback e.inv) ⋙
        SheafOfModules.pushforward.{0} (zariskiRingMap X) :=
  haveI := Functor.isContinuous_comp (TopologicalSpace.Opens.map e.inv.left.base)
    (TopologicalSpace.Opens.map (analyticToZariski Y)) (Opens.grothendieckTopology X.left)
    (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
  haveI := Functor.isContinuous_comp (TopologicalSpace.Opens.map (analyticToZariski X))
    (TopologicalSpace.Opens.map (pointHom e.inv)) (Opens.grothendieckTopology X.left)
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
  SheafOfModules.pushforwardComp.{0} e.inv.left.toRingCatSheafHom (zariskiRingMap Y) ≪≫
    SheafOfModules.pushforwardCongr₂ _ (NatIso.ofComponents (fun _ ↦ eqToIso rfl) (fun _ ↦ rfl))
      (by
        ext V f
        refine Subtype.ext (funext fun x ↦ ?_)
        exact (Point.evaluate_map e.inv V.unop f x.1).symm) ≪≫
    (SheafOfModules.pushforwardComp.{0} (zariskiRingMap X) (analyticPullback e.inv)).symm

/-- Proofs for (c1) of the L1.1(c) split: along an isomorphism `e : X ≅ Y` and a module
`L'` isomorphic to the pullback of `L` along `e.inv`, the sections of the analytification of `L'`
on `U` are those of the analytification of `L` on the preimage of `U`, compatibly with
restriction and with multiplication by holomorphic functions.
Source: Serre, Géométrie algébrique et géométrie analytique, Ann. Inst. Fourier 6 (1956), §2,
functoriality of F ↦ Fʰ (citation not checked against the text). -/
theorem exists_analytifyModules_sectionsEquiv_of_iso_aux {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) {L : X.left.Modules} {L' : Y.left.Modules}
    (hL : Nonempty ((Scheme.Modules.pullback e.inv.left).obj L ≅ L')) :
    ∃ T : ∀ U : Opens (ComplexPoint Y), ((analytifyModules Y).obj L').val.obj (op U) ≃+
        ((analytifyModules X).obj L).val.obj (op (Opens.comap (Point.continuousMap e.hom) U)),
      (∀ {U V : Opens (ComplexPoint Y)} (h : V ≤ U)
          (s : ((analytifyModules Y).obj L').val.obj (op U)),
        T V (((analytifyModules Y).obj L').val.map (homOfLE h).op s) =
          ((analytifyModules X).obj L).val.map (homOfLE (Opens.comap_mono _ h)).op (T U s)) ∧
      ∀ (U : Opens (ComplexPoint Y)) (g : (analyticRing Y).obj.obj (op U))
        (g' : (analyticRing X).obj.obj (op (Opens.comap (Point.continuousMap e.hom) U))),
        (∀ x : (Opens.comap (Point.continuousMap e.hom) U : Set (ComplexPoint X)),
          (show (f4_analytification X).atlas.holSubring
              (Opens.comap (Point.continuousMap e.hom) U : Set (ComplexPoint X)) from g').val x =
            (show (f4_analytification Y).atlas.holSubring (U : Set (ComplexPoint Y)) from g).val
              ⟨Point.map e.hom x, x.2⟩) →
        ∀ s : ((analytifyModules Y).obj L').val.obj (op U), T U (g • s) = g' • T U s := by
  let adjL := (Scheme.Modules.pullbackPushforwardAdjunction e.inv.left).comp
    (SheafOfModules.pullbackPushforwardAdjunction.{0} (zariskiRingMap Y))
  let adjR := (SheafOfModules.pullbackPushforwardAdjunction.{0} (zariskiRingMap X)).comp
    (pushPushAdj e)
  let Ψ : (analytifyModules Y).obj L' ≅
      (SheafOfModules.pushforward.{0} (analyticPullback e.hom)).obj ((analytifyModules X).obj L) :=
    (analytifyModules Y).mapIso hL.some.symm ≪≫
      (adjL.leftAdjointUniq (adjR.ofNatIsoRight (pushforwardSquareIso e).symm)).app L
  refine ⟨fun U ↦
      ((SheafOfModules.evaluation (analyticRing Y) (op U)).mapIso Ψ).toLinearEquiv.toAddEquiv,
    fun {U V} h s ↦ ?_, fun U g g' hg s ↦ ?_⟩
  · exact PresheafOfModules.naturality_apply Ψ.hom.val (homOfLE h).op s
  · let t : ((analytifyModules X).obj L).val.obj
        (op (Opens.comap (Point.continuousMap e.hom) U)) := Ψ.hom.val.app (op U) s
    have hρ : (show (analyticRing X).obj.obj (op (Opens.comap (Point.continuousMap e.hom) U)) from
        (analyticPullback e.hom).hom.app (op U) g) = g' :=
      Subtype.ext (funext fun x ↦ (hg x).symm)
    change Ψ.hom.val.app (op U) (g • s) = g' • t
    rw [map_smul]
    change (show (analyticRing X).obj.obj (op (Opens.comap (Point.continuousMap e.hom) U)) from
        (analyticPullback e.hom).hom.app (op U) g) • t = g' • t
    rw [hρ]

end HodgeLean.Foundations.LefschetzOneOne
