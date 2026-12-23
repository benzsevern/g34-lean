module

public import HodgeLean.Foundations.LefschetzOneOne.AnalytifyModulesIsoProofs

/-! # Analytified module sections along an isomorphism

Scope. One library step, (c1) of the L1.1(c) split of the G34 Q0 unit 8 input L1: for an
isomorphism `e : X ≅ Y` of smooth projective integral complex varieties and a module `L'` on `Y`
isomorphic to the pullback of `L` along `e.inv`, the analytified sections of `L'` on an open `U`
correspond additively to those of `L` on the preimage of `U`, compatibly with restriction and
with the action of holomorphic functions (a function `g` on `U` acts as `g ∘ Point.map e.hom`).
Only isomorphisms are covered; general morphisms (where the comparison is not an equivalence) are
not claimed.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.LefschetzOneOne

/-- (c1) of the L1.1(c) split. Along an isomorphism `e : X ≅ Y` and a module `L'` isomorphic to
the pullback of `L` along `e.inv`, the sections of the analytification of `L'` on `U` are those of
the analytification of `L` on the preimage of `U`, compatibly with restriction and with
multiplication by holomorphic functions.
Consumer: `hasCharacterFactorCoordinates_of_iso_aux`
(`HodgeLean/Foundations/Program/G34Native/Assembly/G34Q0CoverageInputStepsProofs.lean`, L1.1(c)).
Source: Serre, Géométrie algébrique et géométrie analytique, Ann. Inst. Fourier 6 (1956), §2,
functoriality of F ↦ Fʰ (citation not checked against the text). -/
theorem exists_analytifyModules_sectionsEquiv_of_iso {X Y : Over (Spec ↧ℂ)}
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
        ∀ s : ((analytifyModules Y).obj L').val.obj (op U), T U (g • s) = g' • T U s :=
  exists_analytifyModules_sectionsEquiv_of_iso_aux e hL

#print axioms exists_analytifyModules_sectionsEquiv_of_iso

end HodgeLean.Foundations.LefschetzOneOne
