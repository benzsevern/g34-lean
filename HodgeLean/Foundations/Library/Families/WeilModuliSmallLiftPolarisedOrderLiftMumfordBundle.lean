module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
import HodgeLean.Foundations.Library.Families.WeilModuliU2LRosatiSteps
import HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesRigidify
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback

/-! # Inversion and the Mumford bundle under group and line reduction

The two lifts are an implication from compatibility of multiplication and reduction of the line
on a pullback square.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLiftMumfordBundle

/-- Group and line reduction on one pullback square give compatible inversion and
an invertible Mumford bundle on the fibre square.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`Polarisation.nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback`,
and `WeilModuliU4Proofs.negMor_comp_of_isPullback`. -/
theorem exists_neg_and_mumfordBundle_of_group_line_reduction
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {A Y : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {fY : Y ⟶ Spec (CommRingCat.of R)}
    {c : A ⟶ Y} (hpb : IsPullback c f fY (Spec.map (CommRingCat.ofHom φ)))
    (G : RelativeGroupLaw S f) (GY : RelativeGroupLaw R fY)
    (hmul : ∀ {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f),
      (G.mul t P Q).1 ≫ c =
        (GY.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, Q.2]⟩).1)
    (L : A.Modules) (LY : Y.Modules) (hLY : Scheme.Modules.IsInvertible LY)
    (eL : Nonempty ((Scheme.Modules.pullback c).obj LY ≅ L)) :
    ∃ neg : Y ⟶ Y, neg ≫ fY = fY ∧ c ≫ neg = Polarisation.negMor f G ≫ c ∧
      ∃ B : (pullback fY fY).Modules, Scheme.Modules.IsInvertible B ∧
        Nonempty ((Scheme.Modules.pullback
          (pullback.map f f fY fY c c (Spec.map (CommRingCat.ofHom φ)) hpb.w.symm hpb.w.symm)).obj B ≅
          Polarisation.mumfordBundle f G L) := by
  refine ⟨Polarisation.negMor fY GY, Polarisation.negMor_over fY GY,
    (WeilModuliU4Proofs.negMor_comp_of_isPullback φ hpb GY G hmul).symm,
    Polarisation.mumfordBundle fY GY LY, WeilModuliU2LRosatiSteps.isInvertible_mumfordBundle fY GY LY hLY, ?_⟩
  obtain ⟨e⟩ := eL
  obtain ⟨eB⟩ := Polarisation.nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback
    R S φ fY GY f G c hpb hmul LY hLY
  have hmap : pullback.map f f fY fY c c (Spec.map (CommRingCat.ofHom φ)) hpb.w.symm hpb.w.symm =
      pullback.lift (pullback.fst f f ≫ c) (pullback.snd f f ≫ c)
        (by rw [Category.assoc, Category.assoc, hpb.w, ← Category.assoc, pullback.condition, Category.assoc]) := rfl
  have eM : Polarisation.mumfordBundle f G ((Scheme.Modules.pullback c).obj LY) ≅
      Polarisation.mumfordBundle f G L :=
    tensorIso ((Scheme.Modules.pullback (Polarisation.addMor f G)).mapIso e)
      (tensorIso ((Scheme.Modules.pullback (pullback.fst f f)).mapIso (Scheme.Modules.dualMapIso e))
        ((Scheme.Modules.pullback (pullback.snd f f)).mapIso (Scheme.Modules.dualMapIso e)))
  rw [hmap]
  exact ⟨eB.symm ≪≫ eM⟩

#print axioms exists_neg_and_mumfordBundle_of_group_line_reduction

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLiftMumfordBundle
