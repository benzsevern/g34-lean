module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RelativeGlobalFunctions
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CartierPullbackFrameCoefficients
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitHomTopExt

@[expose] public section

/-! # Detecting actual scalar maps through a scheme section

The structure pushforward comparison makes the section map injective on global functions.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- An actual structure-module pushforward isomorphism identifies global function coefficients. -/
theorem pushforwardUnit_appTop_bijective {X Y : Scheme} (p : Y ⟶ X)
    [IsIso (pushforwardUnit p)] : Function.Bijective p.appTop := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)
  have hi : IsIso (E.map (pushforwardUnit p)) := inferInstance
  have hb := (ConcreteCategory.isIso_iff_bijective (E.map (pushforwardUnit p))).mp hi
  exact hb

/-- The actual section map is injective on global functions when the structure pushforward is invertible. -/
theorem section_appTop_injective {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X)
    (hsp : s ≫ p = 𝟙 X) [IsIso (pushforwardUnit p)] : Function.Injective s.appTop := by
  have hp := pushforwardUnit_appTop_bijective p
  have hc : p.appTop ≫ s.appTop = 𝟙 Γ(X, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hsp, Scheme.Hom.id_appTop]
  intro a b hab
  obtain ⟨r, rfl⟩ := hp.surjective a
  obtain ⟨t, rfl⟩ := hp.surjective b
  have hrt : r = t := by
    simpa only [← CommRingCat.comp_apply, hc, CommRingCat.id_apply] using hab
  exact congrArg p.appTop hrt

/-- Actual pullback through the section detects endomorphisms of the structure module. -/
theorem section_unit_maps_injective {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X)
    (hsp : s ≫ p = 𝟙 X) [IsIso (pushforwardUnit p)]
    (a b : unit Y ⟶ unit Y)
    (h : (Scheme.Modules.pullback s).map a = (Scheme.Modules.pullback s).map b) : a = b := by
  apply unit_hom_ext_top
  apply section_appTop_injective s p hsp
  have he := congrArg (fun z => ((pullbackUnit s).inv ≫ z ≫ (pullbackUnit s).hom).app ⊤
    (1 : Γ(X, ⊤))) h
  exact (pullbackUnitEnd_top_coefficient s a).symm.trans
    (he.trans (pullbackUnitEnd_top_coefficient s b))

end HodgeLean.Foundations.Curves.Picard.LineBundles
