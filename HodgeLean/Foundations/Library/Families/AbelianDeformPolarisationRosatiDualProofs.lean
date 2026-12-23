module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Foundations.Library.Families.RosatiDualSlice
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFrames

/-! Open forms of the Unit 8.6 statements: the Rosati identity on dual-number slices of the
Mumford bundle, and equality of logarithmic classes of isomorphic translation differences. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (CechPullback structureCech)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

theorem rosati_translate_difference_iso_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (v w : Lie X G) (hw : (tangentPoint X G w).val = (tangentPoint X G v).val ≫ ι (star a)) :
    let t := SquareZero.toBase k k
    let Δ := fun u : Lie X G =>
      (Scheme.Modules.pullback (G.mulRight t
          ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)).obj L ⊗
        (Scheme.Modules.pullback (pullback.fst X.hom t)).obj (Scheme.Modules.dual L)
    let φ : pullback X.hom t ⟶ pullback X.hom t :=
      pullback.map X.hom t X.hom t (ι a) (𝟙 _) (𝟙 _) (by simp [hι]) (by simp)
    Nonempty ((Scheme.Modules.pullback φ).obj (Δ v) ≅ Δ w) := by
  intro t Δ φ
  have hD : Scheme.Modules.IsInvertible (Scheme.Modules.dual L) :=
    (Scheme.Modules.IsInvertible.dual_monoidalV2 hInv).1
  -- The Mumford bundle on the slice through a dual-number point is its translation difference.
  have hslice : ∀ u : Lie X G, Nonempty ((Scheme.Modules.pullback (Polarisation.sliceAt X.hom
      (⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩ : NeronModelInfra.SchemeHomOver t X.hom))).obj
        (Polarisation.mumfordBundle X.hom G L) ≅ Δ u) := by
    intro u
    obtain ⟨S⟩ := RosatiDualSlice.nonempty_pullback_sliceAt_mumfordBundle_iso X.hom G t L
      (⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩ : NeronModelInfra.SchemeHomOver t X.hom)
    obtain ⟨E⟩ := RosatiDualSlice.nonempty_iso_unit_of_isLocalRing
      ((Scheme.Modules.pullback (tangentPoint X G u).val).obj (Scheme.Modules.dual L))
      (hD.pullback (tangentPoint X G u).val)
    exact ⟨S ≪≫ whiskerLeftIso _ ((Scheme.Modules.pullback (pullback.snd X.hom t)).mapIso E ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso _) ≪≫ ρ_ _⟩
  obtain ⟨Sv⟩ := hslice v
  obtain ⟨Sw⟩ := hslice w
  obtain ⟨Φ⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field _ (hRosati (star a))
  have hswap : pullback.lift (pullback.fst X.hom X.hom ≫ ι (star (star a)))
        (pullback.snd X.hom X.hom) (by rw [Category.assoc, hι]; exact pullback.condition) =
      pullback.lift (pullback.fst X.hom X.hom ≫ ι a) (pullback.snd X.hom X.hom)
        (by rw [Category.assoc, hι]; exact pullback.condition) := by
    rw [hstar a]
  have E1 := RosatiDualSlice.sliceAt_comp_lift_snd X.hom t
    (⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ : NeronModelInfra.SchemeHomOver t X.hom)
    (⟨(tangentPoint X G w).val, (tangentPoint X G w).property.1⟩ : NeronModelInfra.SchemeHomOver t X.hom)
    (ι (star a)) (hι (star a)) hw
  have E2 := RosatiDualSlice.sliceAt_comp_lift_fst X.hom t
    (⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ : NeronModelInfra.SchemeHomOver t X.hom)
    (ι a) (hι a)
  exact ⟨(Scheme.Modules.pullback φ).mapIso Sv.symm ≪≫
    (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr E2.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso
      ((Φ ≪≫ (Scheme.Modules.pullbackCongr hswap).app _).symm) ≪≫
    (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr E1).app _ ≪≫ Sw⟩

theorem translationClass_pullback_eq_of_iso_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (f : X ⟶ X) (F : CechPullback f K K') (R : CechPullback (𝟙 X) K K') (v w : Lie X G) :
    let t := SquareZero.toBase k k
    let Δ := fun u : Lie X G =>
      (Scheme.Modules.pullback (G.mulRight t
          ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)).obj L ⊗
        (Scheme.Modules.pullback (pullback.fst X.hom t)).obj (Scheme.Modules.dual L)
    let φ : pullback X.hom t ⟶ pullback X.hom t :=
      pullback.map X.hom t X.hom t f.left (𝟙 _) (𝟙 _) (by simp [Over.w f]) (by simp)
    Nonempty ((Scheme.Modules.pullback φ).obj (Δ v) ≅ Δ w) →
      F.onH 1 (C.onH v) = R.onH 1 (C.onH w) := by
  intro t Δ φ ⟨ψ⟩
  obtain ⟨mv, hmv⟩ := translationDifference_firstOrderFrames X G L g hL C v
  obtain ⟨mw, hmw⟩ := translationDifference_firstOrderFrames X G L g hL C w
  obtain ⟨mv', hmv'⟩ := firstOrderFrames_pullback f F (C.cycles v) hmv
  obtain ⟨mw', hmw'⟩ := firstOrderFrames_pullback (𝟙 X) R (C.cycles w) hmw
  have hφ1 : pullback.map X.hom t X.hom t (Over.Hom.left (𝟙 X)) (𝟙 _) (𝟙 _)
      (by simp) (by simp) = 𝟙 (pullback X.hom t) := by
    apply pullback.hom_ext <;> simp
  have h := homologyπ_eq_of_iso_firstOrderFrames X
    (ψ ≪≫ ((Scheme.Modules.pullbackId _).app (Δ w)).symm ≪≫
      (Scheme.Modules.pullbackCongr hφ1.symm).app (Δ w)) _ _ hmv' hmw'
  have hv : F.onH 1 (C.onH v) = ((structureCech X K').homologyπ 1).hom
      ((HomologicalComplex.cyclesMap F.cochain 1).hom (C.cycles v)) := by
    change (HomologicalComplex.homologyMap F.cochain 1).hom
      (((structureCech X K).homologyπ 1).hom (C.cycles v)) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.homologyπ_naturality F.cochain 1, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  have hw' : R.onH 1 (C.onH w) = ((structureCech X K').homologyπ 1).hom
      ((HomologicalComplex.cyclesMap R.cochain 1).hom (C.cycles w)) := by
    change (HomologicalComplex.homologyMap R.cochain 1).hom
      (((structureCech X K).homologyπ 1).hom (C.cycles w)) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.homologyπ_naturality R.cochain 1, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  rw [hv, hw']
  exact h

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
