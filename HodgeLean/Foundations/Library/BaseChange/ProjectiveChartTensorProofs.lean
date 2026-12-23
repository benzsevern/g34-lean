module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveClosedFibreBaseChange

import HodgeLean.Foundations.Library.BaseChange.SectionUnitSquare
import HodgeLean.Foundations.Library.BaseChange.OpenSectionUnit

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules hiding pullback
open AlgebraicGeometry.Scheme.Modules (pushforward)
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange

private theorem chartTopCoefficients {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have hid : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op =
      𝟙 (op (⊤ : (Spec Γ(X, U)).Opens)) := Subsingleton.elim _ _
  change (Scheme.ΓSpecIso Γ(X, U)).inv ≫
    (Spec Γ(X, U)).presheaf.map ((eqToHom hU.fromSpec_preimage_self).op ≫
      (homOfLE e).op) = _
  rw [hid, (Spec Γ(X, U)).presheaf.map_id, Category.comp_id]

private def chartSectionCoordinates {X Y Z : Scheme.{0}} (p : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U)
    (j : Z ⟶ X) [IsOpenImmersion j] (f : Z ⟶ Spec Γ(Y, U))
    (comm : j ≫ p = f ≫ hU.fromSpec) (range : j.opensRange = p ⁻¹ᵁ U)
    (M : X.Modules) (W : Z.Opens) (hW : W = ⊤) :
    Γ((pushforward p).obj M, U) ≃ₗ[Γ(Y, U)]
      sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W := by
  have pre : j ⁻¹ᵁ (p ⁻¹ᵁ U) = ⊤ := by
    rw [← range, Scheme.Hom.preimage_opensRange]
  let le : W ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U) := (hW.trans pre.symm).le
  let η := sectionUnitOn j M (p ⁻¹ᵁ U) W le
  have appCongr {i i' : Z ⟶ Y} (he : i = i')
      (hi : W ≤ i ⁻¹ᵁ U) (hi' : W ≤ i' ⁻¹ᵁ U) :
      i.appLE U W hi = i'.appLE U W hi' := by
    subst i'
    rfl
  have coeff : p.app U ≫ j.appLE (p ⁻¹ᵁ U) W le =
      f.constToPresheaf.app (op W) := by
    calc
      _ = (j ≫ p).appLE U W _ := by
        rw [p.app_eq_appLE]
        exact Scheme.Hom.appLE_comp_appLE j p U _ W le_rfl le
      _ = (f ≫ hU.fromSpec).appLE U W _ := appCongr comm _ _
      _ = hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge ≫ f.appLE ⊤ W le_top :=
        (Scheme.Hom.appLE_comp_appLE f hU.fromSpec U ⊤ W
          hU.fromSpec_preimage_self.ge (by simp)).symm
      _ = _ := by rw [chartTopCoefficients]; rfl
  let linear : Γ((pushforward p).obj M, U) →ₗ[Γ(Y, U)]
      sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W :=
    { toFun := fun s => (show sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W
          from η (show Γ(M, p ⁻¹ᵁ U) from s))
      map_add' := fun s t => η.map_add s t
      map_smul' := fun r s => by
        let x : Γ(M, p ⁻¹ᵁ U) := s
        let r₀ := p.app U r
        let r₁ := (f.constToPresheaf.app (op W)).hom r
        change η (r₀ • x) = r₁ • η x
        let unit := (pullbackPushforwardAdjunction j).unit.app M
        have hu := Scheme.Modules.Hom.app_smul unit r₀ x
        change unit.app (p ⁻¹ᵁ U) (r₀ • x) =
          j.app (p ⁻¹ᵁ U) r₀ • (show Γ((Scheme.Modules.pullback j).obj M,
            j ⁻¹ᵁ (p ⁻¹ᵁ U)) from unit.app (p ⁻¹ᵁ U) x) at hu
        change ((Scheme.Modules.pullback j).obj M).presheaf.map (homOfLE le).op
            (unit.app (p ⁻¹ᵁ U) (r₀ • x)) = _
        rw [hu, Scheme.Modules.map_smul]
        exact congrArg (fun k : Γ(Y, U) ⟶ Γ(Z, W) => k.hom r • η x) coeff }
  refine LinearEquiv.ofBijective linear ?_
  haveI : IsIso (homOfLE le) := by
    rw [show homOfLE le = eqToHom (hW.trans pre.symm) from Subsingleton.elim _ _]
    infer_instance
  change Function.Bijective η
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback j).obj M).presheaf.map (homOfLE le).op)).comp
    (openImmersion_sectionUnit_bijective j M (p ⁻¹ᵁ U) range.ge)

private theorem chartSectionCoordinates_apply {X Y Z : Scheme.{0}} (p : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U)
    (j : Z ⟶ X) [IsOpenImmersion j] (f : Z ⟶ Spec Γ(Y, U))
    (comm : j ≫ p = f ≫ hU.fromSpec) (range : j.opensRange = p ⁻¹ᵁ U)
    (M : X.Modules) (W : Z.Opens) (hW : W = ⊤)
    (le : W ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U)) (s : Γ((pushforward p).obj M, U)) :
    chartSectionCoordinates p hU j f comm range M W hW s =
      (show sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W from
        sectionUnitOn j M (p ⁻¹ᵁ U) W le s) := rfl

set_option maxHeartbeats 400000 in
theorem projectiveChartTensor_bijective_aux
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (cart : IsPullback p' a b p) (N : X.Modules)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1)
    [IsNoetherianRing Γ(Y, U.1)]
    [IsProjective (Limits.pullback.snd p U.2.fromSpec)]
    [((Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N).IsQuasicoherent]
    [((Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N).IsFiniteType]
    (hFlat :
      let f := Limits.pullback.snd p U.2.fromSpec
      let L := (Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N
      ∀ W : (Limits.pullback p U.2.fromSpec).Opens, IsAffineOpen W →
        Module.Flat Γ(Y, U.1) (Scheme.Modules.sectionModuleOverBase f L W))
    (hFibre :
      let f := Limits.pullback.snd p U.2.fromSpec
      let L := (Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N
      ∃ K : ∀ (m : Ideal Γ(Y, U.1)) [m.IsMaximal],
        (Limits.pullback f
          (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField)).OrderedAffineCover,
      ∀ (m : Ideal Γ(Y, U.1)) [m.IsMaximal],
        Subsingleton ((Scheme.Modules.toOModulePresheaf
          (Limits.pullback.snd f
            (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField))).obj L)).HSucc
          (K m) 0)) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t := by
  let R := Γ(Y, U.1)
  let A := Γ(Y', V.1)
  letI : Algebra R A := (b.appLE U.1 V.1 h).hom.toAlgebra
  let j := pullback.fst p U.2.fromSpec
  let f := pullback.snd p U.2.fromSpec
  let L := (Scheme.Modules.pullback j).obj N
  let d := Scheme.TwoAffineOpenCover.specMap R A
  let q := pullback.fst f d
  let g := pullback.snd f d
  have hj : j ≫ p = f ≫ U.2.fromSpec := pullback.condition
  have hd : d ≫ U.2.fromSpec = V.2.fromSpec ≫ b :=
    IsAffineOpen.SpecMap_appLE_fromSpec b U.2 V.2 h
  have outer : IsPullback g (q ≫ j) (V.2.fromSpec ≫ b) p := by
    rw [← hd]
    exact (IsPullback.of_hasPullback f d).flip.paste_vert
      (IsPullback.of_hasPullback p U.2.fromSpec).flip
  let k := cart.lift (g ≫ V.2.fromSpec) (q ≫ j)
    (by rw [Category.assoc, outer.w])
  have hk : k ≫ p' = g ≫ V.2.fromSpec := cart.lift_fst _ _ _
  have hka : k ≫ a = q ≫ j := cart.lift_snd _ _ _
  have targetSquare : IsPullback g k V.2.fromSpec p' := by
    apply IsPullback.of_bot _ hk.symm cart
    simpa only [hka] using outer
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (pullback.fst p U.2.fromSpec))
  letI : IsOpenImmersion k := MorphismProperty.of_isPullback targetSquare (show IsOpenImmersion V.2.fromSpec from inferInstance)
  have jr : Scheme.Hom.opensRange j = p ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.opensRange_pullbackFst, U.2.opensRange_fromSpec]
  have kr : Scheme.Hom.opensRange k = p' ⁻¹ᵁ V.1 := by
    let e := targetSquare.flip.isoPullback
    have he : e.hom ≫ pullback.fst p' V.2.fromSpec = k :=
      targetSquare.flip.isoPullback_hom_fst
    calc
      k.opensRange = (e.hom ≫ pullback.fst p' V.2.fromSpec).opensRange :=
        TopologicalSpace.Opens.ext
          (congrArg (fun m : Limits.pullback f d ⟶ X' => Set.range m) he.symm)
      _ = _ := by rw [Scheme.Hom.opensRange_comp_of_isIso,
        Scheme.Hom.opensRange_pullbackFst, V.2.opensRange_fromSpec]
  let W := q ⁻¹ᵁ (⊤ : (Limits.pullback p U.2.fromSpec).Opens)
  have wt : W = ⊤ := Scheme.Hom.preimage_top q
  let src := chartSectionCoordinates p U.2 j f hj jr N ⊤ rfl
  let dst := chartSectionCoordinates p' V.2 k g hk kr
    ((Scheme.Modules.pullback a).obj N) W wt
  let iso := (Scheme.Modules.pullbackComp k a).app N ≪≫
    (Scheme.Modules.pullbackCongr hka).app N ≪≫
    ((Scheme.Modules.pullbackComp q j).app N).symm
  let φ : sectionModuleOverBase g ((Scheme.Modules.pullback k).obj
        ((Scheme.Modules.pullback a).obj N)) W →ₗ[A]
      sectionModuleOverBase g ((Scheme.Modules.pullback q).obj L) W :=
    { toFun := iso.hom.app W
      map_add' := (iso.hom.app W).hom.map_add
      map_smul' := fun r s => Scheme.Modules.Hom.app_smul iso.hom
        ((g.constToPresheaf.app (op W)).hom r) s }
  let target := dst.trans (LinearEquiv.ofBijective φ
    (ConcreteCategory.bijective_of_isIso (iso.hom.app W)))
  obtain ⟨K, hK⟩ := hFibre
  have hb := (projective_flat_maximal_H1_baseChange f L hFlat K hK).2.2 A
  let t := target.symm.toLinearMap.comp
    ((geometricSectionComparison f g q pullback.condition L ⊤).comp
      (src.baseChange R A).toLinearMap)
  refine ⟨t, ?_, target.symm.bijective.comp (hb.comp (src.baseChange R A).bijective)⟩
  change IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t
  intro r s
  have hsrc : (⊤ : (Limits.pullback p U.2.fromSpec).Opens) ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U.1) :=
    (by rw [← jr, Scheme.Hom.preimage_opensRange])
  have hdst : W ≤ k ⁻¹ᵁ (p' ⁻¹ᵁ V.1) := by
    simpa only [← kr, Scheme.Hom.preimage_opensRange] using (le_top : W ≤ ⊤)
  apply target.injective
  let z : Γ((pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1) :=
    sectionUnitOn a N (p ⁻¹ᵁ U.1) (p' ⁻¹ᵁ V.1)
      (pushforwardBaseChange_preimage_le p p' a b w U.1 V.1 h) s
  let unit := (pullbackPushforwardAdjunction q).unit.app L
  have hu : (show sectionModuleOverBase g ((Scheme.Modules.pullback q).obj L) W from
      unit.app ⊤ (src s)) = target z := by
    change unit.app ⊤ (src s) = iso.hom.app W (dst z)
    show unit.app ⊤ (chartSectionCoordinates p U.2 j f hj jr N ⊤ rfl s) =
      iso.hom.app W (chartSectionCoordinates p' V.2 k g hk kr
        ((Scheme.Modules.pullback a).obj N) W wt z)
    rw [chartSectionCoordinates_apply p' V.2 k g hk kr _ W wt hdst,
      chartSectionCoordinates_apply p U.2 j f hj jr N ⊤ rfl hsrc]
    have hs := sectionUnitOn_square a k j q hka N (p ⁻¹ᵁ U.1) (p' ⁻¹ᵁ V.1)
      ⊤ W (pushforwardBaseChange_preimage_le p p' a b w U.1 V.1 h) hsrc hdst le_rfl s
    let τ := (Scheme.Modules.pullbackComp q j).app N
    have cancel (x : Γ((Scheme.Modules.pullback (q ≫ j)).obj N, W)) :
        τ.hom.app W (τ.inv.app W x) = x := by
      have he := congrArg (fun m : (Scheme.Modules.pullback (q ≫ j)).obj N ⟶
          (Scheme.Modules.pullback (q ≫ j)).obj N => m.app W x) τ.inv_hom_id
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using he
    apply (ConcreteCategory.bijective_of_isIso (τ.hom.app W)).injective
    have hunit (x : Γ(L, ⊤)) :
        sectionUnitOn q L ⊤ W le_rfl x = unit.app ⊤ x := by
      change ((Scheme.Modules.pullback q).obj L).presheaf.map
        (homOfLE (le_rfl : W ≤ W)).op (unit.app ⊤ x) = _
      let F := ((Scheme.Modules.pullback q).obj L).presheaf
      have hi : (homOfLE (le_rfl : W ≤ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
      exact (congrArg (fun i : op W ⟶ op W => F.map i (unit.app ⊤ x)) hi).trans
        (congrArg (fun m => m (unit.app ⊤ x)) (F.map_id (op W)))
    exact ((congrArg (fun x => τ.hom.app W x) (hunit _).symm).trans hs.symm).trans
      (cancel _).symm
  change target (target.symm (geometricSectionComparison f g q pullback.condition L ⊤
    ((src.baseChange R A) (r ⊗ₜ[R] s)))) = target (r • z)
  rw [target.apply_symm_apply, LinearEquiv.baseChange_tmul, geometricSectionComparison_tmul]
  exact (congrArg (fun x : sectionModuleOverBase g ((Scheme.Modules.pullback q).obj L) W =>
    r • x) hu).trans (target.map_smul r z).symm

/--
info: 'HodgeLean.Foundations.Library.BaseChange.projectiveChartTensor_bijective_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projectiveChartTensor_bijective_aux

end HodgeLean.Foundations.Library.BaseChange
