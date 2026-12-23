module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismPullback
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameScalars
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace

/-! # Scalar automorphisms of invertible lines proofs -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeLean.Foundations.Curves.Picard.LineBundles.ScalarAutomorphismStepsProofs

private theorem scalarAction_section {X : Scheme} (M : X.Modules) (a : unit X ≅ unit X)
    (U : X.Opens) (s : Γ(M, U)) :
    (scalarActionIso M a).hom.app U s = (frameScalar a U : Γ(X, U)) • s := by
  change (tensorUnit M).hom.app U
      ((tensorMap a.hom (𝟙 M)).app U ((tensorUnit M).inv.app U s)) = _
  rw [tensorUnit_inv_section]
  have hmap := tensorMap_section a.hom (𝟙 M) U (show Γ(unit X, U) from (1 : Γ(X, U))) s
  exact (congrArg (fun z => (tensorUnit M).hom.app U z) hmap).trans
    (tensorUnit_section M U (frameScalar a U : Γ(X, U)) s)

private theorem tensor_left_cancel {X : Scheme} (P M : Line X) (h k : M.module ⟶ M.module)
    (he : tensorMap (𝟙 P.module) h = tensorMap (𝟙 P.module) k) : h = k := by
  have hlocal (x : X) : ∃ V : X.Opens, x ∈ V ∧
      (Scheme.Modules.restrictFunctor V.ι).map h =
        (Scheme.Modules.restrictFunctor V.ι).map k := by
    obtain ⟨V, hx, ⟨e⟩⟩ := P.trivial x
    let F := Scheme.Modules.pullback V.ι
    let E := Scheme.Modules.restrictFunctorIsoPullback V.ι
    let eP : F.obj P.module ≅ unit V.toScheme := (E.app P.module).symm ≪≫ e
    let d := tensorIso eP (Iso.refl (F.obj M.module)) ≪≫ tensorUnit (F.obj M.module)
    have ht : tensorMap (𝟙 (F.obj P.module)) (F.map h) =
        tensorMap (𝟙 (F.obj P.module)) (F.map k) := by
      let p := pullbackTensorIso V.ι P M
      have hp (g : M.module ⟶ M.module) : F.map (tensorMap (𝟙 P.module) g) ≫ p.hom =
          p.hom ≫ tensorMap (𝟙 (F.obj P.module)) (F.map g) :=
        (pullbackTensorHom_naturality V.ι (𝟙 P.module) g).trans
          (congrArg (fun m => p.hom ≫ tensorMap m (F.map g)) (F.map_id P.module))
      exact (cancel_epi p.hom).mp ((hp h).symm.trans
        ((congrArg (fun m => F.map m ≫ p.hom) he).trans (hp k)))
    have hd (g : F.obj M.module ⟶ F.obj M.module) :
        tensorMap (𝟙 (F.obj P.module)) g ≫ d.hom = d.hom ≫ g := by
      simp only [d, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Category.assoc]
      rw [← Category.assoc, tensorMap_comp, ← tensorUnit_naturality, ← Category.assoc,
        tensorMap_comp]
      simp only [Category.id_comp, Category.comp_id]
    have hf : F.map h = F.map k := by
      apply (cancel_epi d.hom).mp
      rw [← hd, ← hd, ht]
    exact ⟨V, hx, (cancel_epi (E.app M.module).inv).mp ((E.inv.naturality h).symm.trans
      ((congrArg (fun m => m ≫ E.inv.app M.module) hf).trans (E.inv.naturality k)))⟩
  ext U s
  apply TopCat.Presheaf.section_ext
    (⟨M.module.presheaf, M.module.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (TopCat.of X)) U
    (h.app U s) (k.app U s)
  intro x hx
  obtain ⟨V, hV, heV⟩ := hlocal x
  let q : V.toScheme := ⟨x, hV⟩
  let E := Scheme.Modules.restrictStalkNatIso V.ι q
  let S := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  have hr := (Scheme.Modules.toPresheaf V.toScheme ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat q).congr_map heV
  have hs : S.map h = S.map k :=
    (cancel_epi (E.hom.app M.module)).mp ((E.hom.naturality h).symm.trans
      ((congrArg (fun m => m ≫ E.hom.app M.module) hr).trans (E.hom.naturality k)))
  have hg := congrArg (fun m => m (M.module.presheaf.germ U x hx s)) hs
  have hh := TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := M.module.presheaf) (G := M.module.presheaf) U x hx ((Scheme.Modules.toPresheaf X).map h) s
  have hk := TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := M.module.presheaf) (G := M.module.presheaf) U x hx ((Scheme.Modules.toPresheaf X).map k) s
  exact hh.symm.trans (hg.trans hk)

private theorem unit_iso_eq_refl_iff_top {X : Scheme} (b : unit X ≅ unit X) :
    b = Iso.refl _ ↔ (frameScalar b ⊤ : Γ(X, ⊤)) = 1 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    have hU (U : X.Opens) : (frameScalar b U : Γ(X, U)) = 1 := by
      have hr := congrArg (fun u : Γ(X, U)ˣ => (u : Γ(X, U)))
        (frameScalar_restrict b (show U ≤ ⊤ from le_top))
      change X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
        (frameScalar b ⊤ : Γ(X, ⊤)) = (frameScalar b U : Γ(X, U)) at hr
      rw [h, map_one] at hr
      exact hr.symm
    apply Iso.ext
    ext U s
    let r : Γ(X, U) := s
    change unitEndLinear b.hom U r = r
    calc
      _ = r * (frameScalar b U : Γ(X, U)) := unitEnd_app b.hom U r
      _ = r := by rw [hU, mul_one]

private theorem pulled_unit_top {X Y : Scheme} (f : X ⟶ Y) (a : unit Y ≅ unit Y) :
    let b := (pullbackUnit f).symm ≪≫ (Scheme.Modules.pullback f).mapIso a ≪≫ pullbackUnit f
    (frameScalar b ⊤ : Γ(X, ⊤)) = f.appTop (frameScalar a ⊤ : Γ(Y, ⊤)) := by
  intro b
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  have hb : pushforwardUnit f ≫ (Scheme.Modules.pushforward f).map b.hom =
      a.hom ≫ pushforwardUnit f := calc
    _ = A.homEquiv _ _ ((pullbackUnit f).hom ≫ b.hom) := by
      rw [Adjunction.homEquiv_naturality_right, pullbackUnit_adjunct]
    _ = A.homEquiv _ _ ((Scheme.Modules.pullback f).map a.hom ≫ (pullbackUnit f).hom) := by
      simp only [b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc]
    _ = _ := by rw [Adjunction.homEquiv_naturality_left, pullbackUnit_adjunct]
  have he := congrArg (fun k => k.app ⊤ (1 : Γ(Y, ⊤))) hb
  change unitEndLinear b.hom ⊤ (f.appTop (1 : Γ(Y, ⊤))) =
    f.appTop (frameScalar a ⊤ : Γ(Y, ⊤)) at he
  change unitEndLinear b.hom ⊤ (1 : Γ(X, ⊤)) = _
  simpa only [map_one] using he

theorem existsUnique_scalarActionIso_aux {Y : Scheme} (L : Line Y)
    (e : L.module ≅ L.module) :
    ∃! a : unit Y ≅ unit Y, e = scalarActionIso L.module a := by
  let c : tensor L.dual.module L.module ≅ unit Y :=
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (BraidedCategory.braiding
        (show PresheafOfModulesOfCommRing Y.presheaf from L.dual.module.val)
        (show PresheafOfModulesOfCommRing Y.presheaf from L.module.val)) ≪≫ L.contraction
  let a := c.symm ≪≫ tensorIso (Iso.refl L.dual.module) e ≪≫ c
  have ha : tensorMap (𝟙 L.dual.module) e.hom ≫ c.hom = c.hom ≫ a.hom := by
    simp only [a, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, Iso.hom_inv_id_assoc]
  have hc (b : unit Y ≅ unit Y) :
      tensorMap (𝟙 L.dual.module) (scalarActionIso L.module b).hom ≫ c.hom =
        c.hom ≫ b.hom := by
    apply tensor_hom_ext
    intro U s t
    change c.hom.app U ((tensorMap (𝟙 L.dual.module) (scalarActionIso L.module b).hom).app U
        (tensorSection L.dual.module L.module U s t)) =
      unitEndLinear b.hom U (c.hom.app U (tensorSection L.dual.module L.module U s t))
    rw [tensorMap_section]
    change c.hom.app U (tensorSection L.dual.module L.module U s
        ((scalarActionIso L.module b).hom.app U t)) = _
    rw [scalarAction_section, tensorSection_smul_right, Scheme.Modules.Hom.app_smul]
    let r : Γ(Y, U) := c.hom.app U (tensorSection L.dual.module L.module U s t)
    change (frameScalar b U : Γ(Y, U)) * r = unitEndLinear b.hom U r
    exact (mul_comm _ _).trans (unitEnd_app b.hom U r).symm
  refine ⟨a, Iso.ext (tensor_left_cancel L.dual L _ _
    ((cancel_mono c.hom).mp (ha.trans (hc a).symm))), ?_⟩
  intro b hb
  apply Iso.ext
  apply (cancel_epi c.hom).mp
  rw [← hc b, ← ha, hb]

theorem pullback_scalarActionIso_eq_refl_iff_evaluate_aux
    {T : Over (Spec ↧ℂ)} (L : Line T.left) (a : unit T.left ≅ unit T.left)
    (x : ComplexPoint T) :
    (Scheme.Modules.pullback x.left).mapIso (scalarActionIso L.module a) =
      Iso.refl _ ↔
      Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x = 1 := by
  let b := (pullbackUnit x.left).symm ≪≫ (Scheme.Modules.pullback x.left).mapIso a ≪≫
    pullbackUnit x.left
  let M := L.pullback x.left
  have hmap : (Scheme.Modules.pullback x.left).mapIso (scalarActionIso L.module a) =
      scalarActionIso M.module b := Iso.ext (scalarActionIso_pullback x.left L a)
  have hrefl : scalarActionIso M.module (Iso.refl _) = Iso.refl M.module := by
    apply Iso.ext
    simp only [scalarActionIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorMap_id, Category.id_comp, Iso.inv_hom_id]
  have hact : scalarActionIso M.module b = Iso.refl _ ↔ b = Iso.refl _ := by
    constructor
    · intro h
      obtain ⟨_, _, huniq⟩ := existsUnique_scalarActionIso_aux M (scalarActionIso M.module b)
      exact (huniq b rfl).trans (huniq (Iso.refl _) (h.trans hrefl.symm)).symm
    · intro h
      rw [h, hrefl]
  have hmap_id := Iff.of_eq (congrArg (fun j : M.module ≅ M.module => j = Iso.refl M.module) hmap)
  refine hmap_id.trans (hact.trans ((unit_iso_eq_refl_iff_top b).trans ?_))
  let r : Γ(Spec ↧ℂ, ⊤) := (frameScalar b ⊤).val
  have hcoef : r = x.left.appTop (frameScalar a ⊤ : Γ(T.left, ⊤)) :=
    pulled_unit_top x.left a
  have hev : Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x =
      (Scheme.ΓSpecIso ↧ℂ).hom r :=
    (ComplexPoint.evaluate_top_eq_appTop _ x).trans
      (congrArg (fun s : Γ(Spec ↧ℂ, ⊤) => (Scheme.ΓSpecIso ↧ℂ).hom s) hcoef.symm)
  change r = 1 ↔ _
  constructor
  · intro h
    exact hev.trans ((congrArg (fun s => (Scheme.ΓSpecIso ↧ℂ).hom s) h).trans (map_one _))
  · intro h
    have he := congrArg (fun z : ℂ => (Scheme.ΓSpecIso ↧ℂ).inv z) (hev.symm.trans h)
    simpa only [Iso.hom_inv_id_apply, map_one] using he

end HodgeLean.Foundations.Curves.Picard.LineBundles.ScalarAutomorphismStepsProofs
