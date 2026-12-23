module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms

/-! # Reconstruction of the projective twist from its coordinate presentation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules Opposite

namespace HodgeLean.Foundations.Library.BaseChange.TwistingSheafFromPresentation

universe u

private abbrev restrict {X : Scheme.{u}} (M : X.Modules)
    {V W : X.Opens} (h : W ≤ V) :=
  M.presheaf.map (homOfLE h).op

private theorem restrict_comp {X : Scheme.{u}} (M : X.Modules)
    {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(M, U)) :
    restrict M h' (restrict M h s) = restrict M (h'.trans h) s := by
  dsimp only [restrict]
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

private def frameEquiv {X : Scheme.{u}} {M : X.Modules} {U W : X.Opens}
    {s : Γ(M, U)} (hs : IsFrameOn s U) (h : W ≤ U) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective
    { toFun := fun a => a • restrict M h s
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun _ _ => mul_smul _ _ _ }
    (hs h h)

open GlueOfCocycle in
private theorem frameCoordinate_restrict {X : Scheme.{u}} {M : X.Modules}
    {U V W : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U)
    (h : V ≤ U) (h' : W ≤ V) (x : Γ(M, V)) :
    (frameEquiv hs (h'.trans h)).symm (restrict M h' x) =
      rO h' ((frameEquiv hs h).symm x) := by
  apply (frameEquiv hs (h'.trans h)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hx := (frameEquiv hs h).apply_symm_apply x
  change (frameEquiv hs h).symm x • restrict M h s = x at hx
  refine (congrArg (restrict M h') hx).symm.trans ?_
  change M.presheaf.map (homOfLE h').op ((frameEquiv hs h).symm x • restrict M h s) =
    rO h' ((frameEquiv hs h).symm x) • restrict M (h'.trans h) s
  rw [M.map_smul]
  exact congrArg (rO h' ((frameEquiv hs h).symm x) • ·) (restrict_comp M h h' s)

section Cocycle

open GlueOfCocycle

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (c : UnitCocycle U)
    {M : X.Modules} {s : ∀ i, Γ(M, U i)} (hs : ∀ i, IsFrameOn (s i) (U i))

private def coordinate (V : X.Opens) (x : Γ(M, V)) (i : ι) : Γ(X, V ⊓ U i) :=
  (frameEquiv (hs i) (inf_le_right : V ⊓ U i ≤ U i)).symm (restrict M inf_le_left x)

private theorem coordinate_restrict {V W : X.Opens} (h : W ≤ V) (x : Γ(M, V)) (i : ι) :
    coordinate hs W (restrict M h x) i =
      rO (inf_le_inf_right (U i) h) (coordinate hs V x i) := by
  unfold coordinate
  rw [← frameCoordinate_restrict, restrict_comp, restrict_comp]

private theorem coordinate_compatible
    (htrans : ∀ i j, restrict M (inf_le_right : U i ⊓ U j ≤ U j) (s j) =
      c.u i j • restrict M (inf_le_left : U i ⊓ U j ≤ U i) (s i))
    (V : X.Opens) (x : Γ(M, V)) (i j : ι) :
    rO (leTi V i j) (coordinate hs V x i) =
      rO (leij V i j) (c.u i j) * rO (leTj V i j) (coordinate hs V x j) := by
  unfold coordinate
  rw [← frameCoordinate_restrict, ← frameCoordinate_restrict, restrict_comp, restrict_comp]
  let W := V ⊓ (U i ⊓ U j)
  have hi : W ≤ U i := inf_le_right.trans inf_le_left
  have hj : W ≤ U j := inf_le_right.trans inf_le_right
  let a := (frameEquiv (hs j) hj).symm (restrict M (inf_le_left : W ≤ V) x)
  apply (frameEquiv (hs i) hi).injective
  rw [LinearEquiv.apply_symm_apply]
  change restrict M (inf_le_left : W ≤ V) x =
    (rO (leij V i j) (c.u i j) * a) • restrict M hi (s i)
  have h := congrArg (restrict M (leij V i j)) (htrans i j)
  rw [M.map_smul, restrict_comp, restrict_comp] at h
  have ha := (frameEquiv (hs j) hj).apply_symm_apply (restrict M inf_le_left x)
  change a • restrict M hj (s j) = restrict M (inf_le_left : W ≤ V) x at ha
  rw [← ha, h, smul_smul, mul_comm a]

private def toCocycleSections
    (htrans : ∀ i j, restrict M (inf_le_right : U i ⊓ U j ≤ U j) (s j) =
      c.u i j • restrict M (inf_le_left : U i ⊓ U j ≤ U i) (s i))
    (V : X.Opens) : Γ(M, V) →ₗ[Γ(X, V)] Γ(glueOfCocycle c, V) where
  toFun x := glueMk c V (coordinate hs V x) (coordinate_compatible c hs htrans V x)
  map_add' x y := by
    apply glue_ext c
    intro i
    simp only [glueComponent_glueMk, map_add, coordinate]
  map_smul' a x := by
    apply glue_ext c
    intro i
    simp only [RingHom.id_apply, glueComponent_glueMk, glueComponent_smul, coordinate]
    rw [M.map_smul, LinearEquiv.map_smul]
    rfl

private def toCocycle
    (htrans : ∀ i j, restrict M (inf_le_right : U i ⊓ U j ≤ U j) (s j) =
      c.u i j • restrict M (inf_le_left : U i ⊓ U j ≤ U i) (s i)) :
    M ⟶ glueOfCocycle c :=
  ⟨{ app := fun V => ModuleCat.ofHom (toCocycleSections c hs htrans V.unop)
     naturality := fun {V W} f => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       let h := f.unop.le
       change toCocycleSections c hs htrans W.unop (restrict M h x) =
         restrict (glueOfCocycle c) h (toCocycleSections c hs htrans V.unop x)
       apply glue_ext c
       intro i
       simp only [toCocycleSections, LinearMap.coe_mk, AddHom.coe_mk, glueComponent_map,
         glueComponent_glueMk]
       exact coordinate_restrict hs h x i }⟩

private theorem coordinate_on_chart (i : ι) {V : X.Opens} (hi : V ≤ U i) (a : Γ(X, V)) :
    coordinate hs V (frameEquiv (hs i) hi a) i = rO (inf_le_left : V ⊓ U i ≤ V) a := by
  unfold coordinate
  rw [frameCoordinate_restrict (hs i) hi inf_le_left, LinearEquiv.symm_apply_apply]

private theorem glueComponent_on_chart (i : ι) {V : X.Opens} (hi : V ≤ U i) :
    Function.Injective (glueComponent c V i) := by
  let e := frameEquiv (isFrameOn_glueFrame c i) hi
  have he (a : Γ(X, V)) : glueComponent c V i (e a) = rO inf_le_left a := by
    change glueComponent c V i (a • restrict (glueOfCocycle c) hi (glueFrame c i)) = _
    rw [glueComponent_smul, glueComponent_map, glueComponent_glueFrame_self, map_one, mul_one]
  intro x y h
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [he, he] at h
  exact congrArg e ((rO_bijective_of_le_le inf_le_left (le_inf le_rfl hi)).1 h)

include hs in
private theorem iso_of_cocycle_frames (hU : ⨆ i, U i = ⊤)
    (htrans : ∀ i j, restrict M (inf_le_right : U i ⊓ U j ≤ U j) (s j) =
      c.u i j • restrict M (inf_le_left : U i ⊓ U j ≤ U i) (s i)) :
    Nonempty (M ≅ glueOfCocycle c) := by
  let φ := toCocycle c hs htrans
  have hφ : IsIso φ := by
    apply Hom.isIso_of_isIso_app_of_iSup_eq_top φ U hU
    intro i V hi
    have hcomp : Function.Bijective (fun x => glueComponent c V i (φ.app V x)) := by
      have he : (fun a => coordinate hs V (frameEquiv (hs i) hi a) i) =
          rO (inf_le_left : V ⊓ U i ≤ V) := funext (coordinate_on_chart hs i hi)
      have hc : Function.Bijective (fun a => coordinate hs V (frameEquiv (hs i) hi a) i) := by
        rw [he]
        exact rO_bijective_of_le_le inf_le_left (le_inf le_rfl hi)
      change Function.Bijective (fun x => coordinate hs V x i)
      exact (Function.Bijective.of_comp_iff _ (frameEquiv (hs i) hi).bijective).mp hc
    have hb : Function.Bijective (φ.app V) := by
      refine ⟨fun x y h => hcomp.1 (congrArg (glueComponent c V i) h), ?_⟩
      intro y
      obtain ⟨x, hx⟩ := hcomp.2 (glueComponent c V i y)
      exact ⟨x, glueComponent_on_chart c i hi hx⟩
    let e := (AddEquiv.ofBijective (φ.app V).hom hb).toAddCommGrpIso
    change IsIso e.hom
    infer_instance
  exact ⟨asIso φ⟩

end Cocycle

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coordinate frames of a projective presentation over the identity recover the twist.
Source: Stacks Project (2026), Lemma 27.10.3 (Tag 01MT) and Lemma 27.11.6 (Tag 01N2),
checked against source. -/
theorem reconstruct_of_identity (R : Type u) [CommRing R] (n : ℕ)
    (M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    (P : M.ProjPresentation (ProjSpace.π R n) n) (hP : P.toProj = 𝟙 _) :
    Nonempty (M ≅ ProjSpace.twistingSheaf R n) := by
  let U := ProjSpace.twistingCover R n
  let s (i : ULift.{u} (Fin (n + 1))) : Γ(M, U i) := restrict M le_top (P.σ i.down)
  have hs (i : ULift.{u} (Fin (n + 1))) : IsFrameOn (s i) (U i) := by
    have hi : IsFrameOn (P.σ i.down) (U i) := by
      intro W _ hWi
      have h := P.frame i.down W
      rw [hP] at h
      exact h hWi
    exact hi.map (homOfLE (le_top : U i ≤ ⊤))
  apply iso_of_cocycle_frames (ProjSpace.twistingCocycle R n) hs (ProjSpace.iSup_twistingCover R n)
  intro i j
  let a := ProjSpace.coordinateRatioSection R n i.down j.down
  have h := P.app_ratio_smul i.down j.down
  rw [hP] at h
  simp only [Scheme.Hom.id_app] at h
  change a • s i = restrict M (le_top : U i ≤ ⊤) (P.σ j.down) at h
  let W := U i ⊓ U j
  have hr := congrArg (restrict M (inf_le_left : W ≤ U i)) h
  have hj : restrict M (inf_le_right : W ≤ U j) (s j) =
      restrict M (inf_le_left : W ≤ U i)
        (restrict M (le_top : U i ≤ ⊤) (P.σ j.down)) :=
    (restrict_comp M le_top inf_le_right _).trans (restrict_comp M le_top inf_le_left _).symm
  exact hj.trans (hr.symm.trans (M.map_smul (homOfLE (inf_le_left : W ≤ U i)) a (s i)))

#print axioms reconstruct_of_identity

end HodgeLean.Foundations.Library.BaseChange.TwistingSheafFromPresentation
