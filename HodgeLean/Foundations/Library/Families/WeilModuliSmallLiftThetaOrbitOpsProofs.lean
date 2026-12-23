module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitReduction
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaTorsionLift
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_lift_one_comp_translate_comp_fst
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_mem_isFrameOn
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_of_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_toProj_eq_of_forall_sections_eq
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts

/-! # Geometric inputs for lifting the theta operators -/

noncomputable section

open AlgebraicGeometry CategoryTheory Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitOps

open WeilModuliSmallLiftThetaOrbitReduction

section Faithful

open CategoryTheory.Limits TopologicalSpace GoodReductionJacobian Scheme.Modules

private theorem hom_eq_of_presentation_sections {B : Type} [CommRing B]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} {L M : A.Modules} {N : ℕ}
    (P : L.ProjPresentation f N) (α β : L ⟶ M)
    (h : ∀ i, α.app ⊤ (P.σ i) = β.app ⊤ (P.σ i)) : α = β := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  exact TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U _ _ (by
    intro x hx
    obtain ⟨i, V, hxV, hframe⟩ := P.exists_mem_isFrameOn x
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hx, hxV⟩
    let j : W ⟶ U := homOfLE inf_le_left
    let k : W ⟶ ⊤ := homOfLE le_top
    obtain ⟨r, hr⟩ := (hframe (W := W) le_top inf_le_right).surjective
      (L.presheaf.map j.op s)
    have hframe' : α.app W (L.presheaf.map k.op (P.σ i)) =
        β.app W (L.presheaf.map k.op (P.σ i)) := by
      calc
        _ = M.presheaf.map k.op (α.app ⊤ (P.σ i)) := α.mapPresheaf.naturality_apply k.op _
        _ = M.presheaf.map k.op (β.app ⊤ (P.σ i)) := congrArg _ (h i)
        _ = _ := (β.mapPresheaf.naturality_apply k.op _).symm
    have hlocal : M.presheaf.map j.op (α.app U s) =
        M.presheaf.map j.op (β.app U s) := by
      rw [← mapPresheaf_app α (Opposite.op U), ← mapPresheaf_app β (Opposite.op U),
        ← α.mapPresheaf.naturality_apply, ← β.mapPresheaf.naturality_apply,
        mapPresheaf_app, mapPresheaf_app]
      rw [← hr, Hom.app_smul, Hom.app_smul, hframe']
    simpa only [TopCat.Presheaf.germ_res_apply] using
      congrArg (fun v ↦ M.presheaf.germ W x hxW v) hlocal)

private theorem exists_pullbackPresentation_over {B : Type} [CommRing B] {A A' : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of B)} {f' : A' ⟶ Spec (CommRingCat.of B)}
    {M : A.Modules} {N : ℕ} (P : M.ProjPresentation f N) (p : A' ⟶ A) (hp : p ≫ f = f') :
    ∃ Q : ((Scheme.Modules.pullback p).obj M).ProjPresentation f' N,
      (∀ i, Q.σ i = pullbackLocalSection p (P.σ i)) ∧ Q.toProj = p ≫ P.toProj := by
  subst f'
  exact P.exists_projPresentation_pullback_sigma_eq_toProj_eq p

private theorem exists_actPresentation {B : Type} [CommRing B] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of B)} {L : RelativeGroupLaw B f} {M : A.Modules}
    {N : ℕ} (θ : ThetaPt f L M (𝟙 _))
    (P : ((Scheme.Modules.pullback (pullback.fst f (𝟙 _))).obj M).ProjPresentation
      (pullback.snd f (𝟙 _)) N) :
    ∃ Q : ((Scheme.Modules.pullback (pullback.fst f (𝟙 _))).obj M).ProjPresentation
        (pullback.snd f (𝟙 _)) N,
      Q.toProj = translate f L (𝟙 _) θ.pt ≫ P.toProj ∧
        ∀ i, Q.σ i = θ.act (P.σ i) := by
  let p := translate f L (𝟙 _) θ.pt
  have hp : p ≫ pullback.snd f (𝟙 _) = pullback.snd f (𝟙 _) :=
    translate_snd f L (𝟙 _) θ.pt
  obtain ⟨P', hσ, hproj⟩ := exists_pullbackPresentation_over P p hp
  obtain ⟨Q, hQ, hQσ⟩ := P'.exists_of_iso θ.iso
  refine ⟨Q, hQ.trans hproj, fun i ↦ ?_⟩
  rw [hQσ, hσ i]
  rfl

private theorem thetaPt_eq_of_pt_eq_and_act_eq {B : Type} [CommRing B] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of B)} {L : RelativeGroupLaw B f} {M : A.Modules}
    {N : ℕ} (a b : ThetaPt f L M (𝟙 _))
    (P : ((Scheme.Modules.pullback (pullback.fst f (𝟙 _))).obj M).ProjPresentation
      (pullback.snd f (𝟙 _)) N)
    (hpt : a.pt = b.pt) (h : ∀ v, a.act v = b.act v) : a = b := by
  rcases a with ⟨x, e⟩
  rcases b with ⟨y, e'⟩
  change x = y at hpt
  subst y
  let p := translate f L (𝟙 _) x
  obtain ⟨Q, hσ, _⟩ := P.exists_projPresentation_pullback_sigma_eq_toProj_eq p
  have he : e.hom = e'.hom := hom_eq_of_presentation_sections Q _ _ (by
    intro i
    rw [hσ]
    exact h (P.σ i))
  have he' : e = e' := Iso.ext he
  cases he'
  rfl

/-- The projective presentation determines the translation from the section action.
Its local frames then determine the isomorphism of the line bundles. -/
public theorem thetaPt_eq_of_act_eq_of_veryAmple_aux {g d n : ℕ} {B : Type} [CommRing B]
    (X : PolarisedAbelianScheme g d n B) (a b : ThetaPt X.f X.L X.pol (𝟙 _))
    (h : ∀ v, a.act v = b.act v) : a = b := by
  obtain ⟨N, P, hP⟩ := X.pol_veryAmple
  let p := pullback.fst X.f (𝟙 _)
  have hp : p ≫ X.f = pullback.snd X.f (𝟙 _) :=
    pullback.condition.trans (Category.comp_id _)
  obtain ⟨Q, _, hQ⟩ := exists_pullbackPresentation_over P p hp
  let : IsClosedImmersion P.toProj := hP
  have hmono : Mono Q.toProj := by
    rw [hQ]
    infer_instance
  obtain ⟨Qa, ha, hσa⟩ := exists_actPresentation a Q
  obtain ⟨Qb, hb, hσb⟩ := exists_actPresentation b Q
  have hproj : Qa.toProj = Qb.toProj :=
    Qa.toProj_eq_of_forall_sections_eq Qb fun i ↦ (hσa i).trans ((h (Q.σ i)).trans (hσb i).symm)
  have ht : translate X.f X.L (𝟙 _) a.pt = translate X.f X.L (𝟙 _) b.pt :=
    (cancel_mono Q.toProj).mp (ha.symm.trans (hproj.trans hb))
  apply thetaPt_eq_of_pt_eq_and_act_eq a b Q _ h
  apply Subtype.ext
  rw [← lift_one_comp_translate_comp_fst X.f X.L a.pt,
    ← lift_one_comp_translate_comp_fst X.f X.L b.pt, ht]

end Faithful

public theorem existsUnique_thetaPt_lift_of_pow_eq_one_aux {g d n : ℕ} {B B₀ : Type}
    [CommRing B] [IsNoetherianRing B] [CommRing B₀] (ψ : B →+* B₀)
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥) (hd : IsUnit (d : B))
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y) :
    ∃ r : ThetaOrbitReduction ψ X Y,
      ∀ θ₀ : ThetaPt Y.f Y.L Y.pol (𝟙 _), θ₀ ^ d = 1 →
        ∃! θ : ThetaPt X.f X.L X.pol (𝟙 _), r.theta θ = θ₀ ∧ θ ^ d = 1 := by
  obtain ⟨r, s, hs_eq, hs, hcomm, hker, hlift⟩ :=
    WeilModuliSmallLiftThetaTorsionLift.exists_thetaPt_lift_of_torsion_stabilizer ψ hψ hsq X Y hpb
      (fun i hi hrep =>
        WeilModuliSmallLiftThetaTorsionLift.isFinite_etale_relative_polarisation_stabilizer
          X hd i hi hrep)
  have hscalar (c : Bˣ) (hc : ψ (c : B) = 1) : r.theta (s c) = 1 := by
    have hmap : Units.map (ψ : B →* B₀) c = 1 := Units.ext hc
    have hone : r.theta (ThetaPt.ofScalar (1 : Bˣ)) = 1 := by
      rw [← hs_eq, map_one, map_one]
    have hreduce_one := (r.scalar (1 : Bˣ)).symm.trans hone
    rw [map_one] at hreduce_one
    rw [hs_eq, r.scalar, hmap, hreduce_one]
  refine ⟨r, fun θ₀ hθ₀ => ?_⟩
  obtain ⟨θ, hθ⟩ := hlift θ₀ hθ₀
  exact WeilModuliSmallLiftThetaTorsionLift.existsUnique_lift_pow_eq_one_of_scalarKernel
    ψ hsq d hd r.theta s hs hcomm hscalar hker θ₀ hθ₀ θ hθ

#print axioms existsUnique_thetaPt_lift_of_pow_eq_one_aux

#print axioms thetaPt_eq_of_act_eq_of_veryAmple_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitOps
