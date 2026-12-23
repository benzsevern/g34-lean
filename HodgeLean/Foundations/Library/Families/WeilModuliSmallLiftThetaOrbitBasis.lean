module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaGroupLaw
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_act_add_and_act_baseScalar_smul
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_mul_act
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_one_act
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.BaseChange.SectionUnitComposition
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_linearEquiv_tensorProduct_sections_pullback_type0
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_finite_and_projective_sections_of_closedImmersionBySections_type0
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Noetherian.Basic

/-! # Lifting fixed theta sections and their orbit bases -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Polarisation
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitBasis

section Averaging

variable {R S M W ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup W] [Module S W]

/-- Average the first `d` powers of an endomorphism, with scalar `a`.
Source: Mathlib v4.36.0, `Mathlib/RepresentationTheory/Invariants.lean`, `GroupAlgebra.average`
and `Representation.averageMap`, the average `⅟|G| • ∑ g` over a finite group (checked against
source); here the group is cyclic of order `d` and `a` plays the role of `⅟d`. -/
@[expose] public def average (a : R) (d : ℕ) (T : Module.End R M) (v : M) : M :=
  a • ∑ j ∈ Finset.range d, (T ^ j) v

private theorem apply_pow (T : Module.End R M) (j : ℕ) (v : M) :
    T ((T ^ j) v) = (T ^ (j + 1)) v := by
  rw [pow_succ']
  rfl

private theorem apply_average {a : R} {d : ℕ} {T : Module.End R M} (hT : T ^ d = 1)
    (v : M) : T (average a d T v) = average a d T v := by
  unfold average
  rw [_root_.map_smul, map_sum]
  congr 1
  simp only [apply_pow]
  have h : (∑ j ∈ Finset.range d, (T ^ j) v) + (T ^ d) v =
      (T ^ 0) v + ∑ j ∈ Finset.range d, (T ^ (j + 1)) v := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
    exact add_comm _ _
  simp only [hT, pow_zero, one_apply_eq_self] at h
  rw [add_comm v] at h
  exact (add_right_cancel h).symm

private theorem commute_average {a : R} {d : ℕ} {T U : Module.End R M} (h : Commute U T)
    {v : M} (hv : U v = v) : U (average a d T v) = average a d T v := by
  rw [average, _root_.map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := DFunLike.congr_fun (h.pow_right j).eq v
  change U ((T ^ j) v) = (T ^ j) (U v) at hj
  rw [hj, hv]

private theorem reduce_average {ψ : R →+* S} (ρ : M →ₛₗ[ψ] W) {a : R} {d : ℕ}
    (ha : a * (d : R) = 1) {T : Module.End R M} {w : W}
    (hT : ∀ v, ρ v = w → ρ (T v) = w) {v : M} (hv : ρ v = w) :
    ρ (average a d T v) = w := by
  have hpow (j : ℕ) : ρ ((T ^ j) v) = w := by
    induction j with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hv
    | succ j ih => rw [← apply_pow]; exact hT _ ih
  rw [average, map_smulₛₗ, map_sum]
  simp only [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul S, smul_smul]
  rw [← map_natCast ψ, ← map_mul, ha, map_one, one_smul]

/-- Lift a common fixed vector through a surjective reduction by averaging finitely many
commuting operators whose differences from the identity span all the differences.
Source: Mathlib v4.36.0, `Mathlib/RepresentationTheory/Invariants.lean`,
`Representation.averageMap_invariant`, averaging lands in the invariants (checked against
source); the reduction to finitely many operators uses `IsNoetherian.noetherian`
(`Mathlib/RingTheory/Noetherian/Defs.lean`). -/
public theorem exists_common_fixed_lift [IsNoetherian R (Module.End R M)] {ψ : R →+* S}
    (ρ : M →ₛₗ[ψ] W) (hρ : Function.Surjective ρ)
    (T : ι → Module.End R M) {d : ℕ} (hd : IsUnit (d : R))
    (hpow : ∀ i, (T i) ^ d = 1) (hc : ∀ i j, Commute (T i) (T j))
    (w : W) (hw : ∀ i v, ρ v = w → ρ (T i v) = w) :
    ∃ v, ρ v = w ∧ ∀ i, T i v = v := by
  classical
  obtain ⟨u, hu⟩ := hd
  let a := (↑(u⁻¹) : R)
  have ha : a * (d : R) = 1 := by rw [← hu]; exact u.inv_mul
  let D (i : ι) : Module.End R M := T i - 1
  have hfg := IsNoetherian.noetherian (Submodule.span R (Set.range D))
  obtain ⟨b, hb, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have havg (c : Finset (Module.End R M)) (hsub : (↑c : Set (Module.End R M)) ⊆ Set.range D) :
      ∃ v, ρ v = w ∧ ∀ i, D i ∈ c → T i v = v := by
    induction c using Finset.induction_on with
    | empty =>
      obtain ⟨v, hv⟩ := hρ w
      exact ⟨v, hv, fun i hi ↦ (Finset.notMem_empty (D i) hi).elim⟩
    | insert x c _ ih =>
      obtain ⟨i, hi⟩ := hsub (Finset.mem_insert_self x c)
      obtain ⟨v, hv, hfix⟩ := ih (fun y hy ↦ hsub (Finset.mem_insert_of_mem hy))
      refine ⟨average a d (T i) v, reduce_average ρ ha (hw i) hv, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with he | hm
      · have ht : T j = T i := by
          have h := he.trans hi.symm
          exact sub_left_inj.mp (show T j - 1 = T i - 1 from h)
        rw [ht]
        exact apply_average (hpow i) v
      · exact commute_average (hc j i) (hfix j hm)
  obtain ⟨v, hv, hfix⟩ := havg b hb
  refine ⟨v, hv, fun i ↦ ?_⟩
  let ev : Module.End R M →ₗ[R] M := LinearMap.applyₗ (R := R) v
  have hle : Submodule.span R (↑b : Set (Module.End R M)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j, rfl⟩ := hb hx
    change T j v - v = 0
    exact sub_eq_zero.mpr (hfix j hx)
  have hi := hle (hspan ▸ Submodule.subset_span (Set.mem_range_self i))
  change T i v - v = 0 at hi
  exact sub_eq_zero.mp hi

end Averaging

section Reduction

variable {R S M W : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Module S W]

private theorem one_tmul_surjective_and_ker (ψ : R →+* S) (hψ : Function.Surjective ψ) :
    letI : Algebra R S := ψ.toAlgebra
    let f := TensorProduct.mk R S M 1
    Function.Surjective f ∧ LinearMap.ker f = RingHom.ker ψ • ⊤ := by
  intro f
  letI : Algebra R S := ψ.toAlgebra
  let I := RingHom.ker ψ
  let er : (R ⧸ I) ≃ₗ[R] S :=
    { (ψ.quotientKerEquivOfSurjective hψ).toEquiv with
      map_add' := map_add _
      map_smul' := fun a b ↦ by
        change ψ.quotientKerEquivOfSurjective hψ (Ideal.Quotient.mk I a * b) =
          ψ a * ψ.quotientKerEquivOfSurjective hψ b
        rw [map_mul, RingHom.quotientKerEquivOfSurjective_apply_mk] }
  let et := TensorProduct.congr er (LinearEquiv.refl R M)
  let e := (TensorProduct.quotTensorEquivQuotSMul M I).symm ≪≫ₗ et
  have he (x : M) : e ((I • (⊤ : Submodule R M)).mkQ x) = f x := by
    have h := TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
    change et ((TensorProduct.quotTensorEquivQuotSMul M I).symm
      (Submodule.Quotient.mk x)) = f x
    rw [← h, LinearEquiv.symm_apply_apply]
    change TensorProduct.congr er (LinearEquiv.refl R M) (1 ⊗ₜ[R] x) = f x
    rw [TensorProduct.congr_tmul]
    change er 1 ⊗ₜ[R] x = 1 ⊗ₜ[R] x
    rw [show er 1 = 1 from map_one (ψ.quotientKerEquivOfSurjective hψ)]
  have hf : e.toLinearMap ∘ₗ (I • (⊤ : Submodule R M)).mkQ = f := LinearMap.ext he
  refine ⟨?_, ?_⟩
  · rw [← hf]
    exact e.surjective.comp (Submodule.mkQ_surjective _)
  · rw [← hf, LinearEquiv.ker_comp, Submodule.ker_mkQ]

private theorem squareZero_smul_top (I : Ideal R) (hsq : I ^ 2 = ⊥) :
    I • (I • (⊤ : Submodule R M)) = ⊥ := by
  rw [← mul_smul, ← pow_two, hsq, Submodule.bot_smul]

/-- A linear map to a projective module is bijective when, for a square-zero ideal `I`, its range
spans the target modulo `I • ⊤` and its kernel lies in `I • ⊤`. The first condition says the
reduction modulo `I` is surjective. The second, `ker f ≤ I • ⊤`, is weaker than injectivity of
the reduction modulo `I`, which asks `f⁻¹(I • ⊤) ≤ I • ⊤`; projectivity of the target makes the
weaker condition enough.
Source: Mathlib v4.36.0, `Mathlib/Algebra/Module/Projective.lean`,
`Module.projective_lifting_property` (checked against source), which splits the surjection; the
square-zero condition `I • I • ⊤ = ⊥` then gives surjectivity and kills the kernel. -/
public theorem bijective_of_squareZero {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Projective R N] (f : M →ₗ[R] N) (I : Ideal R) (hsq : I ^ 2 = ⊥)
    (hspan : f.range ⊔ I • ⊤ = ⊤) (hker : f.ker ≤ I • ⊤) :
    Function.Bijective f := by
  have hle : I • (⊤ : Submodule R N) ≤ f.range := by
    calc
      I • (⊤ : Submodule R N) = I • (f.range ⊔ I • ⊤) := by rw [hspan]
      _ = I • f.range := by rw [Submodule.smul_sup, squareZero_smul_top I hsq, sup_bot_eq]
      _ ≤ f.range := Submodule.smul_le_right
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp
    ((sup_eq_left.mpr hle).symm.trans hspan)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hsurj
  let p : M →ₗ[R] M := LinearMap.id - g.comp f
  have hp : p.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    have hx : f (g (f x)) = f x := DFunLike.congr_fun hg (f x)
    change f (x - g (f x)) = 0
    rw [map_sub, hx, sub_self]
  have hmap : (I • (⊤ : Submodule R M)).map p ≤ (⊥ : Submodule R M) := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact (Submodule.smul_mono le_rfl (hp.trans hker)).trans (squareZero_smul_top I hsq).le
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ ?_), hsurj⟩
  have hpx : p x = x := by
    change x - g (f x) = x
    rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  rw [← hpx]
  exact hmap (Submodule.mem_map_of_mem (hker hx))

end Reduction

/-- Scalars on sections over an affine base, obtained from the structure morphism.
Source: FLT port at 6e837e75, `AlgebraicGeometry.Polarisation.baseScalar`
(`Definitions/Def_AlgebraicGeometry_ThetaGroupAction.lean`), whose scalar map this module
structure uses (checked against source). -/
@[expose] public def sectionModule {R : Type} [CommRing R] {A : Scheme}
    (f : A ⟶ Spec (CommRingCat.of R)) (L : A.Modules) : Module R Γ(L, ⊤) :=
  Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom

private theorem pullback_scalar {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S)
    {A A₀ : Scheme} {f : A ⟶ Spec (CommRingCat.of R)} {f₀ : A₀ ⟶ Spec (CommRingCat.of S)}
    {r : A₀ ⟶ A} (h : r ≫ f = f₀ ≫ Spec.map (CommRingCat.ofHom ψ)) (a : R) :
    r.app ⊤ (((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom a) =
      ((Scheme.ΓSpecIso _).inv ≫ f₀.appTop).hom (ψ a) := by
  change ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ r.appTop).hom a =
    ((CommRingCat.ofHom ψ) ≫ (Scheme.ΓSpecIso _).inv ≫ f₀.appTop).hom a
  rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- The section reduction in a pullback of the identity-base-changed polarisation is
surjective and has kernel the scalar multiples of the ring kernel.
Source: FLT port at 6e837e75,
`GoodReductionJacobian.AbelianSchemePropertyBundle.finite_and_projective_sections_of_closedImmersionBySections_type0`
for finite projective sections and
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_linearEquiv_tensorProduct_sections_pullback_type0`
for sections base change (checked against source). -/
public theorem exists_sectionReduction {g d n : ℕ} {R S : Type}
    [CommRing R] [CommRing S] (X : PolarisedAbelianScheme g d n R)
    (ψ : R →+* S) (hψ : Function.Surjective ψ)
    {A₀ : Scheme} {f₀ : A₀ ⟶ Spec (CommRingCat.of S)}
    (r : A₀ ⟶ Limits.pullback X.f (𝟙 _))
    (hr : IsPullback r f₀ (Limits.pullback.snd X.f (𝟙 _)) (Spec.map (CommRingCat.ofHom ψ)))
    (L₀ : A₀.Modules)
    (line : (Scheme.Modules.pullback r).obj
      ((Scheme.Modules.pullback (Limits.pullback.fst X.f (𝟙 _))).obj X.pol) ≅ L₀) :
    let p := Limits.pullback.fst X.f (𝟙 _)
    let f := Limits.pullback.snd X.f (𝟙 _)
    let L := (Scheme.Modules.pullback p).obj X.pol
    letI := sectionModule f L
    letI := sectionModule f₀ L₀
    Module.Finite R Γ(L, ⊤) ∧ Module.Projective R Γ(L, ⊤) ∧
      ∃ ρ : Γ(L, ⊤) →ₛₗ[ψ] Γ(L₀, ⊤),
        (∀ v, ρ v = line.hom.app ⊤ (pullbackLocalSection r v)) ∧
        Function.Surjective ρ ∧ LinearMap.ker ρ = RingHom.ker ψ • ⊤ := by
  intro p f L
  letI := sectionModule f L
  letI := sectionModule f₀ L₀
  letI := sectionModule X.f X.pol
  letI : Algebra R S := ψ.toAlgebra
  have hp : IsPullback p f X.f (𝟙 _) := IsPullback.of_hasPullback X.f (𝟙 _)
  haveI : IsIso p := inferInstanceAs (IsIso (Limits.pullback.fst X.f (𝟙 _)))
  haveI : IsIso ((pullbackPushforwardAdjunction p).unit.app X.pol) :=
    CechSchemeIsoTransport.isIso_pullbackUnit_of_iso (asIso p) X.pol
  let pTop (v : Γ(X.pol, ⊤)) : Γ(L, ⊤) := pullbackLocalSection p v
  let sourceScalar (a : R) : Γ(X.A, ⊤) := ((Scheme.ΓSpecIso _).inv ≫ X.f.appTop).hom a
  let targetScalar (a : R) : Γ(Limits.pullback X.f (𝟙 _), ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom a
  let pulledScalar (a : R) : Γ(Limits.pullback X.f (𝟙 _), ⊤) :=
    p.app ⊤ (sourceScalar a)
  have hscalar (a : R) : pulledScalar a = targetScalar a :=
    pullback_scalar (RingHom.id R) (by simpa only [CommRingCat.ofHom_id, Spec.map_id] using hp.w) a
  let pull : Γ(X.pol, ⊤) →ₗ[R] Γ(L, ⊤) :=
    { toFun := pTop
      map_add' := pullbackLocalSection_add p
      map_smul' := fun a v ↦ by
        change pTop (sourceScalar a • v) = targetScalar a • pTop v
        have hs : pTop (sourceScalar a • v) = pulledScalar a • pTop v :=
          pullbackLocalSection_smul p _ _
        exact hs.trans (congrArg (fun b : Γ(Limits.pullback X.f (𝟙 _), ⊤) ↦ b • pTop v) (hscalar a)) }
  let P := LinearEquiv.ofBijective pull
    (ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction p).unit.app X.pol).app ⊤))
  have hfp := X.bundle.finite_and_projective_sections_of_closedImmersionBySections_type0
    X.L X.pol X.pol_isInvertible X.pol_veryAmple
  letI : Module.Finite R Γ(X.pol, ⊤) := hfp.1
  letI : Module.Projective R Γ(X.pol, ⊤) := hfp.2
  refine ⟨Module.Finite.equiv P, Module.Projective.of_equiv P, ?_⟩
  let lineMap := (line.hom.app ⊤).hom
  let ρ : Γ(L, ⊤) →ₛₗ[ψ] Γ(L₀, ⊤) :=
    { toFun := fun v ↦ lineMap (pullbackLocalSection r v)
      map_add' := fun v w ↦ by
        rw [pullbackLocalSection_add]
        exact lineMap.map_add _ _
      map_smul' := fun a v ↦ by
        change lineMap (pullbackLocalSection r (((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom a • v)) =
          ((Scheme.ΓSpecIso _).inv ≫ f₀.appTop).hom (ψ a) • lineMap (pullbackLocalSection r v)
        rw [pullbackLocalSection_smul, pullback_scalar ψ hr.w]
        exact line.hom.app_smul _ _ }
  have hb : IsPullback (r ≫ p) f₀ X.f (Spec.map (CommRingCat.ofHom ψ)) := by
    simpa only [Category.comp_id] using hr.paste_horiz hp
  let U := (r ≫ p) ⁻¹ᵁ (⊤ : X.A.Opens)
  let L' := (Scheme.Modules.pullback (r ≫ p)).obj X.pol
  letI : Module S Γ(L', U) :=
    Module.compHom _ ((Scheme.ΓSpecIso _).inv ≫ f₀.appLE ⊤ U le_top).hom
  obtain ⟨bc, hbc⟩ := X.bundle.exists_linearEquiv_tensorProduct_sections_pullback_type0
    X.L X.pol X.pol_isInvertible X.pol_veryAmple S ψ _ _ _ hb
  let α := ((Scheme.Modules.pullbackComp r p).app X.pol).hom.app ⊤
  have hα : Function.Bijective α := ConcreteCategory.bijective_of_isIso α
  have hline : Function.Bijective lineMap :=
    ConcreteCategory.bijective_of_isIso (line.hom.app ⊤)
  let q := TensorProduct.mk R S Γ(X.pol, ⊤) 1
  have hcomp (v : Γ(X.pol, ⊤)) : α (pullbackLocalSection r (P v)) = bc (q v) := by
    rw [show bc (q v) = pullbackLocalSection (r ≫ p) v from (hbc 1 v).trans (one_smul S (show Γ(L', U) from pullbackLocalSection (r ≫ p) v))]
    exact HodgeLean.Foundations.Library.BaseChange.sectionUnit_comp r p X.pol ⊤ v
  obtain ⟨hq, hker⟩ := one_tmul_surjective_and_ker (M := Γ(X.pol, ⊤)) ψ hψ
  refine ⟨ρ, fun _ ↦ rfl, ?_, ?_⟩
  · intro w
    obtain ⟨z, hz⟩ := hline.surjective w
    obtain ⟨v, hv⟩ := hq (bc.symm (α z))
    refine ⟨P v, (congrArg lineMap (hα.injective ?_)).trans hz⟩
    rw [hcomp, hv]
    exact bc.apply_symm_apply (α z)
  · have hpker (v : Γ(X.pol, ⊤)) : ρ (P v) = 0 ↔ q v = 0 := by
      calc
        ρ (P v) = 0 ↔ lineMap (pullbackLocalSection r (P v)) = lineMap 0 := by
          rw [lineMap.map_zero]
          rfl
        _ ↔ pullbackLocalSection r (P v) = 0 := hline.injective.eq_iff
        _ ↔ α (pullbackLocalSection r (P v)) = α 0 := hα.injective.eq_iff.symm
        _ ↔ q v = 0 := by
          have hzero : α 0 = bc 0 := α.hom.map_zero.trans bc.map_zero.symm
          rw [hcomp, hzero]
          exact bc.injective.eq_iff
    have hkp : (LinearMap.ker q).map P.toLinearMap = LinearMap.ker ρ := by
      ext v
      obtain ⟨w, rfl⟩ := P.surjective v
      constructor
      · rintro ⟨z, hz, he⟩
        exact (hpker w).2 (P.injective he ▸ hz)
      · intro h
        exact ⟨w, (hpker w).1 h, rfl⟩
    rw [← hkp, hker, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr P.surjective]

set_option maxHeartbeats 400000 in
/-- The theta action on the section module is a monoid action by linear endomorphisms.
Source: Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1,
pp. 297–298, for the representation of the theta group on sections (the passage the
`WeilModuliSmallLiftThetaFrame` docstrings cite, checked against source there), and FLT port at
6e837e75, `ThetaPt.one_act`, `ThetaPt.mul_act` and `ThetaPt.act_add_and_act_baseScalar_smul`
(checked against source). -/
@[expose] public def thetaAction {S R : Type} [CommRing S] [CommRing R] {A : Scheme}
    (f : A ⟶ Spec (CommRingCat.of S)) (G : GoodReductionJacobian.RelativeGroupLaw S f) (L : A.Modules)
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) :
    let M := (Scheme.Modules.pullback (Limits.pullback.fst f t)).obj L
    letI := sectionModule (Limits.pullback.snd f t) M
    ThetaPt f G L t →* Module.End R Γ(M, ⊤) := by
  intro M
  letI := sectionModule (Limits.pullback.snd f t) M
  let toEnd (θ : ThetaPt f G L t) : Module.End R Γ(M, ⊤) :=
    let h := ThetaPt.act_add_and_act_baseScalar_smul f G L t θ
    { toFun := θ.act, map_add' := h.1, map_smul' := h.2 }
  exact
    { toFun := toEnd
      map_one' := LinearMap.ext fun s ↦ @ThetaPt.one_act S _ A f G L R _ t s
      map_mul' := fun θ η ↦ LinearMap.ext fun s ↦ @ThetaPt.mul_act S _ A f G L R _ t θ η s }

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitBasis
