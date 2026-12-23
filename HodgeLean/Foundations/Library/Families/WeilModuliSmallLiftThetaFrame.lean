module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaFrameProofs
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_id
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_mul_act
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_mem_isFrameOn
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isClosedImmersion_toProj_of_isSectionBasis_of_closedImmersionBySections
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_bijective_smul_of_forall_exists_bijective_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_frame_of_frame_sum_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top

/-! # Projective presentations of Schrödinger frames

The section basis on the identity pullback gives a projective presentation of the original
polarisation, by the same construction used for the complex cube frame.
The operator and section lifts supply this basis over a square-zero extension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaFrame

private theorem sectionBasis_of_schrodingerFrame {g N n : ℕ} {S : Type} [CommRing S]
    {δ : Fin g → ℕ} [∀ i, NeZero (δ i)] (X : PolarisedAbelianScheme g (N + 1) n S)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (F : SchrodingerFrame X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ) :
    ∃ σ : Fin (N + 1) → Γ(X.pol, ⊤), IsSectionBasis X.f X.pol σ ∧
      ∀ i, F.σ (e i) = pullbackLocalSection (pullback.fst X.f (𝟙 _)) (σ i) := by
  let t := 𝟙 (Spec (CommRingCat.of S))
  let p := pullback.fst X.f t
  have : IsIso p := inferInstanceAs (IsIso (pullback.fst X.f (𝟙 _)))
  have : IsIso ((pullbackPushforwardAdjunction p).unit.app X.pol) :=
    CechSchemeIsoTransport.isIso_pullbackUnit_of_iso (asIso p) X.pol
  have hpb : Function.Bijective (fun s : Γ(X.pol, ⊤) ↦ pullbackLocalSection p s) :=
    ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction p).unit.app X.pol).app ⊤)
  choose σ hσ using fun i : Fin (N + 1) ↦ hpb.surjective (F.σ (e i))
  refine ⟨σ, ?_, fun i ↦ (hσ i).symm⟩
  let coeff := (X.f.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
  have hcoeff (a : S) : p.app ⊤ (coeff a) = baseScalar X.f t a := by
    change p.app ⊤ ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a)) = _
    have happ : X.f.appLE ⊤ ⊤ le_top = X.f.appTop := Scheme.Hom.appLE_eq_app X.f
    rw [happ]
    change (X.f.appTop ≫ p.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a) =
      (pullback.snd X.f t).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a)
    rw [← Scheme.Hom.comp_appTop, pullback.condition, Category.comp_id]
  have hsum (c : Fin (N + 1) → S) :
      pullbackLocalSection p (∑ i, coeff (c i) • σ i) =
        ∑ j, baseScalar X.f t (c (e.symm j)) • F.σ j := by
    rw [pullbackLocalSection_sum]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [Equiv.symm_apply_apply, pullbackLocalSection_smul]
    exact congrArg₂
      (fun (a : Γ(Limits.pullback X.f t, ⊤))
        (s : Γ((Scheme.Modules.pullback p).obj X.pol, ⊤)) ↦ a • s)
      (hcoeff (c i)) (hσ i)
  have hcomp : Function.Bijective
      (fun c : Fin (N + 1) → S ↦ pullbackLocalSection p (∑ i, coeff (c i) • σ i)) := by
    simp only [hsum]
    exact F.basis.comp ((Equiv.arrowCongr e (Equiv.refl S)).bijective)
  change Function.Bijective (fun c : Fin (N + 1) → S ↦ ∑ i, coeff (c i) • σ i)
  refine ⟨fun a b hab ↦ hcomp.injective (congrArg (fun s ↦ pullbackLocalSection p s) hab), fun s ↦ ?_⟩
  obtain ⟨c, hc⟩ := hcomp.surjective (pullbackLocalSection p s)
  exact ⟨c, hpb.injective hc⟩

private theorem projPresentation_of_sectionBasis {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (M : A.Modules) (hva : M.ClosedImmersionBySections f) {N : ℕ}
    (σ : Fin (N + 1) → Γ(M, ⊤)) (hσ : IsSectionBasis f M σ) :
    ∃ P : M.ProjPresentation f N, P.σ = σ := by
  obtain ⟨m, Q, _⟩ := hva
  let FrameOn (s : Γ(M, ⊤)) (U : A.Opens) : Prop :=
    ∀ V : A.Opens, V ≤ U → Function.Bijective fun a : Γ(A, V) ↦
      a • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s : Γ(M, V))
  let W (i : Fin (N + 1)) := ⨆ (U : A.Opens) (_ : FrameOn (σ i) U), U
  have hW : iSup W = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨j, U, hxU, hU⟩ := Q.exists_mem_isFrameOn x
    obtain ⟨c, hc⟩ := hσ.surjective (Q.σ j)
    let coeff (i : Fin (N + 1)) : Γ(A, ⊤) := (f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso _).inv.hom (c i))
    have heq : ∑ i, coeff i • σ i = Q.σ j := hc
    have hQ : FrameOn (Q.σ j) U := fun V hV ↦ hU le_top hV
    have hsum : FrameOn (∑ i, coeff i • σ i) U := heq.symm ▸ hQ
    obtain ⟨i, V, hxV, hV⟩ := exists_frame_of_frame_sum_smul M coeff σ x ⟨U, hxU, hsum⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, TopologicalSpace.Opens.mem_iSup.mpr
      ⟨V, TopologicalSpace.Opens.mem_iSup.mpr ⟨hV, hxV⟩⟩⟩
  have hframe (i : Fin (N + 1)) (V : A.Opens) (hV : V ≤ W i) :
      Function.Bijective fun a : Γ(A, V) ↦
        a • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ i) : Γ(M, V)) := by
    apply bijective_smul_of_forall_exists_bijective_smul M (σ i) V
    intro x hx
    obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV hx)
    obtain ⟨hU, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    exact ⟨U, hxU, hU⟩
  obtain ⟨P, hP, _⟩ := exists_projPresentation_of_iSup_eq_top f M N σ W hW hframe
  exact ⟨P, hP⟩

/-- A Schrödinger frame on the identity pullback gives a theta-adapted projective frame
on the original polarised scheme.
Source: FLT port at 6e837e75,
`Scheme.Modules.exists_projPresentation_of_iSup_eq_top` and
`Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_isSectionBasis_of_closedImmersionBySections`
(checked against source). -/
public theorem exists_adapted_of_schrodingerFrame {g N n : ℕ} {S : Type} [CommRing S]
    {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (X : PolarisedAbelianScheme g (N + 1) n S)
    (F : SchrodingerFrame X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ) :
    ∃ Y : FramedPolarisedAbelianScheme g N n S,
      PolarisedAbelianScheme.IsPullback (RingHom.id S) X Y.toPolarisedAbelianScheme ∧
        Y.IsThetaAdapted δ e := by
  obtain ⟨σ, hσ, hF⟩ := sectionBasis_of_schrodingerFrame X e F
  obtain ⟨P, hP⟩ := projPresentation_of_sectionBasis X.f X.pol X.pol_veryAmple σ hσ
  have hPb : IsSectionBasis X.f X.pol P.σ := hP.symm ▸ hσ
  let Y : FramedPolarisedAbelianScheme g N n S :=
    ⟨X, P, P.isClosedImmersion_toProj_of_isSectionBasis_of_closedImmersionBySections X.pol_veryAmple hPb, hPb⟩
  obtain ⟨p, hp, hmul, hlev, hpol, _⟩ := FramedPolarisedAbelianScheme.isPullback_id Y
  refine ⟨Y, ⟨p, hp, hmul, hlev, hpol⟩, F, fun i ↦ ?_⟩
  change F.σ (e i) = pullbackLocalSection (pullback.fst X.f (𝟙 _)) (P.σ i)
  rw [hP]
  exact hF i

/-- Lift the reduced shifts and character operators to the given polarised lift.

The Schrödinger frame `F₀` records the reduced operators only through their action on its basis. The reduced
polarisation is very ample, so this action is faithful: the closed immersion by sections fixes the
translation of a theta point, and the local frames of the line bundle fix its isomorphism
(`WeilModuliSmallLiftThetaOrbitOps.thetaPt_eq_of_act_eq_of_veryAmple`). The frame relations are therefore
identities in the reduced theta group. A theta point of order dividing the degree lifts once its translation
is lifted to torsion of order dividing the degree; the degree-th power of such a lift reduces to one, so it
is a unit scalar in the square-zero scalar kernel `{c | ψ c = 1}`. The degree is invertible and
`(ker ψ)^2 = ⊥`, so the degree-th power is a bijection on that kernel: each lift has a unique scalar
correction of order dividing the degree. Uniqueness of these corrected lifts carries the reduced relations
to the lifted operators.

Source: Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1, Theorem 2 and
pp. 297–298, for the fibrewise representation and its projective coordinates (checked against source).
Reindexing: Mumford translates by `f(x + y)`, sending `δ_j` to `δ_{j - x}`; the Lean frame uses the positive
shift by `h`, that is Mumford's `x = -h`. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*
(revision 2021), Cor. 1.3.1.12, is not checked against the text: its text is not in the local source
library, so it is not checked here. -/
public theorem exists_thetaOrbitOperators_of_sq_eq_bot {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
    (ψ : B →+* B₀) (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (hunit : IsUnit ((N + 1 : ℕ) : B))
    (X : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y₀.toPolarisedAbelianScheme)
    (F₀ : SchrodingerFrame Y₀.f Y₀.L Y₀.pol (𝟙 _) δ) :
    Nonempty (ThetaOrbitOperators ψ X Y₀ F₀) :=
  exists_thetaOrbitOperators_of_sq_eq_bot_aux e ψ hψ hsq hunit X Y₀ hpb F₀

/-- Lift the zero-index section to a common fixed section with a basis of translates.

Before any averaging, global sections over `ψ` reduce surjectively by the section base-change
isomorphism
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_linearEquiv_tensorProduct_sections_pullback_type0`,
which sends `a ⊗ s` to `a • pullbackLocalSection _ s`. The Proofs module reaches it through
`WeilModuliSmallLiftThetaOrbitBasis.exists_sectionReduction`, which transports it to the identity
pullbacks: the section reduction is onto, with kernel `RingHom.ker ψ • ⊤`. The FLT
finite-projective clause
`GoodReductionJacobian.AbelianSchemePropertyBundle.finite_and_projective_sections_of_closedImmersionBySections_type0`
alone does not give this surjectivity; it only makes the sections finite projective over `B`.
The degree is a unit, so averaging the commuting character operators
(`WeilModuliSmallLiftThetaOrbitBasis.exists_common_fixed_lift`) gives a fixed lift of the
zero-index section. After averaging, the translates reduce to the given Schrödinger basis, so
the orbit map is onto modulo `ker ψ` and its kernel lies in `ker ψ • ⊤`. Nilpotent Nakayama for
the square-zero ideal, with projectivity of the sections (`Module.projective_lifting_property`),
then makes the orbit map bijective: `WeilModuliSmallLiftThetaOrbitBasis.bijective_of_squareZero`.

Source: Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1,
Theorem 2 and pp. 297–298, for the fibrewise representation and its projective coordinates
(checked against source). Reindexing: Mumford translates by `f(x + y)`, sending `δ_j` to
`δ_{j - x}`; the Lean frame uses the positive shift by `h` (index `j` to `j + h`), that is
Mumford's `x = -h`. FLT at 6e837e75,
`AbelianSchemePropertyBundle.exists_linearEquiv_tensorProduct_sections_pullback_type0` and
`AbelianSchemePropertyBundle.sections_finite_projective_and_isSectionBasisOn_pullback_type0`
(checked against source). -/
public theorem exists_basisVector_of_reduced_thetaOrbit {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
    (ψ : B →+* B₀) (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (hunit : IsUnit ((N + 1 : ℕ) : B))
    (X : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y₀.toPolarisedAbelianScheme)
    (F₀ : SchrodingerFrame Y₀.f Y₀.L Y₀.pol (𝟙 _) δ)
    (op : ThetaOrbitOperators ψ X Y₀ F₀) :
    ∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst X.f (𝟙 _))).obj X.pol, ⊤),
      op.line.hom.app ⊤ (pullbackLocalSection op.reduce s) = F₀.σ 0 ∧
      (∀ χ, (op.diagonal χ).act s = s) ∧
      Function.Bijective (fun c : ((i : Fin g) → ZMod (δ i)) → B ↦
        ∑ h, baseScalar X.f (𝟙 _) (c h) • (op.shift (Multiplicative.ofAdd h)).act s) :=
  exists_basisVector_of_reduced_thetaOrbit_aux e ψ hψ hsq hunit X Y₀ hpb F₀ op

/-- The orbit of a common fixed section gives the Schrödinger basis when shifts multiply
and the character operators commute with each shift up to its character scalar.
Source: Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1,
Theorem 2 and pp. 297–298 (checked against source), and FLT at 6e837e75,
`Polarisation.ThetaPt.mul_act` (checked against source). -/
public theorem exists_adapted_of_thetaOrbit {g N n : ℕ} {S : Type} [CommRing S]
    {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (X : PolarisedAbelianScheme g (N + 1) n S) :
    let K := (i : Fin g) → ZMod (δ i)
    let t := 𝟙 (Spec (CommRingCat.of S))
    let Θ := ThetaPt X.f X.L X.pol t
    let V := Γ((Scheme.Modules.pullback (Limits.pullback.fst X.f t)).obj X.pol, ⊤)
    ∀ (shift : Multiplicative K →* Θ) (diagonal : AddChar K S → Θ) (s : V),
      (∀ χ, (diagonal χ).act s = s) →
      (∀ χ h (v : V), (diagonal χ).act ((shift (Multiplicative.ofAdd h)).act v) =
        baseScalar X.f t (χ h) • (shift (Multiplicative.ofAdd h)).act ((diagonal χ).act v)) →
      Function.Bijective (fun c : K → S ↦
        ∑ h, baseScalar X.f t (c h) • (shift (Multiplicative.ofAdd h)).act s) →
      ∃ Y : FramedPolarisedAbelianScheme g N n S,
        PolarisedAbelianScheme.IsPullback (RingHom.id S) X Y.toPolarisedAbelianScheme ∧
          Y.IsThetaAdapted δ e := by
  intro K t Θ V shift diagonal s hfixed hcomm hb
  let F : SchrodingerFrame X.f X.L X.pol t δ :=
    { σ := fun h ↦ (shift (Multiplicative.ofAdd h)).act s
      basis := hb
      lift := fun h ↦ shift (Multiplicative.ofAdd h)
      dualLift := diagonal
      lift_act := fun h k ↦ by
        rw [← ThetaPt.mul_act, ← map_mul]
        rfl
      dualLift_act := fun χ h ↦ hcomm χ h s |>.trans (by rw [hfixed]) }
  exact exists_adapted_of_schrodingerFrame e X F

#print axioms exists_adapted_of_schrodingerFrame
#print axioms exists_thetaOrbitOperators_of_sq_eq_bot
#print axioms exists_basisVector_of_reduced_thetaOrbit
#print axioms exists_adapted_of_thetaOrbit

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaFrame
