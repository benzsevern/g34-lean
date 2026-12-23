module

public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensor
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs

/-! # Generic steps for base change along a closed immersion of affine bases (chain B, B6c)

Three implications, none specific to projective space:

* `isIso_of_bijective_app_top`: a morphism of quasi-coherent modules on an affine scheme that is
  bijective on global sections is an isomorphism (on each basic open `D(f)` both section modules
  are the localizations at `f` of the global ones, `basicOpenLocalization_of_isQuasicoherent`);
* `tensorProduct_bijective_of_surjective_of_ker`: for a surjective ring map `A → B` with kernel
  `I`, an `A`-module `M` and a map `u : M → P` to a `B`-module, a `B`-linear map
  `t : B ⊗_A M → P` with `t (r ⊗ s) = r • u s` is bijective once `u` is surjective and every
  `s` with `u s = 0` lies in `I • M`;
* `pushforwardBaseChangeMap_isIso_of_sectionUnit`: for a closed immersion `b : Y' ⟶ Y` into an
  affine scheme, a commuting square `p' ≫ b = a ≫ p` and a module `N` with quasi-coherent direct
  images, the degree-zero base change map of `p_* N` along `b` is invertible once the global
  section unit `Γ(X, N) → Γ(X', a^* N)` is surjective with kernel inside
  `ker(Γ(Y) → Γ(Y')) • Γ(X, N)`. The proof reads the comparison on global sections through the
  chart tensor coordinates `pushforwardBaseChangeMap_affineChartTensor` and applies the first two
  steps.

These are the generic half of the closed half of B6
(`projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion`); the two section
statements it needs in high twist are `projectiveFlattening_closedRestriction_surjective` and
`projectiveFlattening_closedRestriction_kernel` (`ProjectiveFlatteningClosedRestriction.lean`).

Not claimed: anything about higher direct images, or a base that is not affine.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedRestrictionSteps

open HodgeLean.Foundations.Library.BaseChange (sectionUnitOn pushforwardBaseChange_preimage_le
  pushforwardBaseChangeMap_affineChartTensor)

universe u

/-- A morphism of quasi-coherent modules on an affine scheme that is bijective on global sections is
an isomorphism. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, Cor. 5.5 (on `Spec A`
the functor `M ↦ M~` is an equivalence onto quasi-coherent modules, with inverse `Γ`), citation not
checked against the text; Stacks Project, Schemes, Lemma 26.7.5 (Tag 01IB), citation not checked
against the text. -/
theorem isIso_of_bijective_app_top {X : Scheme.{u}} [IsAffine X] {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (h : Function.Bijective (φ.app ⊤)) : IsIso φ := by
  have hbo : ∀ f : Γ(X, ⊤), Function.Bijective (φ.app (X.basicOpen f)) := by
    intro f
    let i : X.basicOpen f ⟶ ⊤ := homOfLE (X.basicOpen_le f)
    have hM := Scheme.Modules.basicOpenLocalization_of_isQuasicoherent M
      ⟨⊤, isAffineOpen_top X⟩ f
    have hN := Scheme.Modules.basicOpenLocalization_of_isQuasicoherent N
      ⟨⊤, isAffineOpen_top X⟩ f
    have hMs : ∀ x : Γ(M, X.basicOpen f), ∃ (k : ℕ) (y : Γ(M, ⊤)),
        M.presheaf.map i.op y = X.presheaf.map i.op (f ^ k) • x := hM.1
    have hNs : ∀ x : Γ(N, X.basicOpen f), ∃ (k : ℕ) (y : Γ(N, ⊤)),
        N.presheaf.map i.op y = X.presheaf.map i.op (f ^ k) • x := hN.1
    have hNi : ∀ y : Γ(N, ⊤), N.presheaf.map i.op y = 0 →
        ∃ k : ℕ, (f ^ k : Γ(X, ⊤)) • y = 0 := hN.2
    have hnat : ∀ s : Γ(M, ⊤), φ.app (X.basicOpen f) (M.presheaf.map i.op s) =
        N.presheaf.map i.op (φ.app ⊤ s) := fun s =>
      congrArg (fun k => k s) (φ.mapPresheaf.naturality i.op)
    have hunit : ∀ k : ℕ, IsUnit (X.presheaf.map i.op (f ^ k)) := fun k => by
      rw [map_pow]
      exact (RingedSpace.isUnit_res_basicOpen X.toRingedSpace f).pow k
    have hzero : ∀ x : Γ(M, X.basicOpen f), φ.app (X.basicOpen f) x = 0 → x = 0 := by
      intro x hx
      obtain ⟨k, y, hy⟩ := hMs x
      have h1 : N.presheaf.map i.op (φ.app ⊤ y) = 0 := by
        rw [← hnat, hy, Scheme.Modules.Hom.app_smul, hx, smul_zero]
      obtain ⟨m, hm⟩ := hNi _ h1
      have h2 : (f ^ m : Γ(X, ⊤)) • y = 0 := by
        apply h.1
        rw [Scheme.Modules.Hom.app_smul, hm, map_zero]
      have h3 : X.presheaf.map i.op (f ^ m) • X.presheaf.map i.op (f ^ k) • x = 0 := by
        rw [← hy, ← Scheme.Modules.map_smul, h2, map_zero]
      exact (hunit k).smul_eq_zero.mp ((hunit m).smul_eq_zero.mp h3)
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have hxy' : φ.app (X.basicOpen f) (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      exact sub_eq_zero.mp (hzero (x - y) hxy')
    · obtain ⟨k, y, hy⟩ := hNs z
      obtain ⟨s, hs⟩ := h.2 y
      obtain ⟨v, hv⟩ := hunit k
      refine ⟨((v⁻¹ : (Γ(X, X.basicOpen f))ˣ) : Γ(X, X.basicOpen f)) •
        M.presheaf.map i.op s, ?_⟩
      rw [Scheme.Modules.Hom.app_smul, hnat, hs, hy, ← hv, smul_smul, Units.inv_mul, one_smul]
  have : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen X)
    intro f
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (φ.val.app (op (X.basicOpen f))).hom
    exact hbo f
  have : IsIso ((Scheme.Modules.toPresheaf X).map φ) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)))
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

/-- For a surjective ring map `A → B`, a `B`-linear map `t : B ⊗_A M → P` acting on pure tensors
by `t (r ⊗ s) = r • u s` is bijective once `u` is surjective and its zeros lie in
`ker(A → B) • M`: every tensor is `1 ⊗ s`, and `1 ⊗ (c • m) = (c • 1) ⊗ m = 0` for `c` in the
kernel.
Source: Atiyah and Macdonald, Introduction to Commutative Algebra (1969), Ch. 2, Ex. 2.2
(`A/𝔞 ⊗_A M ≅ M/𝔞M`), citation not checked against the text. -/
theorem tensorProduct_bijective_of_surjective_of_ker {A B M P : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M] [AddCommGroup P] [Module B P]
    (hB : Function.Surjective (algebraMap A B))
    (t : B ⊗[A] M →ₗ[B] P) (u : M → P)
    (ht : ∀ (r : B) (s : M), t (r ⊗ₜ[A] s) = r • u s)
    (hu : Function.Surjective u)
    (hker : ∀ s : M, u s = 0 → s ∈ RingHom.ker (algebraMap A B) • (⊤ : Submodule A M)) :
    Function.Bijective t := by
  have h1 : ∀ s : M, t ((1 : B) ⊗ₜ[A] s) = u s := fun s => (ht 1 s).trans (one_smul B (u s))
  have hpure : ∀ x : B ⊗[A] M, ∃ s : M, x = (1 : B) ⊗ₜ[A] s := by
    intro x
    induction x with
    | tmul r s =>
      obtain ⟨c, rfl⟩ := hB r
      refine ⟨c • s, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨s', rfl⟩ := hy
      exact ⟨s + s', (TensorProduct.tmul_add (1 : B) s s').symm⟩
  refine ⟨(injective_iff_map_eq_zero t).mpr fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨s, rfl⟩ := hpure x
    rw [h1] at hx
    refine Submodule.smul_induction_on (p := fun s => (1 : B) ⊗ₜ[A] s = 0) (hker s hx) ?_ ?_
    · intro c hc m _
      rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, RingHom.mem_ker.mp hc,
        TensorProduct.zero_tmul]
    · intro x y hx hy
      rw [TensorProduct.tmul_add, hx, hy, add_zero]
  · obtain ⟨s, rfl⟩ := hu z
    exact ⟨(1 : B) ⊗ₜ[A] s, h1 s⟩

/-- Base change of a direct image along a closed immersion `b : Y' ⟶ Y` into an affine scheme:
for a commuting square `p' ≫ b = a ≫ p` and a module `N` whose direct images are
quasi-coherent, the degree-zero base change map is invertible once the global section unit
`Γ(X, N) → Γ(X', a^* N)` is surjective and kills only `ker(Γ(Y) → Γ(Y')) • Γ(X, N)`. On global
sections the comparison is `Γ(Y') ⊗_{Γ(Y)} Γ(X, N) → Γ(X', a^* N)`, `r ⊗ s ↦ r • s|`.
Source: Stacks Project, Cohomology of Schemes, Lemma 30.5.1 (Tag 02KE) for the description of the
comparison on affine charts, and Atiyah and Macdonald, Introduction to Commutative Algebra
(1969), Ch. 2, Ex. 2.2, neither citation checked against the text. -/
theorem pushforwardBaseChangeMap_isIso_of_sectionUnit
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules) [IsAffine Y] [IsClosedImmersion b]
    (hqc : ((Scheme.Modules.pushforward p).obj N).IsQuasicoherent)
    (hqc' : ((Scheme.Modules.pushforward p').obj
      ((Scheme.Modules.pullback a).obj N)).IsQuasicoherent)
    (hsurj : Function.Surjective (sectionUnitOn a N (p ⁻¹ᵁ ⊤) (p' ⁻¹ᵁ ⊤)
      (pushforwardBaseChange_preimage_le p p' a b w ⊤ ⊤ b.preimage_top.ge)))
    (hker : ∀ s : Γ((Scheme.Modules.pushforward p).obj N, ⊤),
      sectionUnitOn a N (p ⁻¹ᵁ ⊤) (p' ⁻¹ᵁ ⊤)
        (pushforwardBaseChange_preimage_le p p' a b w ⊤ ⊤ b.preimage_top.ge) s = 0 →
        s ∈ RingHom.ker (b.appLE ⊤ ⊤ b.preimage_top.ge).hom •
          (⊤ : Submodule Γ(Y, ⊤) Γ((Scheme.Modules.pushforward p).obj N, ⊤))) :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N) := by
  have : IsAffine Y' := isAffine_of_isAffineHom b
  have := hqc
  have := hqc'
  letI : Algebra Γ(Y, ⊤) Γ(Y', ⊤) := (b.appLE ⊤ ⊤ b.preimage_top.ge).hom.toAlgebra
  have hle : b.appLE ⊤ ⊤ b.preimage_top.ge = b.appTop := Scheme.Hom.appLE_eq_app b
  have hb' : Function.Surjective (b.appLE ⊤ ⊤ b.preimage_top.ge) := by
    rw [hle]
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine b).2
  have hb : Function.Surjective (algebraMap Γ(Y, ⊤) Γ(Y', ⊤)) := hb'
  obtain ⟨e, -, he⟩ := pushforwardBaseChangeMap_affineChartTensor p p' a b w N hqc
    ⟨⊤, isAffineOpen_top Y⟩ ⟨⊤, isAffineOpen_top Y'⟩ b.preimage_top.ge
  let φ := Scheme.Modules.pushforwardBaseChangeMap p p' a b w N
  let t := (φ.val.app (op ⊤)).hom.comp e.toLinearMap
  have htb : Function.Bijective t :=
    tensorProduct_bijective_of_surjective_of_ker hb t
      (sectionUnitOn a N (p ⁻¹ᵁ ⊤) (p' ⁻¹ᵁ ⊤)
        (pushforwardBaseChange_preimage_le p p' a b w ⊤ ⊤ b.preimage_top.ge))
      he hsurj hker
  have hφ : Function.Bijective (φ.val.app (op ⊤)).hom := (e.bijective.of_comp_iff _).mp htb
  have : ((Scheme.Modules.pullback b).obj
      ((Scheme.Modules.pushforward p).obj N)).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent b _
  exact isIso_of_bijective_app_top φ hφ

#print axioms isIso_of_bijective_app_top
#print axioms tensorProduct_bijective_of_surjective_of_ker
#print axioms pushforwardBaseChangeMap_isIso_of_sectionUnit

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedRestrictionSteps
