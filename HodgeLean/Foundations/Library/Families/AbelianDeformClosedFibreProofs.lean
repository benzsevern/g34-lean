module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphismDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! # Reduction of affine-chart derivations to the closed fibre -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs

open AbelianDeformGluing AbelianDeformMorphism

universe u v

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

private theorem ideal_smul_through_residue
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (a : S) (x : I) : ρ a • x = a • x := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul, Algebra.smul_def, smul_eq_mul]
  have hker : a - algebraMap k S (ρ a) ∈ RingHom.ker ρ.toRingHom := by
    change ρ (a - algebraMap k S (ρ a)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hprod := Ideal.mul_mem_mul x.property hker
  rw [hI, Ideal.mem_bot, mul_sub, sub_eq_zero] at hprod
  simpa only [mul_comm (x : S)] using hprod.symm

private theorem exists_closedFibre_coefficient_equiv
    {k S A : Type u} [CommRing k] [CommRing S] [CommRing A]
    [Algebra k S] [Algebra S A]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥) :
    letI : Algebra S k := ρ.toRingHom.toAlgebra
    letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := A)
    ∃ e : A ⊗[S] I ≃ₗ[A] (k ⊗[S] A) ⊗[k] I,
      ∀ (a : A) (x : I), e (a ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] a) ⊗ₜ[k] x := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := A)
  letI : IsScalarTower S k I := IsScalarTower.of_algebraMap_smul (A := k)
    (ideal_smul_through_residue ρ I hI)
  let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange S k k I A
  let e := TensorProduct.comm S A I ≪≫ₗ cancel.symm.restrictScalars S ≪≫ₗ
    (TensorProduct.comm k I (k ⊗[S] A)).restrictScalars S
  have he (a : A) (x : I) : e (a ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] a) ⊗ₜ[k] x := by
    change TensorProduct.comm k I (k ⊗[S] A) (cancel.symm (x ⊗ₜ[S] a)) = _
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, TensorProduct.comm_tmul]
  refine ⟨{ e with map_smul' := ?_ }, he⟩
  intro a t
  change e (a • t) = a • e t
  induction t using TensorProduct.induction_on with
  | zero =>
    have hzero : e (0 : A ⊗[S] I) = (0 : (k ⊗[S] A) ⊗[k] I) := LinearEquiv.map_zero e
    simp only [smul_zero, hzero]
  | add t u ht hu => simp only [smul_add, LinearEquiv.map_add e, ht, hu]
  | tmul b x =>
    have hmul : a • ((1 : k) ⊗ₜ[S] b) = (1 : k) ⊗ₜ[S] (a * b) := by
      rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [TensorProduct.smul_tmul', he, he, TensorProduct.smul_tmul', hmul, smul_eq_mul]

private theorem exists_baseChange_derivation_equiv
    {S k A B M : Type u} [CommRing S] [CommRing k] [CommRing A] [CommRing B]
    [Algebra S k] [Algebra S A] [Algebra S B] [Algebra k B] [Algebra A B]
    [IsScalarTower S k B] [IsScalarTower S A B] [Algebra.IsPushout S k A B]
    [AddCommGroup M] [Module S M] [Module k M] [Module A M] [Module B M]
    [IsScalarTower S k M] [IsScalarTower S A M] [IsScalarTower S B M]
    [IsScalarTower k B M] [IsScalarTower A B M] :
    ∃ e : Derivation S A M ≃ₗ[S] Derivation k B M,
      ∀ (d : Derivation S A M) (a : A), e d (algebraMap A B a) = d a := by
  let lift : (KaehlerDifferential S A →ₗ[A] M) ≃ₗ[B]
      (B ⊗[A] KaehlerDifferential S A →ₗ[B] M) := LinearMap.liftBaseChangeEquiv B
  let cotangent := KaehlerDifferential.tensorKaehlerEquiv S k A B
  let compare := (KaehlerDifferential.linearMapEquivDerivation S A (M := M)).symm.restrictScalars S
    ≪≫ₗ lift.restrictScalars S ≪≫ₗ (LinearEquiv.congrLeft M B cotangent).restrictScalars S
    ≪≫ₗ (KaehlerDifferential.linearMapEquivDerivation k B (M := M)).restrictScalars S
  refine ⟨compare, fun d a => ?_⟩
  change d.liftKaehlerDifferential.liftBaseChange B
      (cotangent.symm (KaehlerDifferential.D k B (algebraMap A B a))) = d a
  have hD : cotangent ((1 : B) ⊗ₜ[A] KaehlerDifferential.D S A a) =
      KaehlerDifferential.D k B (algebraMap A B a) := by
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
  rw [← hD, LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_one_tmul,
    Derivation.liftKaehlerDifferential_comp_D]

private def derivationCoefficientEquiv
    {S A M N : Type u} [CommRing S] [CommRing A] [Algebra S A]
    [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    [Module A M] [Module A N] [IsScalarTower S A M] [IsScalarTower S A N]
    (c : M ≃ₗ[A] N) : Derivation S A M ≃ₗ[A] Derivation S A N :=
  { c.toLinearMap.compDer with
    invFun := c.symm.toLinearMap.compDer
    left_inv := fun d => Derivation.ext (fun a => c.symm_apply_apply (d a))
    right_inv := fun d => Derivation.ext (fun a => c.apply_symm_apply (d a)) }

private theorem exists_closedFibre_derivation_equiv
    {k S A : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra k S] [Algebra S A]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥) :
    letI : Algebra S k := ρ.toRingHom.toAlgebra
    letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := A)
    ∃ (c : A ⊗[S] I ≃ₗ[A] (k ⊗[S] A) ⊗[k] I)
      (e : Derivation S A (A ⊗[S] I) ≃ₗ[S] Derivation k (k ⊗[S] A) ((k ⊗[S] A) ⊗[k] I)),
      (∀ (a : A) (x : I), c (a ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] a) ⊗ₜ[k] x) ∧
      ∀ (d : Derivation S A (A ⊗[S] I)) (a : A), e d ((1 : k) ⊗ₜ[S] a) = c (d a) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := A)
  obtain ⟨c, hc⟩ := exists_closedFibre_coefficient_equiv (A := A) ρ I hI
  let transport := derivationCoefficientEquiv (S := S) c
  obtain ⟨baseChange, hbaseChange⟩ := exists_baseChange_derivation_equiv
    (S := S) (k := k) (A := A) (B := k ⊗[S] A) (M := (k ⊗[S] A) ⊗[k] I)
  refine ⟨c, (transport.restrictScalars S).trans baseChange, hc, fun d a => ?_⟩
  exact hbaseChange (transport d) a

private theorem exists_closedFibre_derivationAlong_equiv
    {k S A B : Type u} [CommRing k] [CommRing S] [CommRing A] [CommRing B]
    [Algebra k S] [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥) :
    letI : Algebra S k := ρ.toRingHom.toAlgebra
    let f₀ := Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom S A B)
    letI : Algebra (k ⊗[S] A) (k ⊗[S] B) := f₀.toRingHom.toAlgebra
    letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := B)
    ∃ (c : B ⊗[S] I ≃ₗ[B] (k ⊗[S] B) ⊗[k] I)
      (e : Derivation S A (B ⊗[S] I) ≃ₗ[S] Derivation k (k ⊗[S] A) ((k ⊗[S] B) ⊗[k] I)),
      (∀ (b : B) (x : I), c (b ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] b) ⊗ₜ[k] x) ∧
      ∀ (d : Derivation S A (B ⊗[S] I)) (a : A), e d ((1 : k) ⊗ₜ[S] a) = c (d a) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  let f₀ := Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom S A B)
  letI : Algebra (k ⊗[S] A) (k ⊗[S] B) := f₀.toRingHom.toAlgebra
  letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := A)
  letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := B)
  letI : Algebra A (k ⊗[S] B) := ((algebraMap B (k ⊗[S] B)).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B (k ⊗[S] B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower S A (k ⊗[S] B) := IsScalarTower.to₁₂₄ S A B (k ⊗[S] B)
  letI : IsScalarTower k (k ⊗[S] A) (k ⊗[S] B) :=
    IsScalarTower.of_algebraMap_eq fun r => (f₀.commutes r).symm
  letI : IsScalarTower S (k ⊗[S] A) (k ⊗[S] B) := IsScalarTower.to₁₃₄ S k (k ⊗[S] A) (k ⊗[S] B)
  letI : IsScalarTower A (k ⊗[S] A) (k ⊗[S] B) := IsScalarTower.of_algebraMap_eq fun a => by
    change ((1 : k) ⊗ₜ[S] algebraMap A B a) = f₀ ((1 : k) ⊗ₜ[S] a)
    simp only [f₀, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  obtain ⟨c, hc⟩ := exists_closedFibre_coefficient_equiv (A := B) ρ I hI
  let transport := derivationCoefficientEquiv (S := S) (c.restrictScalars A)
  obtain ⟨baseChange, hbaseChange⟩ := exists_baseChange_derivation_equiv
    (S := S) (k := k) (A := A) (B := k ⊗[S] A) (M := (k ⊗[S] B) ⊗[k] I)
  refine ⟨c, (transport.restrictScalars S).trans baseChange, hc, fun d a => ?_⟩
  exact hbaseChange (transport d) a

private theorem closedFibre_coefficient_natural
    {k S A B I : Type u} [CommRing k] [CommRing S] [CommRing A] [CommRing B]
    [Algebra S k] [Algebra S A] [Algebra S B]
    [AddCommGroup I] [Module S I] [Module k I] [IsScalarTower S k I]
    (f : A →ₗ[S] B)
    (cA : A ⊗[S] I ≃ₗ[S] (k ⊗[S] A) ⊗[k] I)
    (cB : B ⊗[S] I ≃ₗ[S] (k ⊗[S] B) ⊗[k] I)
    (hA : ∀ a x, cA (a ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] a) ⊗ₜ[k] x)
    (hB : ∀ b x, cB (b ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] b) ⊗ₜ[k] x)
    (t : A ⊗[S] I) :
    cB (TensorProduct.map f LinearMap.id t) =
      TensorProduct.map (TensorProduct.AlgebraTensorModule.map (LinearMap.id : k →ₗ[k] k) f)
        LinearMap.id (cA t) := by
  let f₀ : k ⊗[S] A →ₗ[k] k ⊗[S] B :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : k →ₗ[k] k) f
  have h : cB.toLinearMap ∘ₗ TensorProduct.map f LinearMap.id =
      (TensorProduct.map f₀ (LinearMap.id : I →ₗ[k] I)).restrictScalars S ∘ₗ cA.toLinearMap := by
    apply TensorProduct.ext'
    intro a x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
      TensorProduct.map_tmul, LinearMap.id_coe, id_eq, hA, hB, f₀,
      TensorProduct.AlgebraTensorModule.map_tmul]
  exact LinearMap.congr_fun h t

private theorem closedFibre_includeRight_surjective
    {k S A : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra k S] [Algebra S A]
    (ρ : S →ₐ[k] k) :
    letI : Algebra S k := ρ.toRingHom.toAlgebra
    Function.Surjective (fun a : A => (1 : k) ⊗ₜ[S] a) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero A (1 : k)⟩
  | tmul r a =>
    refine ⟨algebraMap k S r • a, ?_⟩
    have hρ : algebraMap S k (algebraMap k S r) = r := ρ.commutes r
    change (1 : k) ⊗ₜ[S] (algebraMap k S r • a) = r ⊗ₜ[S] a
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, hρ, mul_one]
  | add t u ht hu =>
    obtain ⟨a, ha⟩ := ht
    obtain ⟨b, hb⟩ := hu
    refine ⟨a + b, ?_⟩
    change (1 : k) ⊗ₜ[S] a = t at ha
    change (1 : k) ⊗ₜ[S] b = u at hb
    change (1 : k) ⊗ₜ[S] (a + b) = t + u
    rw [TensorProduct.tmul_add, ha, hb]

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

private noncomputable def derivationsAlongAtEquiv
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of S)} {q : Y ⟶ Spec (CommRingCat.of S)}
    (m : X ⟶ Y) (hm : m ≫ q = p) {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V)
    (I : Type u) [AddCommGroup I] [Module S I] :
    letI := sectionAlg p W
    letI := sectionAlg q V
    letI : Algebra Γ(Y, V) Γ(X, W) := (pullSections m hm h).toRingHom.toAlgebra
    ↥(derivationsAlongAt (p := p) (q := q) m I h) ≃ₗ[S] Derivation S Γ(Y, V) (Γ(X, W) ⊗[S] I) := by
  letI := sectionAlg p W
  letI := sectionAlg q V
  let f := pullSections m hm h
  letI : Algebra Γ(Y, V) Γ(X, W) := f.toRingHom.toAlgebra
  letI : IsScalarTower S Γ(Y, V) Γ(X, W) := IsScalarTower.of_algebraMap_eq fun s => (f.commutes s).symm
  exact
    { toFun := fun d => Derivation.mk' d.val d.property
      invFun := fun d => ⟨d.toLinearMap, fun a b => d.leibniz a b⟩
      left_inv := fun d => Subtype.ext rfl
      right_inv := fun d => Derivation.ext fun _ => rfl
      map_add' := fun d e => Derivation.ext fun _ => rfl
      map_smul' := fun s d => Derivation.ext fun _ => rfl }

private theorem exists_closedFibre_derivationsAlongAt_equiv
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of S)} {q : Y ⟶ Spec (CommRingCat.of S)}
    (m : X ⟶ Y) (hm : m ≫ q = p) {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V)
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥) :
    letI := sectionAlg p W
    letI := sectionAlg q V
    letI : Algebra S k := ρ.toRingHom.toAlgebra
    let f₀ := Algebra.TensorProduct.map (AlgHom.id k k) (pullSections m hm h)
    letI : Algebra (k ⊗[S] Γ(Y, V)) (k ⊗[S] Γ(X, W)) := f₀.toRingHom.toAlgebra
    letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := Γ(X, W))
    ∃ (c : Γ(X, W) ⊗[S] I ≃ₗ[Γ(X, W)] (k ⊗[S] Γ(X, W)) ⊗[k] I)
      (e : ↥(derivationsAlongAt (p := p) (q := q) m I h) ≃ₗ[S]
        Derivation k (k ⊗[S] Γ(Y, V)) ((k ⊗[S] Γ(X, W)) ⊗[k] I)),
      (∀ (b : Γ(X, W)) (x : I), c (b ⊗ₜ[S] x) = ((1 : k) ⊗ₜ[S] b) ⊗ₜ[k] x) ∧
      ∀ (d : derivationsAlongAt (p := p) (q := q) m I h) (a : Γ(Y, V)),
        e d ((1 : k) ⊗ₜ[S] a) = c (d.val a) := by
  letI := sectionAlg p W
  letI := sectionAlg q V
  let f := pullSections m hm h
  letI : Algebra Γ(Y, V) Γ(X, W) := f.toRingHom.toAlgebra
  letI : IsScalarTower S Γ(Y, V) Γ(X, W) := IsScalarTower.of_algebraMap_eq fun s => (f.commutes s).symm
  obtain ⟨c, e, hc, he⟩ := exists_closedFibre_derivationAlong_equiv (A := Γ(Y, V)) (B := Γ(X, W)) ρ I hI
  let dEquiv := derivationsAlongAtEquiv m hm h I
  refine ⟨c, dEquiv.trans e, hc, fun d a => ?_⟩
  exact he (dEquiv d) a

theorem pullback_affine_sections_equiv
    {S k : Type u} [CommRing S] [CommRing k] [Algebra S k] {X Y : Scheme.{u}}
    (gY : Y ⟶ Spec (CommRingCat.of S)) (gX : X ⟶ Spec (CommRingCat.of k)) (φ : X ⟶ Y)
    (hφ : IsPullback φ gX gY (σ[algebraMap S k])) (U : Y.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (φ ⁻¹ᵁ U) ∧
      letI := sectionAlg gY U
      letI := sectionAlg gX (φ ⁻¹ᵁ U)
      ∃ e : k ⊗[S] Γ(Y, U) ≃ₐ[k] Γ(X, φ ⁻¹ᵁ U),
        ∀ a : Γ(Y, U), e ((1 : k) ⊗ₜ[S] a) = (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom a := by
  let V := φ ⁻¹ᵁ U
  letI := sectionAlg gY U
  letI := sectionAlg gX V
  letI : Algebra Γ(Y, U) Γ(X, V) := (φ.appLE U V le_rfl).hom.toAlgebra
  letI sourceAlgebra : Algebra S Γ(X, V) :=
    ((algebraMap Γ(Y, U) Γ(X, V)).comp (algebraMap S Γ(Y, U))).toAlgebra
  letI sourceTower : IsScalarTower S Γ(Y, U) Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
  have htop : (σ[algebraMap S k]).appTop ≫ gX.appLE ⊤ V le_top =
      (φ ≫ gY).appLE ⊤ V le_top := by
    change (σ[algebraMap S k]).appTop ≫ (gX.appTop ≫ X.presheaf.map (homOfLE le_top).op) =
      (φ ≫ gY).appTop ≫ X.presheaf.map (homOfLE le_top).op
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, ← hφ.w]
  have happ : gY.appLE ⊤ U le_top ≫ φ.appLE U V le_rfl = (φ ≫ gY).appLE ⊤ V le_top :=
    Scheme.Hom.appLE_comp_appLE φ gY ⊤ U V le_top le_rfl
  have hscalar : CommRingCat.ofHom (algebraMap S k) ≫
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ gX.appLE ⊤ V le_top) =
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ gY.appLE ⊤ U le_top) ≫ φ.appLE U V le_rfl := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, Category.assoc, htop, happ]
  letI fibreTower : IsScalarTower S k Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq fun s => (congrArg (fun f => f.hom s) hscalar).symm
  obtain ⟨hV, hpush⟩ := Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback gY gX φ hφ U hU
  letI : Algebra.IsPushout S k Γ(Y, U) Γ(X, V) := @hpush sourceAlgebra fibreTower sourceTower
  refine ⟨hV, Algebra.IsPushout.equiv S k Γ(Y, U) Γ(X, V), fun a => ?_⟩
  change Algebra.IsPushout.equiv S k Γ(Y, U) Γ(X, V) ((1 : k) ⊗ₜ[S] a) = algebraMap Γ(Y, U) Γ(X, V) a
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]

theorem closedFibre_appLE_surjective
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] {X Y : Scheme.{u}}
    (gY : Y ⟶ Spec (CommRingCat.of S)) (gX : X ⟶ Spec (CommRingCat.of k))
    (φ : X ⟶ Y) (ρ : S →ₐ[k] k)
    (hφ : IsPullback φ gX gY (σ[(ρ : S →+* k)])) (U : Y.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  letI := sectionAlg gY U
  letI := sectionAlg gX (φ ⁻¹ᵁ U)
  obtain ⟨_, e, he⟩ := pullback_affine_sections_equiv gY gX φ hφ U hU
  intro x
  obtain ⟨t, rfl⟩ := e.surjective x
  obtain ⟨a, rfl⟩ := closedFibre_includeRight_surjective (A := Γ(Y, U)) ρ t
  exact ⟨a, (he a).symm⟩

private theorem closedFibre_pullSections_appLE
    {k S : Type u} [CommRing k] [CommRing S]
    {X Y X₀ Y₀ : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {q : Y ⟶ Spec (CommRingCat.of S)} {p₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {q₀ : Y₀ ⟶ Spec (CommRingCat.of k)}
    (m : X ⟶ Y) (m₀ : X₀ ⟶ Y₀) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (hm : m ≫ q = p) (hm₀ : m₀ ≫ q₀ = p₀) (hw : m₀ ≫ ψ = φ ≫ m)
    {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V)
    (h₀ : φ ⁻¹ᵁ W ≤ m₀ ⁻¹ᵁ (ψ ⁻¹ᵁ V)) (a : Γ(Y, V)) :
    (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom (pullSections m hm h a) =
      pullSections m₀ hm₀ h₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) := by
  have happ : m.appLE V W h ≫ φ.appLE W (φ ⁻¹ᵁ W) le_rfl =
      ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl ≫ m₀.appLE (ψ ⁻¹ᵁ V) (φ ⁻¹ᵁ W) h₀ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    have appEq (g g' : X₀ ⟶ Y) (hg : g = g')
        (e : φ ⁻¹ᵁ W ≤ g ⁻¹ᵁ V) (e' : φ ⁻¹ᵁ W ≤ g' ⁻¹ᵁ V) :
        g.appLE V (φ ⁻¹ᵁ W) e = g'.appLE V (φ ⁻¹ᵁ W) e' := by
      subst g'
      rfl
    exact appEq _ _ hw.symm _ _
  exact congrArg (fun f => f.hom a) happ

private theorem closedFibre_sections_natural
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X Y X₀ Y₀ : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {q : Y ⟶ Spec (CommRingCat.of S)} {p₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {q₀ : Y₀ ⟶ Spec (CommRingCat.of k)}
    (m : X ⟶ Y) (m₀ : X₀ ⟶ Y₀) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (hm : m ≫ q = p) (hm₀ : m₀ ≫ q₀ = p₀) (hw : m₀ ≫ ψ = φ ≫ m)
    {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V)
    (h₀ : φ ⁻¹ᵁ W ≤ m₀ ⁻¹ᵁ (ψ ⁻¹ᵁ V)) (ρ : S →ₐ[k] k) :
    letI : Algebra S k := ρ.toRingHom.toAlgebra
    letI := sectionAlg p W
    letI := sectionAlg q V
    letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
    letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
    ∀ (eW : k ⊗[S] Γ(X, W) ≃ₐ[k] Γ(X₀, φ ⁻¹ᵁ W))
      (eV : k ⊗[S] Γ(Y, V) ≃ₐ[k] Γ(Y₀, ψ ⁻¹ᵁ V)),
      (∀ a : Γ(X, W), eW ((1 : k) ⊗ₜ[S] a) = (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom a) →
      (∀ a : Γ(Y, V), eV ((1 : k) ⊗ₜ[S] a) = (ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) →
      ∀ t, eW (Algebra.TensorProduct.map (AlgHom.id k k) (pullSections m hm h) t) =
        pullSections m₀ hm₀ h₀ (eV t) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  letI := sectionAlg p W
  letI := sectionAlg q V
  letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
  letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
  intro eW eV heW heV t
  obtain ⟨a, rfl⟩ := closedFibre_includeRight_surjective (A := Γ(Y, V)) ρ t
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, heW, heV]
  exact closedFibre_pullSections_appLE m m₀ φ ψ hm hm₀ hw h h₀ a

private theorem exists_transportTensorDerivation
    {k B A B₀ A₀ I : Type u} [CommRing k] [CommRing B] [CommRing A]
    [CommRing B₀] [CommRing A₀] [Algebra k B] [Algebra k A] [Algebra k B₀] [Algebra k A₀]
    [AddCommGroup I] [Module k I]
    (f : B →ₐ[k] A) (f₀ : B₀ →ₐ[k] A₀) (eB : B ≃ₐ[k] B₀) (eA : A ≃ₐ[k] A₀)
    (he : ∀ b, eA (f b) = f₀ (eB b)) :
    letI : Algebra B A := f.toRingHom.toAlgebra
    letI : Algebra B₀ A₀ := f₀.toRingHom.toAlgebra
    ∀ d : Derivation k B (A ⊗[k] I),
      ∃ d₀ : Derivation k B₀ (A₀ ⊗[k] I),
        ∀ b, d₀ (eB b) = TensorProduct.congr eA.toLinearEquiv (LinearEquiv.refl k I) (d b) := by
  letI : Algebra B A := f.toRingHom.toAlgebra
  letI : Algebra B₀ A₀ := f₀.toRingHom.toAlgebra
  let c := TensorProduct.congr eA.toLinearEquiv (LinearEquiv.refl k I)
  intro d
  have hsmul (b : B) (t : A ⊗[k] I) : c (b • t) = eB b • c t := by
    change c (f b • t) = f₀ (eB b) • c t
    induction t using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add t u ht hu => simp only [smul_add, map_add, ht, hu]
    | tmul a i =>
      simp only [c, TensorProduct.smul_tmul', TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply,
        LinearEquiv.refl_apply, smul_eq_mul, map_mul, he]
  let l := c.toLinearMap ∘ₗ d.toLinearMap ∘ₗ eB.symm.toLinearEquiv.toLinearMap
  have hl (b : B) : l (eB b) = c (d b) := by
    change c (d (eB.symm (eB b))) = c (d b)
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨Derivation.mk' l ?_, hl⟩
  intro a b
  obtain ⟨x, rfl⟩ := eB.surjective a
  obtain ⟨y, rfl⟩ := eB.surjective b
  rw [← map_mul, hl, hl, hl, d.leibniz, map_add, hsmul, hsmul]

theorem exists_closedFibre_derivation_on_sections
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X X₀ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (p₀ : X₀ ⟶ Spec (CommRingCat.of k)) (φ : X₀ ⟶ X)
    {U : X.Opens} (hU : IsAffineOpen U) (ρ : S →ₐ[k] k)
    (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ p₀ p (σ[(ρ : S →+* k)])) :
    letI := sectionAlg p U
    letI := sectionAlg p₀ (φ ⁻¹ᵁ U)
    ∃ c : (Γ(X, U) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ U) ⊗[k] I),
      (∀ a x, c (a ⊗ₜ[S] x) = (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom a ⊗ₜ[k] x) ∧
      ∀ d : derivationsAt p I U,
        ∃ d₀ : Derivation k Γ(X₀, φ ⁻¹ᵁ U) (Γ(X₀, φ ⁻¹ᵁ U) ⊗[k] I),
          ∀ a, d₀ ((φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom a) = c (d a) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  letI := sectionAlg p U
  letI := sectionAlg p₀ (φ ⁻¹ᵁ U)
  letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := Γ(X, U))
  obtain ⟨_, eU, heU⟩ := pullback_affine_sections_equiv p p₀ φ hφ U hU
  obtain ⟨c, e, hc, he⟩ := exists_closedFibre_derivation_equiv (A := Γ(X, U)) ρ I hI
  let c₀ := TensorProduct.congr eU.toLinearEquiv (LinearEquiv.refl k I)
  refine ⟨c.toAddEquiv.trans c₀.toAddEquiv, ?_, fun d => ?_⟩
  · intro a i
    change c₀ (c (a ⊗ₜ[S] i)) = _
    rw [hc, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply, heU]
  · have commute (b : k ⊗[S] Γ(X, U)) :
        eU ((AlgHom.id k (k ⊗[S] Γ(X, U))) b) =
          (AlgHom.id k Γ(X₀, φ ⁻¹ᵁ U)) (eU b) := rfl
    obtain ⟨d₀, hd₀⟩ := exists_transportTensorDerivation (AlgHom.id k (k ⊗[S] Γ(X, U)))
      (AlgHom.id k Γ(X₀, φ ⁻¹ᵁ U)) eU eU commute (e d)
    refine ⟨d₀, fun a => ?_⟩
    change d₀ ((φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom a) = c₀ (c (d a))
    rw [← heU, hd₀]
    exact congrArg (fun t => c₀ t) (he d a)

/-- Descend derivations on an affine source and target pair to their closed fibres.
The coefficient equivalence is normalized on elementary tensors, and the
descended derivation agrees on restrictions of sections from the target. -/
theorem exists_closedFibre_derivations_on_sections
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X Y X₀ Y₀ : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {q : Y ⟶ Spec (CommRingCat.of S)} {p₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {q₀ : Y₀ ⟶ Spec (CommRingCat.of k)}
    (m : X ⟶ Y) (m₀ : X₀ ⟶ Y₀) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (hm : m ≫ q = p) (hm₀ : m₀ ≫ q₀ = p₀) (hw : m₀ ≫ ψ = φ ≫ m)
    {W : X.Opens} {V : Y.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (h : W ≤ m ⁻¹ᵁ V) (h₀ : φ ⁻¹ᵁ W ≤ m₀ ⁻¹ᵁ (ψ ⁻¹ᵁ V))
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ p₀ p (σ[(ρ : S →+* k)]))
    (hψ : IsPullback ψ q₀ q (σ[(ρ : S →+* k)])) :
    letI := sectionAlg p W
    letI := sectionAlg q V
    letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
    letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
    letI : Algebra Γ(Y₀, ψ ⁻¹ᵁ V) Γ(X₀, φ ⁻¹ᵁ W) := (pullSections m₀ hm₀ h₀).toRingHom.toAlgebra
    ∃ c : (Γ(X, W) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I),
      (∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom a ⊗ₜ[k] i) ∧
      ∀ d : derivationsAlongAt (p := p) (q := q) m I h,
        ∃ d₀ : Derivation k Γ(Y₀, ψ ⁻¹ᵁ V) (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I),
          ∀ a : Γ(Y, V), d₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) = c (d.val a) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  letI := sectionAlg p W
  letI := sectionAlg q V
  letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
  letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
  letI := Algebra.TensorProduct.rightAlgebra (R := S) (A := k) (B := Γ(X, W))
  let f := Algebra.TensorProduct.map (AlgHom.id k k) (pullSections m hm h)
  let f₀ := pullSections m₀ hm₀ h₀
  obtain ⟨_, eW, heW⟩ := pullback_affine_sections_equiv p p₀ φ hφ W hW
  obtain ⟨_, eV, heV⟩ := pullback_affine_sections_equiv q q₀ ψ hψ V hV
  obtain ⟨c, e, hc, he⟩ := exists_closedFibre_derivationsAlongAt_equiv m hm h ρ I hI
  let c₀ := TensorProduct.congr eW.toLinearEquiv (LinearEquiv.refl k I)
  refine ⟨c.toAddEquiv.trans c₀.toAddEquiv, ?_, fun d => ?_⟩
  · intro a i
    change c₀ (c (a ⊗ₜ[S] i)) = _
    rw [hc, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply, heW]
  · have hcomm := closedFibre_sections_natural m m₀ φ ψ hm hm₀ hw h h₀ ρ eW eV heW heV
    obtain ⟨d₀, hd₀⟩ := exists_transportTensorDerivation f f₀ eV eW hcomm (e d)
    refine ⟨d₀, fun a => ?_⟩
    change d₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) = c₀ (c (d.val a))
    rw [← heV, hd₀, he]

#print axioms closedFibre_sections_natural
#print axioms closedFibre_appLE_surjective
#print axioms closedFibre_pullSections_appLE
#print axioms exists_transportTensorDerivation
#print axioms exists_closedFibre_derivation_on_sections
#print axioms exists_closedFibre_derivations_on_sections

theorem closedFibre_source_precomp
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X Y X₀ Y₀ : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {q : Y ⟶ Spec (CommRingCat.of S)} {p₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {q₀ : Y₀ ⟶ Spec (CommRingCat.of k)}
    (m : X ⟶ Y) (m₀ : X₀ ⟶ Y₀) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (hm : m ≫ q = p) (hm₀ : m₀ ≫ q₀ = p₀) (hw : m₀ ≫ ψ = φ ≫ m)
    {W : X.Opens} {V : Y.Opens} (hV : IsAffineOpen V)
    (h : W ≤ m ⁻¹ᵁ V) (h₀ : φ ⁻¹ᵁ W ≤ m₀ ⁻¹ᵁ (ψ ⁻¹ᵁ V))
    (ρ : S →ₐ[k] k) (I : Ideal S) (hψ : IsPullback ψ q₀ q (σ[(ρ : S →+* k)])) :
    letI := sectionAlg p W
    letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
    letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
    letI : Algebra Γ(Y₀, ψ ⁻¹ᵁ V) Γ(X₀, φ ⁻¹ᵁ W) := (pullSections m₀ hm₀ h₀).toRingHom.toAlgebra
    ∀ (d : derivationsAt p I W) (e : derivationsAlongAt (p := p) (q := q) m I h)
      (d₀ : Derivation k Γ(X₀, φ ⁻¹ᵁ W) (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I))
      (e₀ : Derivation k Γ(Y₀, ψ ⁻¹ᵁ V) (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I))
      (c₁ c₂ : (Γ(X, W) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I)),
      (∀ a i, c₁ (a ⊗ₜ[S] i) = c₂ (a ⊗ₜ[S] i)) →
      (∀ a, e.val a = d (pullSections m hm h a)) →
      (∀ a, d₀ ((φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom a) = c₁ (d a)) →
      (∀ a, e₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) = c₂ (e.val a)) →
      ∀ a, d₀ (pullSections m₀ hm₀ h₀ a) = e₀ a := by
  letI := sectionAlg p W
  letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
  letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
  letI : Algebra Γ(Y₀, ψ ⁻¹ᵁ V) Γ(X₀, φ ⁻¹ᵁ W) := (pullSections m₀ hm₀ h₀).toRingHom.toAlgebra
  intro d e d₀ e₀ c₁ c₂ htmul he hd₀ he₀ a
  have hcoef (t : Γ(X, W) ⊗[S] I) : c₁ t = c₂ t := by
    induction t using TensorProduct.induction_on with
    | zero => exact c₁.map_zero.trans c₂.map_zero.symm
    | add x y hx hy => rw [c₁.map_add, c₂.map_add, hx, hy]
    | tmul x i => exact htmul x i
  obtain ⟨b, rfl⟩ := closedFibre_appLE_surjective q q₀ ψ ρ hψ V hV a
  let b' := pullSections m hm h b
  calc
    d₀ (pullSections m₀ hm₀ h₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom b)) =
        d₀ ((φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom b') :=
      congrArg (fun t => d₀ t) (closedFibre_pullSections_appLE m m₀ φ ψ hm hm₀ hw h h₀ b).symm
    _ = c₁ (d b') := hd₀ b'
    _ = c₂ (d b') := hcoef (d b')
    _ = c₂ (e.val b) := congrArg (fun t => c₂ t) (he b).symm
    _ = e₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom b) := (he₀ b).symm

#print axioms closedFibre_source_precomp

theorem closedFibre_target_postcomp
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X Y X₀ Y₀ : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {q : Y ⟶ Spec (CommRingCat.of S)} {p₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {q₀ : Y₀ ⟶ Spec (CommRingCat.of k)}
    (m : X ⟶ Y) (m₀ : X₀ ⟶ Y₀) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (hm : m ≫ q = p) (hm₀ : m₀ ≫ q₀ = p₀) (hw : m₀ ≫ ψ = φ ≫ m)
    {W : X.Opens} {V : Y.Opens} (hV : IsAffineOpen V)
    (h : W ≤ m ⁻¹ᵁ V) (h₀ : φ ⁻¹ᵁ W ≤ m₀ ⁻¹ᵁ (ψ ⁻¹ᵁ V))
    (ρ : S →ₐ[k] k) (I : Ideal S) (hψ : IsPullback ψ q₀ q (σ[(ρ : S →+* k)])) :
    letI := sectionAlg p W
    letI := sectionAlg q V
    letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
    letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
    letI : Algebra Γ(Y₀, ψ ⁻¹ᵁ V) Γ(X₀, φ ⁻¹ᵁ W) := (pullSections m₀ hm₀ h₀).toRingHom.toAlgebra
    ∀ (d : derivationsAt q I V) (e : derivationsAlongAt (p := p) (q := q) m I h)
      (d₀ : Derivation k Γ(Y₀, ψ ⁻¹ᵁ V) (Γ(Y₀, ψ ⁻¹ᵁ V) ⊗[k] I))
      (e₀ : Derivation k Γ(Y₀, ψ ⁻¹ᵁ V) (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I))
      (cV : (Γ(Y, V) ⊗[S] I) ≃+ (Γ(Y₀, ψ ⁻¹ᵁ V) ⊗[k] I))
      (cW : (Γ(X, W) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I)),
      (∀ a i, cV (a ⊗ₜ[S] i) = (ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a i, cW (a ⊗ₜ[S] i) = (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a, e.val a = TensorProduct.map (pullSections m hm h).toLinearMap LinearMap.id (d a)) →
      (∀ a, d₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) = cV (d a)) →
      (∀ a, e₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) = cW (e.val a)) →
      ∀ a, e₀ a = TensorProduct.map (pullSections m₀ hm₀ h₀).toLinearMap LinearMap.id (d₀ a) := by
  letI := sectionAlg p W
  letI := sectionAlg q V
  letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
  letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
  letI : Algebra Γ(Y₀, ψ ⁻¹ᵁ V) Γ(X₀, φ ⁻¹ᵁ W) := (pullSections m₀ hm₀ h₀).toRingHom.toAlgebra
  intro d e d₀ e₀ cV cW hVtmul hWtmul he hd₀ he₀ a
  let l := TensorProduct.map (pullSections m hm h).toLinearMap (LinearMap.id : I →ₗ[S] I)
  let l₀ := TensorProduct.map (pullSections m₀ hm₀ h₀).toLinearMap (LinearMap.id : I →ₗ[k] I)
  have hcoef (t : Γ(Y, V) ⊗[S] I) : cW (l t) = l₀ (cV t) := by
    induction t using TensorProduct.induction_on with
    | zero => rw [l.map_zero, cW.map_zero, cV.map_zero, l₀.map_zero]
    | add x y hx hy => rw [l.map_add, cW.map_add, cV.map_add, l₀.map_add, hx, hy]
    | tmul x i =>
      simp only [l, l₀, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, hWtmul, hVtmul]
      exact congrArg (fun b => b ⊗ₜ[k] i) (closedFibre_pullSections_appLE m m₀ φ ψ hm hm₀ hw h h₀ x)
  obtain ⟨b, rfl⟩ := closedFibre_appLE_surjective q q₀ ψ ρ hψ V hV a
  change e₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom b) = l₀ (d₀ ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom b))
  rw [he₀, hd₀, he b]
  exact hcoef (d b)

#print axioms closedFibre_target_postcomp

theorem pullSections_identity
    {S : Type u} [CommRing S] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) {U V : X.Opens} (h : V ≤ U)
    (h' : V ≤ (𝟙 X) ⁻¹ᵁ U) :
    letI := sectionAlg p U
    letI := sectionAlg p V
    pullSections (𝟙 X) (Category.id_comp p) h' =
      Scheme.TwoAffineOpenCover.restrictAlgHom p h := by
  letI := sectionAlg p U
  letI := sectionAlg p V
  have happ : (𝟙 X : X ⟶ X).appLE U V h' = X.presheaf.map (homOfLE h).op := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    erw [Category.id_comp]
    rfl
  exact AlgHom.ext fun a => congrArg (fun f => f.hom a) happ

theorem appLE_restrict
    {X Y : Scheme.{u}} (m : X ⟶ Y)
    {W W' : X.Opens} {V V' : Y.Opens} (s : W' ≤ W) (t : V' ≤ V)
    (h : W ≤ m ⁻¹ᵁ V) (h' : W' ≤ m ⁻¹ᵁ V') :
    m.appLE V W h ≫ X.presheaf.map (homOfLE s).op =
      Y.presheaf.map (homOfLE t).op ≫ m.appLE V' W' h' := by
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

private theorem closedFibre_restrict_values
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X Y X₀ Y₀ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (q : Y ⟶ Spec (CommRingCat.of S)) (p₀ : X₀ ⟶ Spec (CommRingCat.of k))
    (q₀ : Y₀ ⟶ Spec (CommRingCat.of k)) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (ρ : S →ₐ[k] k) (I : Ideal S) (hψ : IsPullback ψ q₀ q (σ[(ρ : S →+* k)]))
    {W W' : X.Opens} {V V' : Y.Opens} (hV : IsAffineOpen V) (s : W' ≤ W) (t : V' ≤ V) :
    letI := sectionAlg p W
    letI := sectionAlg p W'
    letI := sectionAlg q V
    letI := sectionAlg q V'
    letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
    letI := sectionAlg p₀ (φ ⁻¹ᵁ W')
    letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
    letI := sectionAlg q₀ (ψ ⁻¹ᵁ V')
    ∀ (d : Γ(Y, V) → Γ(X, W) ⊗[S] I) (d' : Γ(Y, V') → Γ(X, W') ⊗[S] I)
      (v : Γ(Y₀, ψ ⁻¹ᵁ V) → Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I)
      (v' : Γ(Y₀, ψ ⁻¹ᵁ V') → Γ(X₀, φ ⁻¹ᵁ W') ⊗[k] I)
      (c : (Γ(X, W) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ W) ⊗[k] I))
      (c' : (Γ(X, W') ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ W') ⊗[k] I)),
      (∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a i, c' (a ⊗ₜ[S] i) = (φ.appLE W' (φ ⁻¹ᵁ W') le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a, v ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom a) = c (d a)) →
      (∀ a, v' ((ψ.appLE V' (ψ ⁻¹ᵁ V') le_rfl).hom a) = c' (d' a)) →
      (∀ a, restrictIdealCoefficient p I s (d a) =
        d' (Scheme.TwoAffineOpenCover.restrictAlgHom q t a)) →
      ∀ a, TensorProduct.map
          (Scheme.TwoAffineOpenCover.restrictAlgHom p₀ (φ.preimage_mono s)).toLinearMap
          (LinearMap.id : I →ₗ[k] I) (v a) =
        v' (Scheme.TwoAffineOpenCover.restrictAlgHom q₀ (ψ.preimage_mono t) a) := by
  letI := sectionAlg p W
  letI := sectionAlg p W'
  letI := sectionAlg q V
  letI := sectionAlg q V'
  letI := sectionAlg p₀ (φ ⁻¹ᵁ W)
  letI := sectionAlg p₀ (φ ⁻¹ᵁ W')
  letI := sectionAlg q₀ (ψ ⁻¹ᵁ V)
  letI := sectionAlg q₀ (ψ ⁻¹ᵁ V')
  intro d d' v v' c c' hc hc' hv hv' hd a
  let l := restrictIdealCoefficient p I s
  let l₀ := TensorProduct.map
    (Scheme.TwoAffineOpenCover.restrictAlgHom p₀ (φ.preimage_mono s)).toLinearMap
    (LinearMap.id : I →ₗ[k] I)
  have hcoef (z : Γ(X, W) ⊗[S] I) : l₀ (c z) = c' (l z) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [c.map_zero, l₀.map_zero, l.map_zero, c'.map_zero]
    | add x y hx hy => rw [c.map_add, l₀.map_add, l.map_add, c'.map_add, hx, hy]
    | tmul x i =>
      simp only [l₀, l, restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, hc, hc']
      exact congrArg (fun f => f.hom x ⊗ₜ[k] i)
        (appLE_restrict φ (φ.preimage_mono s) s le_rfl le_rfl)
  obtain ⟨b, rfl⟩ := closedFibre_appLE_surjective q q₀ ψ ρ hψ V hV a
  have hsections :
      Scheme.TwoAffineOpenCover.restrictAlgHom q₀ (ψ.preimage_mono t)
          ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom b) =
        (ψ.appLE V' (ψ ⁻¹ᵁ V') le_rfl).hom
          (Scheme.TwoAffineOpenCover.restrictAlgHom q t b) :=
    congrArg (fun f => f.hom b) (appLE_restrict ψ (ψ.preimage_mono t) t le_rfl le_rfl)
  change l₀ (v ((ψ.appLE V (ψ ⁻¹ᵁ V) le_rfl).hom b)) = _
  rw [hv, hcoef, hsections, hv']
  exact congrArg c' (hd b)

theorem closedFibre_derivation_restrict
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X X₀ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (p₀ : X₀ ⟶ Spec (CommRingCat.of k)) (φ : X₀ ⟶ X)
    (ρ : S →ₐ[k] k) (I : Ideal S) (hφ : IsPullback φ p₀ p (σ[(ρ : S →+* k)]))
    {U V : X.Opens} (hU : IsAffineOpen U) (h : V ≤ U) :
    letI := sectionAlg p U
    letI := sectionAlg p V
    letI := sectionAlg p₀ (φ ⁻¹ᵁ U)
    letI := sectionAlg p₀ (φ ⁻¹ᵁ V)
    ∀ (dU : derivationsAt p I U) (dV : derivationsAt p I V)
      (vU : Derivation k Γ(X₀, φ ⁻¹ᵁ U) (Γ(X₀, φ ⁻¹ᵁ U) ⊗[k] I))
      (vV : Derivation k Γ(X₀, φ ⁻¹ᵁ V) (Γ(X₀, φ ⁻¹ᵁ V) ⊗[k] I))
      (cU : (Γ(X, U) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ U) ⊗[k] I))
      (cV : (Γ(X, V) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ V) ⊗[k] I)),
      (∀ a i, cU (a ⊗ₜ[S] i) = (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a i, cV (a ⊗ₜ[S] i) = (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a, vU ((φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom a) = cU (dU a)) →
      (∀ a, vV ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a) = cV (dV a)) →
      (∀ a, restrictIdealCoefficient p I h (dU a) =
        dV (Scheme.TwoAffineOpenCover.restrictAlgHom p h a)) →
      ∀ a, TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom p₀ (φ.preimage_mono h)).toLinearMap
          (LinearMap.id : I →ₗ[k] I) (vU a) =
        vV (Scheme.TwoAffineOpenCover.restrictAlgHom p₀ (φ.preimage_mono h) a) := by
  letI := sectionAlg p U
  letI := sectionAlg p V
  letI := sectionAlg p₀ (φ ⁻¹ᵁ U)
  letI := sectionAlg p₀ (φ ⁻¹ᵁ V)
  intro dU dV vU vV
  exact closedFibre_restrict_values p p p₀ p₀ φ φ ρ I hφ hU h h dU dV vU vV

/-- Compare descended derivations under simultaneous restriction of the source
and target of an affine pair. -/
theorem closedFibre_derivationsAlong_restrict
    {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {X Y X₀ Y₀ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (q : Y ⟶ Spec (CommRingCat.of S)) (p₀ : X₀ ⟶ Spec (CommRingCat.of k))
    (q₀ : Y₀ ⟶ Spec (CommRingCat.of k)) (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y)
    (ρ : S →ₐ[k] k) (I : Ideal S) (hψ : IsPullback ψ q₀ q (σ[(ρ : S →+* k)]))
    {m : X ⟶ Y} {U : X.Opens × Y.Opens} (P Q : AffinePair m U)
    (s : P.source ≤ Q.source) (t : P.target ≤ Q.target)
    (D : derivationsAlongOn (p := p) (q := q) m I U) :
    letI := sectionAlg p Q.source
    letI := sectionAlg p P.source
    letI := sectionAlg p₀ (φ ⁻¹ᵁ Q.source)
    letI := sectionAlg p₀ (φ ⁻¹ᵁ P.source)
    ∀ (vQ : Γ(Y₀, ψ ⁻¹ᵁ Q.target) → Γ(X₀, φ ⁻¹ᵁ Q.source) ⊗[k] I)
      (vP : Γ(Y₀, ψ ⁻¹ᵁ P.target) → Γ(X₀, φ ⁻¹ᵁ P.source) ⊗[k] I)
      (cQ : (Γ(X, Q.source) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ Q.source) ⊗[k] I))
      (cP : (Γ(X, P.source) ⊗[S] I) ≃+ (Γ(X₀, φ ⁻¹ᵁ P.source) ⊗[k] I)),
      (∀ a i, cQ (a ⊗ₜ[S] i) = (φ.appLE Q.source (φ ⁻¹ᵁ Q.source) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a i, cP (a ⊗ₜ[S] i) = (φ.appLE P.source (φ ⁻¹ᵁ P.source) le_rfl).hom a ⊗ₜ[k] i) →
      (∀ a, vQ ((ψ.appLE Q.target (ψ ⁻¹ᵁ Q.target) le_rfl).hom a) = cQ ((D.val Q).val a)) →
      (∀ a, vP ((ψ.appLE P.target (ψ ⁻¹ᵁ P.target) le_rfl).hom a) = cP ((D.val P).val a)) →
      ∀ a, TensorProduct.map
          (Scheme.TwoAffineOpenCover.restrictAlgHom p₀ (φ.preimage_mono s)).toLinearMap
          (LinearMap.id : I →ₗ[k] I) (vQ a) =
        vP (Scheme.TwoAffineOpenCover.restrictAlgHom q₀ (ψ.preimage_mono t) a) := by
  letI := sectionAlg p Q.source
  letI := sectionAlg p P.source
  letI := sectionAlg p₀ (φ ⁻¹ᵁ Q.source)
  letI := sectionAlg p₀ (φ ⁻¹ᵁ P.source)
  intro vQ vP cQ cP hcQ hcP hvQ hvP
  exact closedFibre_restrict_values p q p₀ q₀ φ ψ ρ I hψ Q.affine_target s t
    (D.val Q).val (D.val P).val vQ vP cQ cP hcQ hcP hvQ hvP (D.property P Q s t)

#print axioms pullSections_identity
#print axioms appLE_restrict
#print axioms closedFibre_restrict_values
#print axioms closedFibre_derivation_restrict
#print axioms closedFibre_derivationsAlong_restrict

#print axioms ideal_smul_through_residue
#print axioms exists_closedFibre_coefficient_equiv
#print axioms exists_baseChange_derivation_equiv
#print axioms derivationCoefficientEquiv
#print axioms exists_closedFibre_derivation_equiv
#print axioms exists_closedFibre_derivationAlong_equiv
#print axioms closedFibre_coefficient_natural
#print axioms closedFibre_includeRight_surjective
#print axioms derivationsAlongAtEquiv
#print axioms exists_closedFibre_derivationsAlongAt_equiv
#print axioms pullback_affine_sections_equiv

/-- Pull an ordered affine cover back along a map with affine chart preimages. -/
@[expose] def preimageOrderedAffineCover {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (hφ : ∀ U : Y.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (K : Y.OrderedAffineCover) : X.OrderedAffineCover where
  «ι» := K.ι
  instFintype := K.instFintype
  instLinearOrder := K.instLinearOrder
  U := fun i => φ ⁻¹ᵁ K.U i
  isAffineOpen := fun i => hφ _ (K.isAffineOpen i)
  iSup_eq_top := φ.iSup_preimage_eq_top K.iSup_eq_top

/-- Pull back a paired morphism cover along a commutative square. -/
@[expose] def preimageMorphismCover {X Y X₀ Y₀ : Scheme.{u}}
    {m : X ⟶ Y} {m₀ : X₀ ⟶ Y₀} {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    (φ : X₀ ⟶ X) (ψ : Y₀ ⟶ Y) (hw : m₀ ≫ ψ = φ ≫ m)
    (hφ : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (hψ : ∀ U : Y.Opens, IsAffineOpen U → IsAffineOpen (ψ ⁻¹ᵁ U))
    (F : MorphismCover m K J) :
    MorphismCover m₀ (preimageOrderedAffineCover φ hφ K) (preimageOrderedAffineCover ψ hψ J) where
  cover := preimageOrderedAffineCover φ hφ F.cover
  source := ⟨F.source.index, fun i => φ.preimage_mono (F.source.le_open i)⟩
  target := F.target
  le_preimage := fun i => by
    change φ ⁻¹ᵁ F.cover.U i ≤ m₀ ⁻¹ᵁ (ψ ⁻¹ᵁ J.U (F.target i))
    rw [← Scheme.Hom.comp_preimage, hw, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono (F.le_preimage i)

#print axioms preimageOrderedAffineCover
#print axioms preimageMorphismCover

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs
