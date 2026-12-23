module

public import HodgeLean.Adapters.NormalConeB2Fibre
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

@[expose] public section

/-! # The punctured family

Over an affine open, the punctured family is `Spec (R[t, I/t] ⊗_{k[t]} k[t, t⁻¹])`, and the
product `X ×ₖ (𝔸¹ ∖ 0)` is `Spec (R ⊗ₖ k[t, t⁻¹])`. The natural ring map between them is an
isomorphism: its inverse sends `a ⊗ f` to the image of the Laurent polynomial `a` in
`R ⊗ₖ k[t, t⁻¹] = R[t, t⁻¹]`, times `1 ⊗ f`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial
open scoped TensorProduct

universe u

section Ring

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (J : Ideal R)

/-- The parameter-line algebra structure on the extended Rees algebra.
Source: definition `a3b1_parameterMap`. -/
abbrev a3b2_lineAlgebra : Algebra (Polynomial k) (a3cc3_deformationAlgebra J) :=
  (a3b1_parameterMap k R J).toAlgebra

attribute [local instance] a3b2_lineAlgebra

/-- The ring map `R ⊗ₖ k[t, t⁻¹] → R[t, I/t] ⊗_{k[t]} k[t, t⁻¹]`, `r ⊗ f ↦ r ⊗ f`.
Source: Mathlib, `CommRingCat.isPushout_tensorProduct`. -/
def a3b2_puncturedRingMap :
    CommRingCat.of (R ⊗[k] LaurentPolynomial k) ⟶
      CommRingCat.of (a3cc3_deformationAlgebra J ⊗[Polynomial k] LaurentPolynomial k) :=
  (CommRingCat.isPushout_tensorProduct k R (LaurentPolynomial k)).desc
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom.comp
      (algebraMap R (a3cc3_deformationAlgebra J))))
    (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) (by
      ext c
      change (algebraMap R (a3cc3_deformationAlgebra J) (algebraMap k R c)) ⊗ₜ[Polynomial k]
        (1 : LaurentPolynomial k) = (1 : a3cc3_deformationAlgebra J) ⊗ₜ algebraMap k _ c
      have : algebraMap R (a3cc3_deformationAlgebra J) (algebraMap k R c) =
          algebraMap (Polynomial k) (a3cc3_deformationAlgebra J) (Polynomial.C c) := by
        simp [RingHom.algebraMap_toAlgebra, a3b1_parameterMap]
      rw [this, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
      simp)

/-- Laurent polynomials over `R` as the base change `R ⊗ₖ k[t, t⁻¹]`.
Source: Mathlib, `AddMonoidAlgebra.scalarTensorEquiv`. -/
abbrev a3b2_laurentTensor : LaurentPolynomial R →+* R ⊗[k] LaurentPolynomial k :=
  ((AddMonoidAlgebra.scalarTensorEquiv k R (M := ℤ)).symm : LaurentPolynomial R ≃ₐ[R] _)

theorem a3b2_laurentTensor_C (r : R) :
    a3b2_laurentTensor k R (LaurentPolynomial.C r) = r ⊗ₜ 1 := by
  change (AddMonoidAlgebra.scalarTensorEquiv k R (M := ℤ)).symm (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_symm_single]
  rfl

theorem a3b2_laurentTensor_T (n : ℤ) :
    a3b2_laurentTensor k R (T n) = 1 ⊗ₜ T n := by
  change (AddMonoidAlgebra.scalarTensorEquiv k R (M := ℤ)).symm (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_symm_single]
  rfl

/-- The inverse ring map, from the pushout property of the tensor product over the line.
Source: Mathlib, `CommRingCat.isPushout_tensorProduct`. -/
def a3b2_puncturedRingInv :
    CommRingCat.of (a3cc3_deformationAlgebra J ⊗[Polynomial k] LaurentPolynomial k) ⟶
      CommRingCat.of (R ⊗[k] LaurentPolynomial k) :=
  (CommRingCat.isPushout_tensorProduct (Polynomial k) (a3cc3_deformationAlgebra J)
    (LaurentPolynomial k)).desc
    (CommRingCat.ofHom ((a3b2_laurentTensor k R).comp (a3cc3_deformationAlgebra J).val.toRingHom))
    (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) (by
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro c
        have h1 : ((algebraMap (Polynomial k) (a3cc3_deformationAlgebra J) (Polynomial.C c) :
            a3cc3_deformationAlgebra J) : LaurentPolynomial R) =
            LaurentPolynomial.C (algebraMap k R c) := by
          simp [RingHom.algebraMap_toAlgebra, a3b1_parameterMap]
        change a3b2_laurentTensor k R ((algebraMap (Polynomial k) (a3cc3_deformationAlgebra J)
          (Polynomial.C c) : a3cc3_deformationAlgebra J) : LaurentPolynomial R) =
          (1 : R) ⊗ₜ algebraMap (Polynomial k) (LaurentPolynomial k) (Polynomial.C c)
        rw [h1, a3b2_laurentTensor_C, algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        rfl
      · have h1 : ((algebraMap (Polynomial k) (a3cc3_deformationAlgebra J) Polynomial.X :
            a3cc3_deformationAlgebra J) : LaurentPolynomial R) = T 1 := by
          simp [RingHom.algebraMap_toAlgebra, a3b1_parameterMap]
          rfl
        change a3b2_laurentTensor k R ((algebraMap (Polynomial k) (a3cc3_deformationAlgebra J)
          Polynomial.X : a3cc3_deformationAlgebra J) : LaurentPolynomial R) =
          (1 : R) ⊗ₜ algebraMap (Polynomial k) (LaurentPolynomial k) Polynomial.X
        rw [h1, a3b2_laurentTensor_T, algebraMap_eq_toLaurent, Polynomial.toLaurent_X])

theorem a3b2_puncturedRingMap_inl :
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      R →+* R ⊗[k] LaurentPolynomial k) ≫ a3b2_puncturedRingMap k R J =
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom.comp
      (algebraMap R (a3cc3_deformationAlgebra J))) :=
  IsPushout.inl_desc _ _ _ _

theorem a3b2_puncturedRingMap_inr :
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
      LaurentPolynomial k →+* R ⊗[k] LaurentPolynomial k) ≫ a3b2_puncturedRingMap k R J =
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
      LaurentPolynomial k →+* a3cc3_deformationAlgebra J ⊗[Polynomial k] LaurentPolynomial k) :=
  IsPushout.inr_desc _ _ _ _

theorem a3b2_puncturedRingInv_inl :
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      a3cc3_deformationAlgebra J →+* a3cc3_deformationAlgebra J ⊗[Polynomial k]
        LaurentPolynomial k) ≫ a3b2_puncturedRingInv k R J =
    CommRingCat.ofHom ((a3b2_laurentTensor k R).comp (a3cc3_deformationAlgebra J).val.toRingHom) :=
  IsPushout.inl_desc _ _ _ _

theorem a3b2_puncturedRingInv_inr :
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
      LaurentPolynomial k →+* a3cc3_deformationAlgebra J ⊗[Polynomial k] LaurentPolynomial k) ≫
      a3b2_puncturedRingInv k R J =
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
      LaurentPolynomial k →+* R ⊗[k] LaurentPolynomial k) :=
  IsPushout.inr_desc _ _ _ _

/-- `Polynomial.toLaurent` is evaluation at `T 1`.
Source: Mathlib, `Polynomial.toLaurent_C` and `Polynomial.toLaurent_X`. -/
theorem a3b2_toLaurent_eq_eval₂ {S : Type*} [CommRing S] (q : Polynomial S) :
    Polynomial.toLaurent q = q.eval₂ LaurentPolynomial.C (T 1) := by
  have : (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S) =
      Polynomial.eval₂RingHom LaurentPolynomial.C (T 1) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  exact congrArg (fun f : Polynomial S →+* LaurentPolynomial S => f q) this

/-- The key identity: the image of an element `a` of the extended Rees algebra, viewed in
`R[t, t⁻¹] = R ⊗ₖ k[t, t⁻¹]` and mapped back, is `a ⊗ 1`.
Source: Mathlib, `LaurentPolynomial.exists_T_pow`. -/
theorem a3b2_puncturedRingMap_laurent (a : a3cc3_deformationAlgebra J) :
    (a3b2_puncturedRingMap k R J).hom (a3b2_laurentTensor k R (a : LaurentPolynomial R)) =
      a ⊗ₜ 1 := by
  set χ := (a3b2_puncturedRingMap k R J).hom.comp (a3b2_laurentTensor k R)
  have hχC : ∀ r, χ (LaurentPolynomial.C r) =
      (algebraMap R (a3cc3_deformationAlgebra J) r) ⊗ₜ[Polynomial k] (1 : LaurentPolynomial k) := by
    intro r
    simp only [χ, RingHom.comp_apply, a3b2_laurentTensor_C]
    exact congrArg (fun f => CommRingCat.Hom.hom f r) (a3b2_puncturedRingMap_inl k R J)
  have hχT : ∀ n, χ (T n) = (1 : a3cc3_deformationAlgebra J) ⊗ₜ[Polynomial k] T n := by
    intro n
    simp only [χ, RingHom.comp_apply, a3b2_laurentTensor_T]
    exact congrArg (fun f => CommRingCat.Hom.hom f (T n)) (a3b2_puncturedRingMap_inr k R J)
  have hτ : (a3cc3_parameter J) ⊗ₜ[Polynomial k] (1 : LaurentPolynomial k) =
      (1 : a3cc3_deformationAlgebra J) ⊗ₜ T 1 := by
    have : a3cc3_parameter J = algebraMap (Polynomial k) _ Polynomial.X := by
      simp [RingHom.algebraMap_toAlgebra, a3b1_parameterMap]
    rw [this, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  obtain ⟨N, q, hq⟩ := LaurentPolynomial.exists_T_pow (a : LaurentPolynomial R)
  have hu : IsUnit ((1 : a3cc3_deformationAlgebra J) ⊗ₜ[Polynomial k] (T N : LaurentPolynomial k)) :=
    ⟨⟨(1 : a3cc3_deformationAlgebra J) ⊗ₜ[Polynomial k] (T N : LaurentPolynomial k),
      (1 : a3cc3_deformationAlgebra J) ⊗ₜ[Polynomial k] (T (-N) : LaurentPolynomial k),
      by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← T_add, add_neg_cancel, T_zero]; rfl,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← T_add, neg_add_cancel, T_zero]; rfl⟩,
      rfl⟩
  have heval : χ (Polynomial.toLaurent q) = q.eval₂ ((Algebra.TensorProduct.includeLeftRingHom :
      a3cc3_deformationAlgebra J →+* _).comp (algebraMap R (a3cc3_deformationAlgebra J)))
      ((1 : a3cc3_deformationAlgebra J) ⊗ₜ[Polynomial k] (T 1 : LaurentPolynomial k)) := by
    rw [a3b2_toLaurent_eq_eval₂, Polynomial.hom_eval₂, hχT]
    congr 1
    ext r
    exact hχC r
  have hA : a * (a3cc3_parameter J) ^ N =
      q.eval₂ (algebraMap R (a3cc3_deformationAlgebra J)) (a3cc3_parameter J) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    change _ = (a3cc3_deformationAlgebra J).val.toRingHom (q.eval₂ _ _)
    rw [Polynomial.hom_eval₂]
    have h1 : (a3cc3_deformationAlgebra J).val.toRingHom.comp
        (algebraMap R (a3cc3_deformationAlgebra J)) = LaurentPolynomial.C := by
      ext r : 1
      simp [LaurentPolynomial.algebraMap_apply]
    rw [h1]
    change _ = Polynomial.eval₂ LaurentPolynomial.C (T 1) q
    rw [← a3b2_toLaurent_eq_eval₂, hq]
    simp [a3cc3_parameter, T_pow]
  apply hu.mul_left_injective
  change χ _ * _ = _ * _
  rw [← hχT, ← map_mul, ← hq, heval, ← hτ]
  change Polynomial.eval₂ ((Algebra.TensorProduct.includeLeftRingHom :
      a3cc3_deformationAlgebra J →+* _).comp (algebraMap R (a3cc3_deformationAlgebra J)))
    (Algebra.TensorProduct.includeLeftRingHom (a3cc3_parameter J)) q = _
  rw [← Polynomial.hom_eval₂, ← hA, hχT, map_mul, map_pow]
  change (a ⊗ₜ[Polynomial k] (1 : LaurentPolynomial k)) *
    (a3cc3_parameter J ⊗ₜ[Polynomial k] (1 : LaurentPolynomial k)) ^ N = _
  rw [hτ, Algebra.TensorProduct.tmul_pow, one_pow, T_pow, mul_one]

/-- The ring map of the punctured comparison is an isomorphism.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88. -/
def a3b2_puncturedRingIso :
    CommRingCat.of (R ⊗[k] LaurentPolynomial k) ≅
      CommRingCat.of (a3cc3_deformationAlgebra J ⊗[Polynomial k] LaurentPolynomial k) where
  hom := a3b2_puncturedRingMap k R J
  inv := a3b2_puncturedRingInv k R J
  hom_inv_id := by
    apply (CommRingCat.isPushout_tensorProduct k R (LaurentPolynomial k)).hom_ext
    · rw [← Category.assoc, a3b2_puncturedRingMap_inl, Category.comp_id]
      rw [show CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom.comp
          (algebraMap R (a3cc3_deformationAlgebra J))) = CommRingCat.ofHom (algebraMap R
            (a3cc3_deformationAlgebra J)) ≫ CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom :
              a3cc3_deformationAlgebra J →+* a3cc3_deformationAlgebra J ⊗[Polynomial k]
                LaurentPolynomial k) from rfl, Category.assoc, a3b2_puncturedRingInv_inl]
      ext r
      change a3b2_laurentTensor k R ((algebraMap R (a3cc3_deformationAlgebra J) r :
        a3cc3_deformationAlgebra J) : LaurentPolynomial R) = r ⊗ₜ 1
      rw [← a3b2_laurentTensor_C]
      rfl
    · rw [← Category.assoc, a3b2_puncturedRingMap_inr, a3b2_puncturedRingInv_inr,
        Category.comp_id]
  inv_hom_id := by
    apply (CommRingCat.isPushout_tensorProduct (Polynomial k) (a3cc3_deformationAlgebra J)
      (LaurentPolynomial k)).hom_ext
    · rw [← Category.assoc, a3b2_puncturedRingInv_inl, Category.comp_id]
      ext a
      exact a3b2_puncturedRingMap_laurent k R J a
    · rw [← Category.assoc, a3b2_puncturedRingInv_inr, a3b2_puncturedRingMap_inr,
        Category.comp_id]

end Ring

variable {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData}

/-- An affine open is affine.
Source: definition of `AlgebraicGeometry.Scheme.affineOpens`. -/
theorem a3b2_isAffineOpen (U : X.affineOpens) : IsAffineOpen U.1 := U.2

/-- Over an affine open `U`, the product `X ×ₖ (𝔸¹ ∖ 0)` is `Spec (Γ(X, U) ⊗ₖ k[t, t⁻¹])`.
Source: Mathlib, `AlgebraicGeometry.isPullback_SpecMap_of_isPushout`. -/
theorem a3b2_product_chart (U : X.affineOpens) :
    letI : Algebra k Γ(X, U.1) := (a3b2_fieldMap k X p U.1).toAlgebra
    ∃ E : ((pullback.fst p (a3b2_puncturedToBase k)) ⁻¹ᵁ U.1).toScheme ≅
        Spec (CommRingCat.of (Γ(X, U.1) ⊗[k] LaurentPolynomial k)),
      E.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        (pullback.fst p (a3b2_puncturedToBase k) ∣_ U.1) ≫ (a3b2_isAffineOpen U).isoSpec.hom ∧
      E.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
        ((pullback.fst p (a3b2_puncturedToBase k)) ⁻¹ᵁ U.1).ι ≫ pullback.snd _ _ := by
  letI : Algebra k Γ(X, U.1) := (a3b2_fieldMap k X p U.1).toAlgebra
  have h1 := isPullback_morphismRestrict (pullback.fst p (a3b2_puncturedToBase k)) U.1
  have h2 := IsPullback.of_hasPullback p (a3b2_puncturedToBase k)
  have h3 := h1.paste_vert h2
  have h4 := h3.of_iso (Iso.refl _) (a3b2_isAffineOpen U).isoSpec (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm (by simp)
    (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (congrArg (· ≫ p) (IsAffineOpen.isoSpec_hom_fromSpec (a3b2_isAffineOpen U)).symm).trans
        ((Category.assoc _ _ _).trans (congrArg _ (a3b2_fromSpec_comp k p (a3b2_isAffineOpen U)))))
    (by simp [a3b2_puncturedToBase]; rfl)
    (fst' := (pullback.fst p (a3b2_puncturedToBase k) ∣_ U.1) ≫ (a3b2_isAffineOpen U).isoSpec.hom)
    (snd' := ((pullback.fst p (a3b2_puncturedToBase k)) ⁻¹ᵁ U.1).ι ≫ pullback.snd _ _)
    (f' := Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U.1))))
    (g' := Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  have h5 := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k Γ(X, U.1) (LaurentPolynomial k))
  exact ⟨h4.isoIsPullback _ _ h5, IsPullback.isoIsPullback_hom_fst _ _ h4 h5,
    IsPullback.isoIsPullback_hom_snd _ _ h4 h5⟩

/-- The punctured family is `X ×ₖ (𝔸¹ ∖ 0)` through its two projections.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88; the ring isomorphism
`a3b2_puncturedRingIso`. -/
theorem a3b2_punctured_isIso' (D : A3b2Deformation k X p I) :
    IsIso (a3b2_puncturedComparison D) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun U : X.affineOpens => (pullback.fst p (a3b2_puncturedToBase k)) ⁻¹ᵁ U.1) ?_ fun U => ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    rfl
  change IsIso (a3b2_puncturedComparison D ∣_ _)
  letI : Algebra k Γ(X, U.1) := (a3b2_fieldMap k X p U.1).toAlgebra
  letI := a3b2_lineAlgebra k Γ(X, U.1) (I.ideal U)
  obtain ⟨E, hE1, hE2⟩ := a3b2_product_chart (p := p) U
  obtain ⟨e, he1, he2⟩ := a3b2_baseChange_chart_of' (B := LaurentPolynomial k) D U
    (hA := rfl) (a3b2_punctured k) rfl
  have hV : a3b2_puncturedComparison D ⁻¹ᵁ ((pullback.fst p (a3b2_puncturedToBase k)) ⁻¹ᵁ U.1) =
      (pullback.fst D.toLine (a3b2_punctured k)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    congr 1
    simp [a3b2_puncturedComparison]
  have key : a3b2_puncturedComparison D ∣_ _ ≫ E.hom =
      ((a3b2_puncturedFamily D).isoOfEq hV).hom ≫ e.hom ≫
        Spec.map (a3b2_puncturedRingIso k Γ(X, U.1) (I.ideal U)).hom := by
    have h5 := isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct k Γ(X, U.1) (LaurentPolynomial k))
    apply h5.hom_ext
    · rw [Category.assoc, hE1, Category.assoc, Category.assoc, ← Spec.map_comp]
      change _ = _ ≫ _ ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(X, U.1) →+* Γ(X, U.1) ⊗[k] LaurentPolynomial k) ≫ a3b2_puncturedRingMap k Γ(X, U.1)
          (I.ideal U))
      rw [a3b2_puncturedRingMap_inl]
      rw [show CommRingCat.ofHom ((Algebra.TensorProduct.includeLeftRingHom :
          a3cc3_deformationAlgebra (I.ideal U) →+* a3cc3_deformationAlgebra (I.ideal U) ⊗[Polynomial k]
            LaurentPolynomial k).comp (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U)))) =
          CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U))) ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
              a3cc3_deformationAlgebra (I.ideal U) →+* a3cc3_deformationAlgebra (I.ideal U) ⊗[Polynomial k]
                LaurentPolynomial k) from rfl, Spec.map_comp, ← Category.assoc e.hom, he1]
      rw [← cancel_mono (a3b2_isAffineOpen U).fromSpec]
      simp only [Category.assoc]
      rw [IsAffineOpen.isoSpec_hom_fromSpec, ← a3b2_ι_toX D U, morphismRestrict_ι,
        morphismRestrict_ι_assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc]
      simp [a3b2_puncturedComparison]
    · rw [Category.assoc, hE2, Category.assoc, Category.assoc, ← Spec.map_comp]
      change _ = _ ≫ _ ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        LaurentPolynomial k →+* Γ(X, U.1) ⊗[k] LaurentPolynomial k) ≫ a3b2_puncturedRingMap k
          Γ(X, U.1) (I.ideal U))
      rw [a3b2_puncturedRingMap_inr, he2, Scheme.isoOfEq_hom_ι_assoc, morphismRestrict_ι_assoc]
      simp [a3b2_puncturedComparison]
  have hc : a3b2_puncturedComparison D ∣_ _ = (((a3b2_puncturedFamily D).isoOfEq hV).hom ≫ e.hom ≫
      Spec.map (a3b2_puncturedRingIso k Γ(X, U.1) (I.ideal U)).hom) ≫ E.inv := by
    rw [← key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hc]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' (Iso.isIso_hom e)
    (Iso.isIso_hom (Scheme.Spec.mapIso (a3b2_puncturedRingIso k Γ(X, U.1) (I.ideal U)).op))))
    (Iso.isIso_inv E)

end HodgeLean.Adapters
