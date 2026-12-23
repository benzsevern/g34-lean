module

public import HodgeLean.Adapters.IntersectionProductScafPart03Part1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart03Part2.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section RelativeLinearSubstitution

open MvPolynomial

variable {R : Type} [CommRing R] {σ τ : Type} [Fintype σ]

/-- Linear substitution in the projective coordinates over a coefficient ring,
fixing every additional base coordinate. -/
def IntersectionProductScaf_relativeSubst (A : Matrix σ σ R) :
    MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial (σ ⊕ τ) R :=
  aeval (Sum.elim (fun i => ∑ j, C (A i j) * X (Sum.inl j))
    (fun t => X (Sum.inr t)))

/-- Composition of substitutions reverses the order of matrix multiplication. -/
theorem IntersectionProductScaf_relativeSubst_mul (A B : Matrix σ σ R) :
    IntersectionProductScaf_relativeSubst (τ := τ) (A * B) =
      (IntersectionProductScaf_relativeSubst B).comp
        (IntersectionProductScaf_relativeSubst A) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with i | t
  · simp only [IntersectionProductScaf_relativeSubst, AlgHom.comp_apply, aeval_X,
      Sum.elim_inl, map_sum, map_mul, aeval_C]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [C_mul]; rfl
  · simp only [IntersectionProductScaf_relativeSubst, AlgHom.comp_apply, aeval_X,
      Sum.elim_inr]

/-- The identity matrix fixes all projective and base coordinates. -/
theorem IntersectionProductScaf_relativeSubst_one :
    IntersectionProductScaf_relativeSubst (τ := τ) (1 : Matrix σ σ R) =
      AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with i | t
  · simp [IntersectionProductScaf_relativeSubst, Matrix.one_apply]
  · simp [IntersectionProductScaf_relativeSubst]

/-- An invertible relative linear substitution is an algebra automorphism. -/
def IntersectionProductScaf_relativeEquiv (A : Matrix σ σ R) (hA : IsUnit A.det) :
    MvPolynomial (σ ⊕ τ) R ≃ₐ[R] MvPolynomial (σ ⊕ τ) R :=
  AlgEquiv.ofAlgHom (IntersectionProductScaf_relativeSubst A)
    (IntersectionProductScaf_relativeSubst A⁻¹)
    (by rw [← IntersectionProductScaf_relativeSubst_mul,
      Matrix.nonsing_inv_mul A hA, IntersectionProductScaf_relativeSubst_one])
    (by rw [← IntersectionProductScaf_relativeSubst_mul,
      Matrix.mul_nonsing_inv A hA, IntersectionProductScaf_relativeSubst_one])

#print axioms IntersectionProductScaf_relativeSubst_mul
#print axioms IntersectionProductScaf_relativeSubst_one
#print axioms IntersectionProductScaf_relativeEquiv

/-- The relative substitution fixes the coordinates of the base. -/
theorem IntersectionProductScaf_relativeEquiv_base (A : Matrix σ σ R)
    (hA : IsUnit A.det) (t : τ) :
    IntersectionProductScaf_relativeEquiv A hA (X (Sum.inr t)) = X (Sum.inr t) := by
  change IntersectionProductScaf_relativeSubst A (X (Sum.inr t)) = _
  simp only [IntersectionProductScaf_relativeSubst, aeval_X, Sum.elim_inr]

/-- An invertible substitution preserves prime component ideals by inverse image. -/
theorem IntersectionProductScaf_relativeEquiv_prime (A : Matrix σ σ R)
    (hA : IsUnit A.det) (P : Ideal (MvPolynomial (σ ⊕ τ) R)) [P.IsPrime] :
    (P.comap (IntersectionProductScaf_relativeEquiv A hA).toRingHom).IsPrime :=
  Ideal.comap_isPrime _ _

#print axioms IntersectionProductScaf_relativeEquiv_base
#print axioms IntersectionProductScaf_relativeEquiv_prime

/-- Relative linear substitutions preserve total homogeneous degree. -/
theorem IntersectionProductScaf_relativeSubst_homogeneous (A : Matrix σ σ R)
    {F : MvPolynomial (σ ⊕ τ) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (IntersectionProductScaf_relativeSubst A F).IsHomogeneous d := by
  have h := hF.aeval (S := R)
    (Sum.elim (fun i => ∑ j, C (A i j) * X (Sum.inl j)) (fun t => X (Sum.inr t)))
    (n := 1) (by
      rintro (i | t)
      · exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_X (R := R) _)
  simpa only [one_mul, IntersectionProductScaf_relativeSubst] using h

/-- Linear substitution commutes with changing the coefficient ring. -/
theorem IntersectionProductScaf_relativeSubst_map {S : Type} [CommRing S]
    (f : R →+* S) (A : Matrix σ σ R) :
    (MvPolynomial.map f).comp (IntersectionProductScaf_relativeSubst (τ := τ) A).toRingHom =
      (IntersectionProductScaf_relativeSubst (f.mapMatrix A)).toRingHom.comp
        (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [IntersectionProductScaf_relativeSubst]
  · rintro (i | t)
    · simp [IntersectionProductScaf_relativeSubst, map_sum]
    · simp [IntersectionProductScaf_relativeSubst]

#print axioms IntersectionProductScaf_relativeSubst_map

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The graded ring map associated to relative linear substitution. -/
def IntersectionProductScaf_relativeGraded (A : Matrix σ σ R) :
    homogeneousSubmodule (σ ⊕ τ) R →+*ᵍ homogeneousSubmodule (σ ⊕ τ) R where
  __ := (IntersectionProductScaf_relativeSubst A).toRingHom
  map_mem := IntersectionProductScaf_relativeSubst_homogeneous A

/-- Invertible linear substitutions have no projective base locus. -/
theorem IntersectionProductScaf_relativeGraded_irrelevant (A : Matrix σ σ R)
    (hA : IsUnit A.det) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule (σ ⊕ τ) R) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (σ ⊕ τ) R)).map
        (IntersectionProductScaf_relativeGraded A) := by
  apply (HomogeneousIdeal.irrelevant_le _).2
  intro d hd F hF
  let e := IntersectionProductScaf_relativeEquiv (τ := τ) A hA
  have hinv : (e.symm F).IsHomogeneous d :=
    IntersectionProductScaf_relativeSubst_homogeneous A⁻¹ hF
  have hmem := HomogeneousIdeal.mem_irrelevant_of_mem
    (homogeneousSubmodule (σ ⊕ τ) R) hd hinv
  have himage := Ideal.mem_map_of_mem
    (IntersectionProductScaf_relativeGraded (τ := τ) A).toRingHom hmem
  change e (e.symm F) ∈ _ at himage
  rw [e.apply_symm_apply] at himage
  exact himage

/-- The projective morphism induced by an invertible relative matrix. -/
def IntersectionProductScaf_relativeProj (A : Matrix σ σ R) (hA : IsUnit A.det) :
    Proj (homogeneousSubmodule (σ ⊕ τ) R) ⟶
      Proj (homogeneousSubmodule (σ ⊕ τ) R) :=
  Proj.map (IntersectionProductScaf_relativeGraded A)
    (IntersectionProductScaf_relativeGraded_irrelevant A hA)

/-- Matrix multiplication agrees with composition of the graded substitutions. -/
theorem IntersectionProductScaf_relativeGraded_mul (A B : Matrix σ σ R) :
    IntersectionProductScaf_relativeGraded (τ := τ) (A * B) =
      (IntersectionProductScaf_relativeGraded B).comp
        (IntersectionProductScaf_relativeGraded A) := by
  apply GradedRingHom.ext
  intro F
  exact congrArg (fun f : MvPolynomial (σ ⊕ τ) R →ₐ[R] _ => f F)
    (IntersectionProductScaf_relativeSubst_mul A B)

/-- The graded substitution of the identity matrix is the identity. -/
theorem IntersectionProductScaf_relativeGraded_one :
    IntersectionProductScaf_relativeGraded (τ := τ) (1 : Matrix σ σ R) =
      GradedRingHom.id (homogeneousSubmodule (σ ⊕ τ) R) := by
  apply GradedRingHom.ext
  intro F
  exact congrArg (fun f : MvPolynomial (σ ⊕ τ) R →ₐ[R] _ => f F)
    IntersectionProductScaf_relativeSubst_one

/-- The projective morphism of an invertible matrix is an isomorphism with explicit inverse. -/
def IntersectionProductScaf_relativeProjIso (A : Matrix σ σ R) (hA : IsUnit A.det) :
    Proj (homogeneousSubmodule (σ ⊕ τ) R) ≅
      Proj (homogeneousSubmodule (σ ⊕ τ) R) where
  hom := IntersectionProductScaf_relativeProj A hA
  inv := IntersectionProductScaf_relativeProj A⁻¹ (A.isUnit_nonsing_inv_det hA)
  hom_inv_id := by
    simp only [IntersectionProductScaf_relativeProj,
      ← Proj.map_comp, ← IntersectionProductScaf_relativeGraded_mul,
      Matrix.nonsing_inv_mul A hA, IntersectionProductScaf_relativeGraded_one,
      Proj.map_id]
  inv_hom_id := by
    simp only [IntersectionProductScaf_relativeProj,
      ← Proj.map_comp, ← IntersectionProductScaf_relativeGraded_mul,
      Matrix.mul_nonsing_inv A hA, IntersectionProductScaf_relativeGraded_one,
      Proj.map_id]

#print axioms IntersectionProductScaf_relativeGraded_mul
#print axioms IntersectionProductScaf_relativeGraded_one
#print axioms IntersectionProductScaf_relativeProjIso

#print axioms IntersectionProductScaf_relativeSubst_homogeneous
#print axioms IntersectionProductScaf_relativeGraded_irrelevant
#print axioms IntersectionProductScaf_relativeProj

end RelativeLinearSubstitution

section InvertibleTranslationLocus

variable {σ τ : Type} [Fintype σ]

/-- Coordinate ring of the affine parameter locus where the translation is invertible. -/
abbrev IntersectionProductScaf_lineRing (M : σ × σ → ℂ) :=
  Localization.Away (IntersectionProductScaf_lineDet M)

/-- The translation matrix over its invertible parameter locus. -/
def IntersectionProductScaf_localLineMatrix (M : σ × σ → ℂ) :
    Matrix σ σ (IntersectionProductScaf_lineRing M) :=
  (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)).mapMatrix
    (IntersectionProductScaf_lineMatrix M)

/-- Inverting the determinant makes the whole matrix invertible. -/
theorem IntersectionProductScaf_localLineMatrix_det (M : σ × σ → ℂ) :
    IsUnit (IntersectionProductScaf_localLineMatrix M).det := by
  rw [IntersectionProductScaf_localLineMatrix, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (IntersectionProductScaf_lineDet M)

/-- The explicit affine-cone translation automorphism on the invertible parameter locus. -/
def IntersectionProductScaf_localLineEquiv (M : σ × σ → ℂ) :
    MvPolynomial (σ ⊕ τ) (IntersectionProductScaf_lineRing M) ≃ₐ[
      IntersectionProductScaf_lineRing M]
      MvPolynomial (σ ⊕ τ) (IntersectionProductScaf_lineRing M) :=
  IntersectionProductScaf_relativeEquiv (IntersectionProductScaf_localLineMatrix M)
    (IntersectionProductScaf_localLineMatrix_det M)

/-- Translation on the invertible locus leaves the original parameters fixed. -/
theorem IntersectionProductScaf_localLineEquiv_base (M : σ × σ → ℂ) (t : τ) :
    IntersectionProductScaf_localLineEquiv M (MvPolynomial.X (Sum.inr t)) =
      MvPolynomial.X (Sum.inr t) :=
  IntersectionProductScaf_relativeEquiv_base _ _ t

/-- Specialization of the invertible parameter ring at any invertible matrix value. -/
def IntersectionProductScaf_lineEval (M : σ × σ → ℂ) (z : ℂ)
    (hz : IsUnit ((IntersectionProductScaf_lineDet M).eval z)) :
    IntersectionProductScaf_lineRing M →+* ℂ :=
  IsLocalization.Away.lift (IntersectionProductScaf_lineDet M)
    (g := Polynomial.evalRingHom z) hz

/-- Specializing the localized matrix gives the original polynomial matrix value. -/
theorem IntersectionProductScaf_lineEval_matrix (M : σ × σ → ℂ) (z : ℂ)
    (hz : IsUnit ((IntersectionProductScaf_lineDet M).eval z)) :
    (IntersectionProductScaf_lineEval M z hz).mapMatrix
        (IntersectionProductScaf_localLineMatrix M) =
      (Polynomial.evalRingHom z).mapMatrix (IntersectionProductScaf_lineMatrix M) := by
  ext i j
  exact IsLocalization.Away.lift_eq (IntersectionProductScaf_lineDet M) hz _

/-- The localized family specializes to the identity at parameter zero. -/
theorem IntersectionProductScaf_lineEval_zero (M : σ × σ → ℂ) :
    (IntersectionProductScaf_lineEval M 0 (by
      rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one)).mapMatrix
        (IntersectionProductScaf_localLineMatrix M) = 1 := by
  rw [IntersectionProductScaf_lineEval_matrix, IntersectionProductScaf_lineMatrix_zero]

/-- The localized family specializes to the specified invertible matrix at parameter one. -/
theorem IntersectionProductScaf_lineEval_one (M : σ × σ → ℂ)
    (hM : IsUnit (a3r_mat M).det) :
    (IntersectionProductScaf_lineEval M 1 (by
      rw [IntersectionProductScaf_lineDet_one]; exact hM)).mapMatrix
        (IntersectionProductScaf_localLineMatrix M) = a3r_mat M := by
  rw [IntersectionProductScaf_lineEval_matrix, IntersectionProductScaf_lineMatrix_one]

#print axioms IntersectionProductScaf_lineEval_matrix
#print axioms IntersectionProductScaf_lineEval_zero
#print axioms IntersectionProductScaf_lineEval_one

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The family of projective automorphisms on the invertible parameter locus.
Taking `τ = Empty` gives the projectivization of the translation cone. -/
def IntersectionProductScaf_localLineProjIso (M : σ × σ → ℂ) :
    Proj (MvPolynomial.homogeneousSubmodule (σ ⊕ τ) (IntersectionProductScaf_lineRing M)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (σ ⊕ τ) (IntersectionProductScaf_lineRing M)) :=
  IntersectionProductScaf_relativeProjIso (IntersectionProductScaf_localLineMatrix M)
    (IntersectionProductScaf_localLineMatrix_det M)

/-- The inverse-image equations of the projective family are the explicit linear substitution. -/
theorem IntersectionProductScaf_localLineProj_preimage (M : σ × σ → ℂ)
    (F : MvPolynomial (σ ⊕ τ) (IntersectionProductScaf_lineRing M)) :
    (IntersectionProductScaf_localLineProjIso M).hom ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (σ ⊕ τ)
          (IntersectionProductScaf_lineRing M)) F =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (σ ⊕ τ)
          (IntersectionProductScaf_lineRing M)) (IntersectionProductScaf_localLineEquiv M F) :=
  rfl

#print axioms IntersectionProductScaf_localLineProjIso
#print axioms IntersectionProductScaf_localLineProj_preimage

#print axioms IntersectionProductScaf_localLineMatrix_det
#print axioms IntersectionProductScaf_localLineEquiv
#print axioms IntersectionProductScaf_localLineEquiv_base

/-- Exchanging polynomial coordinates sends a polynomial in the parameter to a coefficient. -/
theorem IntersectionProductScaf_parameter_exchange [Fintype τ] (p : Polynomial ℂ) :
    a3m_eq (σ ⊕ τ) (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)) =
      MvPolynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.map_add, map_add] using congrArg₂ (· + ·) hp hq
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
      a3m_eq_C, a3m_eq_X, MvPolynomial.map_C, map_mul, map_pow]

#print axioms IntersectionProductScaf_parameter_exchange

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The localized polynomial cone is the cone over the invertible parameter ring. -/
def IntersectionProductScaf_linePolynomialEquiv (M : σ × σ → ℂ) [Fintype τ] :
    Localization.Away ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)) ≃+*
      MvPolynomial (σ ⊕ τ) (IntersectionProductScaf_lineRing M) :=
  IsLocalization.ringEquivOfRingEquiv _ _
    (M := Submonoid.powers ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))
    (T := (Submonoid.powers (IntersectionProductScaf_lineDet M)).map
      (MvPolynomial.C : Polynomial ℂ →+* MvPolynomial (σ ⊕ τ) (Polynomial ℂ)))
    (a3m_eq (σ ⊕ τ)).toRingEquiv (by
    rw [Submonoid.map_powers, Submonoid.map_powers]
    exact congrArg Submonoid.powers (IntersectionProductScaf_parameter_exchange _))

#print axioms IntersectionProductScaf_linePolynomialEquiv

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Parameter polynomials become coefficients under the localized coordinate exchange. -/
theorem IntersectionProductScaf_linePolynomialEquiv_parameter [Fintype τ]
    (M : σ × σ → ℂ) (p : Polynomial ℂ) :
    IntersectionProductScaf_linePolynomialEquiv (τ := τ) M
      (algebraMap _ _ (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ))) =
      MvPolynomial.C (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) p) := by
  rw [IntersectionProductScaf_linePolynomialEquiv,
    IsLocalization.ringEquivOfRingEquiv_eq]
  change MvPolynomial.map (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M))
    (a3m_eq (σ ⊕ τ) (p.map MvPolynomial.C)) = _
  rw [IntersectionProductScaf_parameter_exchange, MvPolynomial.map_C]

#print axioms IntersectionProductScaf_linePolynomialEquiv_parameter

/-- Inverse translation as an automorphism of the determinant-localized polynomial cone. -/
def IntersectionProductScaf_localizedTranslation [Fintype τ] (M : σ × σ → ℂ) :
    Localization.Away ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)) ≃+*
    Localization.Away ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)) :=
  ((IntersectionProductScaf_linePolynomialEquiv M).trans
    (IntersectionProductScaf_localLineEquiv M).toRingEquiv).trans
      (IntersectionProductScaf_linePolynomialEquiv M).symm

/-- The localized inverse translation fixes every polynomial in the translation parameter. -/
theorem IntersectionProductScaf_localizedTranslation_parameter [Fintype τ]
    (M : σ × σ → ℂ) (p : Polynomial ℂ) :
    IntersectionProductScaf_localizedTranslation (τ := τ) M
      (algebraMap _ _ (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ))) =
      algebraMap _ _ (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)) := by
  apply (IntersectionProductScaf_linePolynomialEquiv M).injective
  simp only [IntersectionProductScaf_localizedTranslation, RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply, IntersectionProductScaf_linePolynomialEquiv_parameter]
  exact (IntersectionProductScaf_localLineEquiv M).commutes _

/-- Every nonzero complex parameter polynomial is regular on the determinant-localized cone. -/
theorem IntersectionProductScaf_localized_parameter_regular [Fintype τ]
    (M : σ × σ → ℂ) (p : Polynomial ℂ) (hp : p ≠ 0) :
    IsSMulRegular
      (Localization.Away ((IntersectionProductScaf_lineDet M).map
        (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))
      (algebraMap
        (Polynomial (MvPolynomial (σ ⊕ τ) ℂ))
        (Localization.Away ((IntersectionProductScaf_lineDet M).map
          (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))
        (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ))) :=
  IntersectionProductScaf_complexPolynomial_regular_of_flat p hp

/-- Parameter polynomials remain regular on localized constant-cylinder quotients. -/
theorem IntersectionProductScaf_localizedCylinder_parameter_regular [Fintype τ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ))
    [Nontrivial (MvPolynomial (σ ⊕ τ) ℂ ⧸ I)]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    let d := (IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)
    IsSMulRegular
      (Localization.Away d ⧸
        (I.map Polynomial.C).map (algebraMap _ (Localization.Away d)))
      (Ideal.Quotient.mk
        ((I.map Polynomial.C).map (algebraMap _ (Localization.Away d)))
        (algebraMap _ (Localization.Away d)
          (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))) := by
  dsimp only
  exact IntersectionProductScaf_regular_localizedQuotient
    (Submonoid.powers ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))
    (I.map Polynomial.C)
    (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ))
    (IntersectionProductScaf_complexPolynomial_regular_quotientCylinder I p hp)

/-- Parameter polynomials remain regular after inverse translation of a localized cylinder. -/
theorem IntersectionProductScaf_translatedLocalizedCylinder_parameter_regular [Fintype τ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ))
    [Nontrivial (MvPolynomial (σ ⊕ τ) ℂ ⧸ I)]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    let d := (IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)
    let J := (I.map Polynomial.C).map (algebraMap _ (Localization.Away d))
    IsSMulRegular
      (Localization.Away d ⧸
        J.map (IntersectionProductScaf_localizedTranslation M).toRingHom)
      (Ideal.Quotient.mk
        (J.map (IntersectionProductScaf_localizedTranslation M).toRingHom)
        (algebraMap _ (Localization.Away d)
          (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))) := by
  dsimp only
  let d := (IntersectionProductScaf_lineDet M).map
    (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)
  let J := (I.map Polynomial.C).map (algebraMap _ (Localization.Away d))
  have hreg := IntersectionProductScaf_regular_quotientEquiv
    (IntersectionProductScaf_localizedTranslation M) J
    (J.map (IntersectionProductScaf_localizedTranslation M).toRingHom) rfl
    (algebraMap _ (Localization.Away d)
      (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)))
    (IntersectionProductScaf_localizedCylinder_parameter_regular M I p hp)
  rw [IntersectionProductScaf_localizedTranslation_parameter] at hreg
  exact hreg

/-- No minimal component of the determinant-localized translated cylinder contains a
nonzero polynomial in the translation parameter. -/
theorem IntersectionProductScaf_translatedLocalizedCylinder_parameter_not_mem [Fintype τ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ))
    [Nontrivial (MvPolynomial (σ ⊕ τ) ℂ ⧸ I)]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    let d := (IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)
    let J := (I.map Polynomial.C).map (algebraMap _ (Localization.Away d))
    ∀ Q ∈ (J.map (IntersectionProductScaf_localizedTranslation M).toRingHom).minimalPrimes,
      algebraMap _ (Localization.Away d)
        (p.map (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)) ∉ Q := by
  dsimp only
  intro Q hQ
  let d := (IntersectionProductScaf_lineDet M).map
    (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)
  let J := (I.map Polynomial.C).map (algebraMap _ (Localization.Away d))
  let K := J.map (IntersectionProductScaf_localizedTranslation M).toRingHom
  apply IntersectionProductScaf_regular_not_mem_minimal K _ _ Q hQ
  apply IntersectionProductScaf_regular_quotient_restrictScalars
  exact IntersectionProductScaf_translatedLocalizedCylinder_parameter_regular M I p hp

/-- Every minimal component of the determinant-localized translated cylinder contracts
trivially along the translation-parameter map. -/
theorem IntersectionProductScaf_translatedLocalizedCylinder_parameter_comap [Fintype τ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ))
    [Nontrivial (MvPolynomial (σ ⊕ τ) ℂ ⧸ I)] :
    let d := (IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ)
    let J := (I.map Polynomial.C).map (algebraMap _ (Localization.Away d))
    ∀ Q ∈ (J.map (IntersectionProductScaf_localizedTranslation M).toRingHom).minimalPrimes,
      Q.comap ((algebraMap _ (Localization.Away d)).comp
        (Polynomial.mapRingHom
          (MvPolynomial.C : ℂ →+* MvPolynomial (σ ⊕ τ) ℂ))) = ⊥ := by
  dsimp only
  intro Q hQ
  apply IntersectionProductScaf_parameter_comap_eq_bot
  intro p hp
  exact IntersectionProductScaf_translatedLocalizedCylinder_parameter_not_mem
    M I p hp Q hQ

#print axioms IntersectionProductScaf_localizedTranslation
#print axioms IntersectionProductScaf_localizedTranslation_parameter
#print axioms IntersectionProductScaf_localized_parameter_regular
#print axioms IntersectionProductScaf_localizedCylinder_parameter_regular
#print axioms IntersectionProductScaf_translatedLocalizedCylinder_parameter_regular
#print axioms IntersectionProductScaf_translatedLocalizedCylinder_parameter_not_mem
#print axioms IntersectionProductScaf_translatedLocalizedCylinder_parameter_comap

open MvPolynomial in
/-- The explicit translation equations become the polynomial matrix substitution after exchanging coordinates. -/
theorem IntersectionProductScaf_substLine_exchange [Fintype τ] (M : σ × σ → ℂ)
    (F : MvPolynomial (σ ⊕ τ) ℂ) :
    a3m_eq (σ ⊕ τ) (a3h_substLine M F) =
      IntersectionProductScaf_relativeSubst (IntersectionProductScaf_lineMatrix M)
        (MvPolynomial.map Polynomial.C F) := by
  have hX (i : σ ⊕ τ) :
      a3m_eq (σ ⊕ τ) (a3h_substLine M (X i)) =
        IntersectionProductScaf_relativeSubst (IntersectionProductScaf_lineMatrix M)
          (MvPolynomial.map Polynomial.C (X i)) := by
    rcases i with i | t
    · simp only [a3h_substLine_inl, a3m_eq_C, a3m_eq_X,
        IntersectionProductScaf_relativeSubst, IntersectionProductScaf_lineMatrix,
        map_sum, map_add, map_sub, map_mul, map_one, MvPolynomial.map_X,
        MvPolynomial.map_C,
        MvPolynomial.aeval_X, Sum.elim_inl, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
      simp [apply_ite, ite_mul, mul_comm, mul_left_comm]
    · simp [a3h_substLine_inr, a3m_eq_C, IntersectionProductScaf_relativeSubst]
  induction F using MvPolynomial.induction_on with
  | C c => simp [a3h_substLine, a3m_eq_C, IntersectionProductScaf_relativeSubst]
  | add F G hF hG => simpa only [map_add] using congrArg₂ (· + ·) hF hG
  | mul_X F i hF => simpa only [map_mul] using congrArg₂ (· * ·) hF (hX i)

#print axioms IntersectionProductScaf_substLine_exchange

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The coordinate exchange evaluates every polynomial through the coefficient localization. -/
theorem IntersectionProductScaf_linePolynomialEquiv_apply [Fintype τ] (M : σ × σ → ℂ)
    (p : Polynomial (MvPolynomial (σ ⊕ τ) ℂ)) :
    IntersectionProductScaf_linePolynomialEquiv (τ := τ) M (algebraMap _ _ p) =
      MvPolynomial.map (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M))
        (a3m_eq (σ ⊕ τ) p) := by
  rw [IntersectionProductScaf_linePolynomialEquiv, IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

/-- On constant-in-parameter equations the localized automorphism is the explicit inverse translation. -/
theorem IntersectionProductScaf_localizedTranslation_C [Fintype τ] (M : σ × σ → ℂ)
    (F : MvPolynomial (σ ⊕ τ) ℂ) :
    IntersectionProductScaf_localizedTranslation (τ := τ) M
      (algebraMap _ _ (Polynomial.C F)) =
      algebraMap _ _ (a3h_substLine M F) := by
  apply (IntersectionProductScaf_linePolynomialEquiv M).injective
  simp only [IntersectionProductScaf_localizedTranslation, RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply, IntersectionProductScaf_linePolynomialEquiv_apply,
    a3m_eq_C, IntersectionProductScaf_substLine_exchange]
  exact (congrArg (fun f : MvPolynomial (σ ⊕ τ) (Polynomial ℂ) →+*
      MvPolynomial (σ ⊕ τ) (IntersectionProductScaf_lineRing M) =>
      f (MvPolynomial.map Polynomial.C F))
    (IntersectionProductScaf_relativeSubst_map
      (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M))
      (IntersectionProductScaf_lineMatrix M))).symm

#print axioms IntersectionProductScaf_linePolynomialEquiv_apply
#print axioms IntersectionProductScaf_localizedTranslation_C

end InvertibleTranslationLocus

section MatrixSections

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ R B : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing B]

theorem IntersectionProductScaf_irrelevant_span :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal =
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by
  apply le_antisymm
  · apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
    intro d hd p hp
    change p ∈ Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R))
    rw [← Set.image_univ, mem_ideal_span_X_image]
    intro m hm
    by_contra h
    push Not at h
    have hm0 : m = 0 := Finsupp.ext fun i => h i trivial
    have he := hp (mem_support_iff.mp hm)
    rw [hm0] at he
    simp [Finsupp.weight_apply] at he
    omega
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one (isHomogeneous_X R i)

/-- Invertible changes of a vector preserve the ideal generated by its entries. -/
theorem IntersectionProductScaf_span_mulVec (A : Matrix σ σ R) (hA : IsUnit A.det)
    (v : σ → R) :
    Ideal.span (Set.range (A.mulVec v)) = Ideal.span (Set.range v) := by
  have hle (C : Matrix σ σ R) (w : σ → R) :
      Ideal.span (Set.range (C.mulVec w)) ≤ Ideal.span (Set.range w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  apply le_antisymm (hle A v)
  have h := hle A⁻¹ (A.mulVec v)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] at h

/-- Linear change of homogeneous sections with coefficients in their target ring. -/
def IntersectionProductScaf_matrixSections (A : Matrix σ σ B)
    (f : MvPolynomial σ R →+* B) : MvPolynomial σ R →+* B :=
  eval₂Hom (f.comp C) (A.mulVec (fun i => f (MvPolynomial.X i)))

/-- An invertible change preserves the ideal generated by homogeneous sections. -/
theorem IntersectionProductScaf_matrixSections_irrelevant (A : Matrix σ σ B)
    (hA : IsUnit A.det) (f : MvPolynomial σ R →+* B) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal.map
        (IntersectionProductScaf_matrixSections A f) =
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal.map f := by
  rw [IntersectionProductScaf_irrelevant_span, Ideal.map_span, Ideal.map_span]
  simp only [← Set.range_comp, Function.comp_def, IntersectionProductScaf_matrixSections,
    coe_eval₂Hom, eval₂_X]
  exact IntersectionProductScaf_span_mulVec A hA _

/-- Restriction of sections commutes with the matrix operation. -/
theorem IntersectionProductScaf_matrixSections_map {D : Type} [CommRing D]
    (g : B →+* D) (A : Matrix σ σ B) (f : MvPolynomial σ R →+* B) :
    g.comp (IntersectionProductScaf_matrixSections A f) =
      IntersectionProductScaf_matrixSections (g.mapMatrix A) (g.comp f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [IntersectionProductScaf_matrixSections]
  · intro i
    simp [IntersectionProductScaf_matrixSections, Matrix.mulVec, dotProduct, map_sum]

/-- A common unit twist of coordinates survives any matrix operation. -/
theorem IntersectionProductScaf_matrixSections_twist (A : Matrix σ σ B)
    (f g : MvPolynomial σ R →+* B) (u : B)
    (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (MvPolynomial.X i) = u * g (MvPolynomial.X i))
    (p : MvPolynomial σ R) (d : ℕ) (hp : p.IsHomogeneous d) :
    IntersectionProductScaf_matrixSections A f p =
      u ^ d * IntersectionProductScaf_matrixSections A g p := by
  apply a3m_twist _ _ u _ _ p d hp
  · intro r
    simpa only [IntersectionProductScaf_matrixSections, coe_eval₂Hom, eval₂_C,
      RingHom.comp_apply] using hC r
  · intro i
    simp only [IntersectionProductScaf_matrixSections, coe_eval₂Hom, eval₂_X,
      Matrix.mulVec, dotProduct, hX, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

#print axioms IntersectionProductScaf_irrelevant_span
#print axioms IntersectionProductScaf_span_mulVec
#print axioms IntersectionProductScaf_matrixSections_irrelevant
#print axioms IntersectionProductScaf_matrixSections_map
#print axioms IntersectionProductScaf_matrixSections_twist

end MatrixSections

end HodgeLean.Adapters
