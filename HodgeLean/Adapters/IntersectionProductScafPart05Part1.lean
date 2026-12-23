module

public import HodgeLean.Adapters.IntersectionProductScafPart04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart05.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section TranslationCycles

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory.Limits TopologicalSpace

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
  {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
  (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)

section ExplicitFamilies
open scoped MonoidalCategory
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Base change of the invertible parameter ring is the determinant localization of the
polynomial ring over the chosen coefficient algebra. -/
def IntersectionProductScaf_parameterTensorEquiv
    (R : Type*) [CommRing R] [Algebra ℂ R] (M : σ × σ → ℂ) :
    TensorProduct ℂ R (IntersectionProductScaf_lineRing M) ≃+*
      Localization.Away ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ R)) :=
  (IsLocalization.Away.tensorProductEquivTMulRight ℂ R
    (IntersectionProductScaf_lineDet M) (IntersectionProductScaf_lineRing M)).toRingEquiv.trans
    (IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (TensorProduct.tmul ℂ (1 : R) (IntersectionProductScaf_lineDet M)))
      (T := Submonoid.powers ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ R)))
      (Localization.Away (TensorProduct.tmul ℂ (1 : R) (IntersectionProductScaf_lineDet M)))
      (Localization.Away ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ R)))
      (polyEquivTensor ℂ R).symm.toRingEquiv (by simp))

/-- Elementary tensors become coefficient multiples of parameter polynomials after localization. -/
theorem IntersectionProductScaf_parameterTensorEquiv_tmul
    (R : Type*) [CommRing R] [Algebra ℂ R] (M : σ × σ → ℂ)
    (r : R) (p : Polynomial ℂ) :
    IntersectionProductScaf_parameterTensorEquiv R M
      (TensorProduct.tmul ℂ r
        (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) p)) =
      algebraMap (Polynomial R)
        (Localization.Away ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ R)))
        (r • p.map (algebraMap ℂ R)) := by
  simp [IntersectionProductScaf_parameterTensorEquiv,
    IsLocalization.ringEquivOfRingEquiv_eq]

#print axioms IntersectionProductScaf_parameterTensorEquiv_tmul

/-- Extend normalized cone coordinates by the translation parameter and invert its determinant. -/
def IntersectionProductScaf_familyChartConeMap
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    Localization.Away ((IntersectionProductScaf_lineDet M).map
      (algebraMap ℂ ((a3s_CX X).T j))) →+*
      Localization.Away ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
        ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j)))) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  exact IsLocalization.Away.map _ _ (Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
    ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j)))

/-- Every component of the localized chart ideal lifts to its normalized cone ideal. -/
theorem IntersectionProductScaf_familyChartConeMap_minimalPrime
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    ∀ I P : Ideal (Localization.Away ((IntersectionProductScaf_lineDet M).map
      (algebraMap ℂ ((a3s_CX X).T j)))), P ∈ I.minimalPrimes →
      ∃ Q ∈ (Ideal.map (IntersectionProductScaf_familyChartConeMap X M j hj) I).minimalPrimes,
        Q.comap (IntersectionProductScaf_familyChartConeMap X M j hj) = P := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  intro I P hP
  exact IntersectionProductScaf_chart_polynomial_away_minimalPrime (a3s_CX X) j hj _ I P hP

#print axioms IntersectionProductScaf_familyChartConeMap_minimalPrime

/-- The family cone map applies normalized cone coordinates coefficientwise to parameter polynomials. -/
theorem IntersectionProductScaf_familyChartConeMap_algebraMap
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left))
    (F : Polynomial ((a3s_CX X).T j)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    IntersectionProductScaf_familyChartConeMap X M j hj (algebraMap _ _ F) =
      algebraMap _ _ ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj)) F) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  dsimp only [IntersectionProductScaf_familyChartConeMap]
  rw [IsLocalization.Away.map, IsLocalization.map_eq]

#print axioms IntersectionProductScaf_familyChartConeMap_algebraMap

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The actual family chart ideal extends to the homogeneous translated ideal on the localized cone. -/
theorem IntersectionProductScaf_familyChartConeMap_ideal
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left))
    (ℓ : Matrix σ (Fin (a3s_N X + 1)) ℂ)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ ℂ)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    Ideal.map (IntersectionProductScaf_familyChartConeMap X M j hj)
      (Ideal.map (algebraMap _ _)
        (Ideal.map (Polynomial.mapRingHom (((a3s_CX X).θ j).comp (a3r_lin ℓ).toRingHom))
          (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom I))) =
      Ideal.map (algebraMap _ _)
        (Ideal.map (Polynomial.mapRingHom
          ((algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)).comp
            ((Ideal.Quotient.mk _).comp (a3r_lin ℓ).toRingHom)))
          (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom I)) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  let L := Localization.Away ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
    ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j))))
  calc
    _ = Ideal.map (algebraMap (Polynomial (a3t_Ax (a3s_CX X) j)) L)
        (Ideal.map ((Polynomial.mapRingHom
          ((a3t_phi (a3s_CX X) j hj).comp
            (((a3s_CX X).θ j).comp (a3r_lin ℓ).toRingHom))).comp
              (IntersectionProductScaf_substLine0 M).toRingHom) I) := by
      simp only [Ideal.map_map]
      apply congrArg (fun f : MvPolynomial σ ℂ →+* L => Ideal.map f I)
      apply RingHom.ext
      intro F
      simp only [RingHom.comp_apply]
      rw [IntersectionProductScaf_familyChartConeMap_algebraMap]
      change algebraMap _ _ (((IntersectionProductScaf_substLine0 M F).map
        (((a3s_CX X).θ j).comp (a3r_lin ℓ).toRingHom)).map
          (a3t_phi (a3s_CX X) j hj)) = _
      rw [Polynomial.map_map]
      rfl
    _ = _ := by
      rw [IntersectionProductScaf_chart_substLine0_ideal (a3s_CX X) j hj ℓ M I hI]
      simp only [Ideal.map_map]
      rfl

#print axioms IntersectionProductScaf_familyChartConeMap_ideal

/-- The normalized cone map preserves scalar polynomials in the family parameter. -/
theorem IntersectionProductScaf_familyChartConeMap_parameter
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left))
    (p : Polynomial ℂ) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    IntersectionProductScaf_familyChartConeMap X M j hj
      (algebraMap _ _ (p.map (algebraMap ℂ ((a3s_CX X).T j)))) =
      algebraMap _ _ (p.map (algebraMap ℂ (a3t_Ax (a3s_CX X) j))) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  have hc : (a3t_phi (a3s_CX X) j hj).comp (algebraMap ℂ ((a3s_CX X).T j)) =
      algebraMap ℂ (a3t_Ax (a3s_CX X) j) := by
    apply RingHom.ext
    intro c
    change a3t_phi (a3s_CX X) j hj ((a3s_CX X).θ j (MvPolynomial.C c)) = _
    rw [a3t_phi_θ]
    simp only [a3t_phiT, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rw [IntersectionProductScaf_familyChartConeMap_algebraMap]
  change algebraMap _ _ ((p.map (algebraMap ℂ ((a3s_CX X).T j))).map
    (a3t_phi (a3s_CX X) j hj)) = _
  rw [Polynomial.map_map, hc]

#print axioms IntersectionProductScaf_familyChartConeMap_parameter

/-- Contraction along the normalized cone map preserves the affine parameter contraction. -/
theorem IntersectionProductScaf_familyChartConeMap_parameter_comap
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    ∀ Q : Ideal (Localization.Away
      ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
        ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j))))),
      (Q.comap (IntersectionProductScaf_familyChartConeMap X M j hj)).comap
        ((algebraMap _ _).comp (Polynomial.mapRingHom (algebraMap ℂ ((a3s_CX X).T j)))) =
      Q.comap ((algebraMap _ _).comp
        (Polynomial.mapRingHom (algebraMap ℂ (a3t_Ax (a3s_CX X) j)))) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  intro Q
  ext p
  change IntersectionProductScaf_familyChartConeMap X M j hj
    (algebraMap _ _ (p.map (algebraMap ℂ ((a3s_CX X).T j)))) ∈ Q ↔ _
  rw [IntersectionProductScaf_familyChartConeMap_parameter]
  rfl

#print axioms IntersectionProductScaf_familyChartConeMap_parameter_comap

/-- Homogeneous cone component primes contract through both localizations to polynomial cone components. -/
theorem IntersectionProductScaf_familyChartCone_contracted_minimalPrime
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left))
    (ℓ : Matrix σ (Fin (a3s_N X + 1)) ℂ) (I : Ideal (MvPolynomial σ ℂ)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    ∀ Q : Ideal (Localization.Away
      ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
        ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j))))),
      Q ∈ (Ideal.map (algebraMap _ _)
        (Ideal.map (Polynomial.mapRingHom
          ((algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)).comp
            ((Ideal.Quotient.mk _).comp (a3r_lin ℓ).toRingHom)))
          (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom I))).minimalPrimes →
      Q.comap ((algebraMap _ _).comp
        (Polynomial.mapRingHom (algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)))) ∈
        (Ideal.map (Polynomial.mapRingHom ((Ideal.Quotient.mk _).comp (a3r_lin ℓ).toRingHom))
          (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom I)).minimalPrimes := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  intro Q hQ
  refine IntersectionProductScaf_double_away_polynomial_minimalPrime_comap
    (a3t_x (a3s_CX X) j) _ _ Q ?_
  let J := Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom I
  have hm : Ideal.map
      (Polynomial.mapRingHom (algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)))
      (Ideal.map (Polynomial.mapRingHom ((Ideal.Quotient.mk _).comp (a3r_lin ℓ).toRingHom)) J) =
      Ideal.map (Polynomial.mapRingHom
        ((algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)).comp
          ((Ideal.Quotient.mk _).comp (a3r_lin ℓ).toRingHom))) J := by
    rw [Ideal.map_map, Polynomial.mapRingHom_comp]
  rw [hm]
  exact hQ

#print axioms IntersectionProductScaf_familyChartCone_contracted_minimalPrime

/-- Contracted homogeneous cone primes avoid the translation determinant. -/
theorem IntersectionProductScaf_familyChartCone_contracted_det_not_mem
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    ∀ Q : Ideal (Localization.Away
      ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
        ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j))))),
      Q.IsPrime →
      (IntersectionProductScaf_lineDet M).map (algebraMap ℂ (a3t_A (a3s_CX X))) ∉
        Q.comap ((algebraMap _ _).comp
          (Polynomial.mapRingHom (algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)))) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  intro Q hQ
  letI := hQ
  change algebraMap _ _ (((IntersectionProductScaf_lineDet M).map
    (algebraMap ℂ (a3t_A (a3s_CX X)))).map
      (algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j))) ∉ Q
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [← IntersectionProductScaf_chart_parameterPolynomial_map
    (a3s_CX X) j hj (IntersectionProductScaf_lineDet M)]
  exact Ideal.notMem_of_isUnit Q (IsLocalization.Away.algebraMap_isUnit _)

#print axioms IntersectionProductScaf_familyChartCone_contracted_det_not_mem

/-- Forget the invertible translation parameter. -/
def IntersectionProductScaf_familyBase (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    IntersectionProductScaf_familyOpen Y M ⟶ Y :=
  Over.homMk (pullback.fst Y.hom (IntersectionProductScaf_parameterOver M).hom) rfl

/-- Forgetting the invertible affine parameter is an affine morphism. -/
instance IntersectionProductScaf_familyBase_affine (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    IsAffineHom (IntersectionProductScaf_familyBase Y M).left := by
  change IsAffineHom (pullback.fst Y.hom (IntersectionProductScaf_parameterOver M).hom)
  have hp : IsAffineHom (IntersectionProductScaf_parameterOver M).hom := by
    letI : IsAffine (IntersectionProductScaf_parameterOver M).left :=
      inferInstanceAs (IsAffine (Spec (.of (IntersectionProductScaf_lineRing M))))
    exact isAffineHom_of_isAffine _
  exact MorphismProperty.pullback_fst _ _ hp

#print axioms IntersectionProductScaf_familyBase_affine

/-- Reassociate a projection chart of the actual family as a base change of the original
projective chart along the parameter scheme. -/
def IntersectionProductScaf_familyChartBaseIso
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    (IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
      (IntersectionProductScaf_familyBase X M).left).X j ≅
        pullback ((a3s_CX X).κ j ≫ X.hom) (IntersectionProductScaf_parameterOver M).hom :=
  pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso X.hom
    (IntersectionProductScaf_parameterOver M).hom ((a3s_CX X).κ j)

/-- The reassociated family chart retains its original chart projection. -/
theorem IntersectionProductScaf_familyChartBaseIso_fst
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    (IntersectionProductScaf_familyChartBaseIso X M j).hom ≫
      pullback.fst _ _ =
        pullback.snd (IntersectionProductScaf_familyBase X M).left ((a3s_CX X).κ j) := by
  simp only [IntersectionProductScaf_familyChartBaseIso, Iso.trans_hom, Category.assoc,
    pullbackRightPullbackFstIso_hom_fst]
  exact pullbackSymmetry_hom_comp_fst _ _

#print axioms IntersectionProductScaf_familyChartBaseIso_fst

/-- The reassociated family chart retains its parameter projection. -/
theorem IntersectionProductScaf_familyChartBaseIso_snd
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    (IntersectionProductScaf_familyChartBaseIso X M j).hom ≫ pullback.snd _ _ =
      (IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).f j ≫
          pullback.snd X.hom (IntersectionProductScaf_parameterOver M).hom := by
  simp only [IntersectionProductScaf_familyChartBaseIso, Iso.trans_hom, Category.assoc,
    pullbackRightPullbackFstIso_hom_snd]
  have h := congrArg
    (fun f => f ≫ pullback.snd X.hom (IntersectionProductScaf_parameterOver M).hom)
    (pullbackSymmetry_hom_comp_snd (IntersectionProductScaf_familyBase X M).left
      ((a3s_CX X).κ j))
  simp only [Category.assoc] at h
  exact h

#print axioms IntersectionProductScaf_familyChartBaseIso_snd

/-- The actual family projection chart is the spectrum of the original chart ring tensored
with the determinant-invertible parameter ring. -/
def IntersectionProductScaf_familyChartTensorIso
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    (IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
      (IntersectionProductScaf_familyBase X M).left).X j ≅
        Spec (.of (TensorProduct ℂ ((a3s_CX X).T j) (IntersectionProductScaf_lineRing M))) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  have hp : (IntersectionProductScaf_parameterOver M).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (IntersectionProductScaf_lineRing M))) := by
    rw [IntersectionProductScaf_parameterOver_hom,
      IsScalarTower.algebraMap_eq ℂ (Polynomial ℂ) (IntersectionProductScaf_lineRing M)]
    rfl
  exact IntersectionProductScaf_familyChartBaseIso X M j ≪≫
    pullback.congrHom (a3h_κ_hom X j) hp ≪≫
      pullbackSpecIso ℂ ((a3s_CX X).T j) (IntersectionProductScaf_lineRing M)

/-- The tensor-product chart's first projection is the original projective chart projection. -/
theorem IntersectionProductScaf_familyChartTensorIso_fst
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    (IntersectionProductScaf_familyChartTensorIso X M j).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := ℂ)
          (A := (a3s_CX X).T j) (B := IntersectionProductScaf_lineRing M))) =
      pullback.snd (IntersectionProductScaf_familyBase X M).left ((a3s_CX X).κ j) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  dsimp only
  simp only [IntersectionProductScaf_familyChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, pullback.congrHom_hom]
  dsimp only [pullback.map]
  erw [pullback.lift_fst]
  simp only [Category.comp_id]
  exact IntersectionProductScaf_familyChartBaseIso_fst X M j

#print axioms IntersectionProductScaf_familyChartTensorIso_fst

/-- The tensor-product chart's second projection is the actual family parameter map. -/
theorem IntersectionProductScaf_familyChartTensorIso_snd
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    (IntersectionProductScaf_familyChartTensorIso X M j).hom ≫
      Spec.map (CommRingCat.ofHom
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := ℂ)
          (A := (a3s_CX X).T j) (B := IntersectionProductScaf_lineRing M)))) =
      (IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).f j ≫
          pullback.snd X.hom (IntersectionProductScaf_parameterOver M).hom := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  dsimp only
  simp only [IntersectionProductScaf_familyChartTensorIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom_hom]
  rw [pullbackSpecIso_hom_snd ℂ ((a3s_CX X).T j)
    (IntersectionProductScaf_lineRing M)]
  dsimp only [pullback.map]
  erw [pullback.lift_snd]
  simp only [Category.comp_id]
  exact IntersectionProductScaf_familyChartBaseIso_snd X M j

#print axioms IntersectionProductScaf_familyChartTensorIso_snd

/-- Tensor coordinates identify with global sections on the actual family projection chart. -/
def IntersectionProductScaf_familyChartSectionsEquiv
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    TensorProduct ℂ ((a3s_CX X).T j) (IntersectionProductScaf_lineRing M) ≃+*
      Γ((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).X j, ⊤) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  exact ((Scheme.ΓSpecIso (.of (TensorProduct ℂ ((a3s_CX X).T j)
    (IntersectionProductScaf_lineRing M)))).symm ≪≫
      asIso (IntersectionProductScaf_familyChartTensorIso X M j).hom.appTop).commRingCatIsoToRingEquiv

/-- The first tensor factor evaluates the original homogeneous coordinates on the family. -/
theorem IntersectionProductScaf_familyChartSectionsEquiv_coordinates
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (F : MvPolynomial (Fin (a3s_N X + 1)) ℂ) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    IntersectionProductScaf_familyChartSectionsEquiv X M j
      (Algebra.TensorProduct.includeLeftRingHom ((a3s_CX X).θ j F)) =
      IntersectionProductScaf_chartCoordinates X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left j F := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  change (IntersectionProductScaf_familyChartTensorIso X M j).hom.appTop
    ((Scheme.ΓSpecIso _).inv (Algebra.TensorProduct.includeLeftRingHom ((a3s_CX X).θ j F))) =
    (pullback.snd (IntersectionProductScaf_familyBase X M).left ((a3s_CX X).κ j)).appTop
      ((Scheme.ΓSpecIso _).inv ((a3s_CX X).θ j F))
  have h := a3m_appTop_comp_SpecMap
    (IntersectionProductScaf_familyChartTensorIso X M j).hom
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := ℂ)
      (A := (a3s_CX X).T j) (B := IntersectionProductScaf_lineRing M)))
    ((a3s_CX X).θ j F)
  rw [IntersectionProductScaf_familyChartTensorIso_fst] at h
  exact h.symm

#print axioms IntersectionProductScaf_familyChartSectionsEquiv_coordinates

/-- Polynomial functions of the translation parameter as sections of the open family. -/
def IntersectionProductScaf_familyParameterSections (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    Polynomial ℂ →+* Γ((IntersectionProductScaf_familyOpen Y M).left, ⊤) :=
  ((pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom).appTop.hom.comp
    (Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv.hom).comp
      (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M))

/-- The second tensor factor evaluates each parameter polynomial on the actual family chart. -/
theorem IntersectionProductScaf_familyChartSectionsEquiv_parameter
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) (p : Polynomial ℂ) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    IntersectionProductScaf_familyChartSectionsEquiv X M j
      (Algebra.TensorProduct.includeRight
        (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) p)) =
      ((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).f j).appTop
          (IntersectionProductScaf_familyParameterSections X M p) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  change (IntersectionProductScaf_familyChartTensorIso X M j).hom.appTop
    ((Scheme.ΓSpecIso _).inv (Algebra.TensorProduct.includeRight
      (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) p))) = _
  have h := a3m_appTop_comp_SpecMap
    (IntersectionProductScaf_familyChartTensorIso X M j).hom
    (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight (R := ℂ)
        (A := (a3s_CX X).T j) (B := IntersectionProductScaf_lineRing M))))
    (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) p)
  rw [IntersectionProductScaf_familyChartTensorIso_snd] at h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h.symm

#print axioms IntersectionProductScaf_familyChartSectionsEquiv_parameter

/-- The actual projection chart has the determinant-localized polynomial ring as its section ring. -/
def IntersectionProductScaf_familyChartPolynomialSectionsEquiv
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    Localization.Away ((IntersectionProductScaf_lineDet M).map
        (algebraMap ℂ ((a3s_CX X).T j))) ≃+*
      Γ((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).X j, ⊤) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  exact (IntersectionProductScaf_parameterTensorEquiv ((a3s_CX X).T j) M).symm.trans
    (IntersectionProductScaf_familyChartSectionsEquiv X M j)

/-- Localized constant polynomials give the original homogeneous coordinate sections. -/
theorem IntersectionProductScaf_familyChartPolynomialSectionsEquiv_coordinates
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (F : MvPolynomial (Fin (a3s_N X + 1)) ℂ) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j
      (algebraMap _ _ (Polynomial.C ((a3s_CX X).θ j F))) =
      IntersectionProductScaf_chartCoordinates X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left j F := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  have h := IntersectionProductScaf_parameterTensorEquiv_tmul
    ((a3s_CX X).T j) M ((a3s_CX X).θ j F) 1
  simp only [map_one, Polynomial.map_one, Polynomial.smul_eq_C_mul, mul_one] at h
  change IntersectionProductScaf_familyChartSectionsEquiv X M j
    ((IntersectionProductScaf_parameterTensorEquiv ((a3s_CX X).T j) M).symm _) = _
  rw [← h, RingEquiv.symm_apply_apply]
  exact IntersectionProductScaf_familyChartSectionsEquiv_coordinates X M j F

#print axioms IntersectionProductScaf_familyChartPolynomialSectionsEquiv_coordinates

/-- Localized scalar parameter polynomials give the actual parameter sections of the chart. -/
theorem IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) (p : Polynomial ℂ) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j
      (algebraMap _ _ (p.map (algebraMap ℂ ((a3s_CX X).T j)))) =
      ((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).f j).appTop
          (IntersectionProductScaf_familyParameterSections X M p) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  have h := IntersectionProductScaf_parameterTensorEquiv_tmul
    ((a3s_CX X).T j) M 1 p
  simp only [one_smul] at h
  change IntersectionProductScaf_familyChartSectionsEquiv X M j
    ((IntersectionProductScaf_parameterTensorEquiv ((a3s_CX X).T j) M).symm _) = _
  rw [← h, RingEquiv.symm_apply_apply]
  exact IntersectionProductScaf_familyChartSectionsEquiv_parameter X M j p

#print axioms IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter

/-- Polynomial evaluation in actual family sections factors through the localized chart ring. -/
theorem IntersectionProductScaf_familyChartPolynomialSectionsEquiv_evaluation
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom.comp
      ((algebraMap _ _).comp (Polynomial.mapRingHom ((a3s_CX X).θ j))) =
      Polynomial.eval₂RingHom
        (IntersectionProductScaf_chartCoordinates X (IntersectionProductScaf_familyOpen X M)
          (IntersectionProductScaf_familyBase X M).left j)
        (((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
          (IntersectionProductScaf_familyBase X M).left).f j).appTop
            (IntersectionProductScaf_familyParameterSections X M Polynomial.X)) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  refine Polynomial.ringHom_ext (fun F => ?_) ?_
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact IntersectionProductScaf_familyChartPolynomialSectionsEquiv_coordinates X M j F
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have h := IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter X M j
      Polynomial.X
    simp only [Polynomial.map_X] at h
    exact h

#print axioms IntersectionProductScaf_familyChartPolynomialSectionsEquiv_evaluation

/-- Minimal primes of evaluated family equations contract to the explicit localized chart ideal. -/
theorem IntersectionProductScaf_familyChartPolynomialSectionsEquiv_minimalPrime
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (I : Ideal (Polynomial (MvPolynomial (Fin (a3s_N X + 1)) ℂ)))
    (P : Ideal Γ((IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left).X j, ⊤))
    (hP : P ∈ (Ideal.map
      (Polynomial.eval₂RingHom
        (IntersectionProductScaf_chartCoordinates X (IntersectionProductScaf_familyOpen X M)
          (IntersectionProductScaf_familyBase X M).left j)
        (((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
          (IntersectionProductScaf_familyBase X M).left).f j).appTop
            (IntersectionProductScaf_familyParameterSections X M Polynomial.X))) I).minimalPrimes) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    P.comap (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom ∈
      (Ideal.map (algebraMap _ _)
        (Ideal.map (Polynomial.mapRingHom ((a3s_CX X).θ j)) I)).minimalPrimes := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  let e := IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j
  have h := Ideal.minimalPrimes_comap_of_surjective (f := e.toRingHom) e.surjective hP
  rw [← IntersectionProductScaf_familyChartPolynomialSectionsEquiv_evaluation X M j,
    ← Ideal.map_map, ← Ideal.map_map] at h
  rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at h
  exact h

#print axioms IntersectionProductScaf_familyChartPolynomialSectionsEquiv_minimalPrime

/-- Parameter contractions are unchanged by the explicit localized chart-section equivalence. -/
theorem IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter_comap
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (P : Ideal Γ((IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left).X j, ⊤)) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    (P.comap (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom).comap
      ((algebraMap _ _).comp (Polynomial.mapRingHom (algebraMap ℂ ((a3s_CX X).T j)))) =
      P.comap (((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
        (IntersectionProductScaf_familyBase X M).left).f j).appTop.hom.comp
          (IntersectionProductScaf_familyParameterSections X M)) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  ext p
  change IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j
    (algebraMap _ _ (p.map (algebraMap ℂ ((a3s_CX X).T j)))) ∈ P ↔ _
  rw [IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter]
  rfl

#print axioms IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter_comap

/-- Constants in the family parameter ring have the given complex scalar action. -/
theorem IntersectionProductScaf_familyParameterSections_C
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) (c : ℂ) :
    IntersectionProductScaf_familyParameterSections Y M (Polynomial.C c) =
      IntersectionProductScaf_complexScalars (IntersectionProductScaf_familyOpen Y M) c := by
  change (pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom).appTop
      ((Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv
        (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) (Polynomial.C c))) =
    (pullback.fst Y.hom (IntersectionProductScaf_parameterOver M).hom ≫ Y.hom).appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  rw [pullback.condition, IntersectionProductScaf_parameterOver_hom,
    a3m_appTop_comp_SpecMap]
  rfl

#print axioms IntersectionProductScaf_familyParameterSections_C

/-- The parameter contraction of a chart's global-section prime is the parameter prime of
the actual family point. -/
theorem IntersectionProductScaf_familyParameterSections_comap
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) {V : Scheme}
    (g : V ⟶ (IntersectionProductScaf_familyOpen Y M).left) (x : V) :
    ((V.toSpecΓ x).asIdeal).comap
      (g.appTop.hom.comp (IntersectionProductScaf_familyParameterSections Y M)) =
    ((pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom (g x)).asIdeal).comap
      (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)) := by
  let f := g ≫ pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom
  have he : g.appTop.hom.comp (IntersectionProductScaf_familyParameterSections Y M) =
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv.hom).comp
        (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)) := by
    apply RingHom.ext
    intro r
    exact (a3m_appTop_comp_apply g
      (pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom) _).symm
  rw [he, ← Ideal.comap_comap, IntersectionProductScaf_spec_sections_prime]
  rfl

#print axioms IntersectionProductScaf_familyParameterSections_comap

/-- Trivial parameter contraction on any source chart implies domination of the translation
parameter by its image in the family. -/
theorem IntersectionProductScaf_familyInclusion_generic_of_section_comap
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) {V : Scheme}
    (g : V ⟶ (IntersectionProductScaf_familyOpen Y M).left) (x : V)
    (hx : ((V.toSpecΓ x).asIdeal).comap
      (g.appTop.hom.comp (IntersectionProductScaf_familyParameterSections Y M)) = ⊥) :
    a3n_h Y ((IntersectionProductScaf_familyInclusion Y M).left (g x)) =
      genericPoint (g3c_P 1) := by
  apply IntersectionProductScaf_familyInclusion_parameter_generic_of_comap
  rwa [IntersectionProductScaf_familyParameterSections_comap] at hx

#print axioms IntersectionProductScaf_familyInclusion_generic_of_section_comap

/-- Trivial parameter contraction of a lifted cone prime gives domination of the actual family point. -/
theorem IntersectionProductScaf_familyInclusion_generic_of_cone_comap
    (M : σ × σ → ℂ) (j : Fin (a3s_N X + 1))
    (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left))
    (x : (IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
      (IntersectionProductScaf_familyBase X M).left).X j) :
    letI : Algebra ℂ ((a3s_CX X).T j) :=
      (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
    ∀ Q : Ideal (Localization.Away
      ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
        ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j))))),
      Q.comap (IntersectionProductScaf_familyChartConeMap X M j hj) =
        (((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
          (IntersectionProductScaf_familyBase X M).left).X j).toSpecΓ x).asIdeal.comap
            (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom →
      Q.comap ((algebraMap _ _).comp
        (Polynomial.mapRingHom (algebraMap ℂ (a3t_Ax (a3s_CX X) j)))) = ⊥ →
      a3n_h X ((IntersectionProductScaf_familyInclusion X M).left
        ((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
          (IntersectionProductScaf_familyBase X M).left).f j x)) = genericPoint (g3c_P 1) := by
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  intro Q hQP hpar
  apply IntersectionProductScaf_familyInclusion_generic_of_section_comap X M
    ((IntersectionProductScaf_projectionCover X (IntersectionProductScaf_familyOpen X M)
      (IntersectionProductScaf_familyBase X M).left).f j) x
  have h := IntersectionProductScaf_familyChartConeMap_parameter_comap X M j hj Q
  rw [hQP, IntersectionProductScaf_familyChartPolynomialSectionsEquiv_parameter_comap] at h
  exact h.trans hpar

#print axioms IntersectionProductScaf_familyInclusion_generic_of_cone_comap

/-- The polynomial translation matrix as global sections of the open family. -/
def IntersectionProductScaf_familyMatrix (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    Matrix σ σ Γ((IntersectionProductScaf_familyOpen Y M).left, ⊤) :=
  ((pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom).appTop.hom.comp
    (Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv.hom).mapMatrix
      (IntersectionProductScaf_localLineMatrix M)

/-- The global translation matrix is invertible on the open family. -/
theorem IntersectionProductScaf_familyMatrix_det (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    IsUnit (IntersectionProductScaf_familyMatrix Y M).det := by
  have hlocal := IntersectionProductScaf_localLineMatrix_det M
  change IsUnit (@Matrix.det σ (Classical.decEq σ) _ _ _
    (IntersectionProductScaf_localLineMatrix M)) at hlocal
  have hd : Classical.decEq σ = (inferInstance : DecidableEq σ) := Subsingleton.elim _ _
  rw [hd] at hlocal
  erw [IntersectionProductScaf_familyMatrix, ← RingHom.map_det]
  exact hlocal.map _

/-- Restricting the global translation matrix to a section evaluates its parameter. -/
theorem IntersectionProductScaf_familySection_matrix {τ : Type} [Fintype τ] (Y : Over (Spec ↧ℂ))
    (M : τ × τ → ℂ) (c : ℂ)
    (hc : IsUnit ((IntersectionProductScaf_lineDet M).eval c)) :
    (IntersectionProductScaf_familySection Y M c hc).appTop.hom.mapMatrix
        (IntersectionProductScaf_familyMatrix Y M) =
      (Y.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom).mapMatrix
        ((Polynomial.evalRingHom c).mapMatrix (IntersectionProductScaf_lineMatrix M)) := by
  ext i j
  change (IntersectionProductScaf_familySection Y M c hc).appTop
    ((pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom).appTop
      ((Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv
        (IntersectionProductScaf_localLineMatrix M i j))) = _
  erw [← a3m_appTop_comp_apply, IntersectionProductScaf_familySection,
    pullback.lift_snd, a3m_appTop_comp_SpecMap]
  change Y.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv
      (IntersectionProductScaf_lineEval M c hc
        (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)
          (IntersectionProductScaf_lineMatrix M i j)))) =
    Y.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv
      ((Polynomial.evalRingHom c) (IntersectionProductScaf_lineMatrix M i j)))
  rw [show IntersectionProductScaf_lineEval M c hc
      (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)
        (IntersectionProductScaf_lineMatrix M i j)) =
      (Polynomial.evalRingHom c) (IntersectionProductScaf_lineMatrix M i j) from
    IsLocalization.Away.lift_eq (IntersectionProductScaf_lineDet M) hc _]

/-- At parameter zero the global family matrix restricts to the identity. -/
theorem IntersectionProductScaf_familySection_matrix_zero {τ : Type} [Fintype τ] (Y : Over (Spec ↧ℂ))
    (M : τ × τ → ℂ) :
    (IntersectionProductScaf_familySection Y M 0 (by
      rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one)).appTop.hom.mapMatrix
        (IntersectionProductScaf_familyMatrix Y M) = 1 := by
  rw [IntersectionProductScaf_familySection_matrix]
  exact (congrArg
    (Y.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom).mapMatrix
    (IntersectionProductScaf_lineMatrix_zero M)).trans (map_one _)

#print axioms IntersectionProductScaf_familySection_matrix
#print axioms IntersectionProductScaf_familySection_matrix_zero

instance IntersectionProductScaf_familyOpen_noetherian (Y : Over (Spec ↧ℂ))
    [IsProper Y.hom] (M : σ × σ → ℂ) :
    NoetherianSpace (IntersectionProductScaf_familyOpen Y M).left :=
  (IntersectionProductScaf_familyInclusion Y M).left.isOpenEmbedding.isInducing.noetherianSpace

instance IntersectionProductScaf_familyOpen_lft (Y : Over (Spec ↧ℂ))
    [LocallyOfFiniteType Y.hom] (M : σ × σ → ℂ) :
    LocallyOfFiniteType (IntersectionProductScaf_familyOpen Y M).hom := by
  rw [← (IntersectionProductScaf_familyInclusion Y M).w]
  infer_instance

variable (M : Fin (n + 1) × Fin (n + 1) → ℂ)

/-- The inverse-translation map on the open one-parameter family. -/
def IntersectionProductScaf_familyMap₀ :
    IntersectionProductScaf_familyOpen X M ⟶ a3h_PnO n :=
  IntersectionProductScaf_translatedProjection X hfin
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    (IntersectionProductScaf_familyMatrix X M) (IntersectionProductScaf_familyMatrix_det X M)

/-- The translated projective coordinates with both parameters retained in the source. -/
def IntersectionProductScaf_squareMapToProjective :
    IntersectionProductScaf_familyOpen (a3n_T X) M ⟶ a3h_PnO n :=
  IntersectionProductScaf_translatedProjection X hfin
    (IntersectionProductScaf_familyOpen (a3n_T X) M)
    ((IntersectionProductScaf_familyBase (a3n_T X) M).left ≫ (a3n_q X).left)
    (IntersectionProductScaf_familyMatrix (a3n_T X) M)
    (IntersectionProductScaf_familyMatrix_det (a3n_T X) M)

/-- Projection to the original parameter on the open two-parameter family. -/
def IntersectionProductScaf_originalParameter :
    IntersectionProductScaf_familyOpen (a3n_T X) M ⟶ a3n_P1 :=
  IntersectionProductScaf_familyBase (a3n_T X) M ≫
    Over.homMk (a3n_p X) pullback.condition.symm

/-- The inverse-translation map fixes the original parameter. -/
def IntersectionProductScaf_familyMap₁ :
    IntersectionProductScaf_familyOpen (a3n_T X) M ⟶ a3n_T (a3h_PnO n) :=
  Over.homMk
    (pullback.lift (IntersectionProductScaf_squareMapToProjective X hfin M).left
      (IntersectionProductScaf_originalParameter X M).left
      ((IntersectionProductScaf_squareMapToProjective X hfin M).w.trans
        (IntersectionProductScaf_originalParameter X M).w.symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans
      (IntersectionProductScaf_squareMapToProjective X hfin M).w)

/-- The one-parameter inverse-image cycle, extended through the open immersion. -/
def IntersectionProductScaf_theta₀ (c : AlgebraicCycle (a3h_PnO n).left ℚ) :
    AlgebraicCycle (a3n_T X).left ℚ :=
  IntersectionProductScaf_openFamilyCycle (IntersectionProductScaf_familyInclusion X M)
    (IntersectionProductScaf_familyMap₀ X hfin M) c

/-- The two-parameter inverse-image cycle, extended through the open immersion. -/
def IntersectionProductScaf_theta₁ (c : AlgebraicCycle (a3n_T (a3h_PnO n)).left ℚ) :
    AlgebraicCycle (a3n_T (a3n_T X)).left ℚ :=
  IntersectionProductScaf_openFamilyCycle (IntersectionProductScaf_familyInclusion (a3n_T X) M)
    (IntersectionProductScaf_familyMap₁ X hfin M) c

section FamilyEquations

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The open line family's complex sections are evaluations of the explicit translated polynomials. -/
theorem IntersectionProductScaf_familySections_substLine0 (j : Fin (a3s_N X + 1)) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    let f := (IntersectionProductScaf_chartCoordinates X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left j).comp
        (a3r_lin (a3r_mat a)).toRingHom
    IntersectionProductScaf_translatedComplexSections X (a := a)
        (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
        (IntersectionProductScaf_familyMatrix X M) j =
      (Polynomial.eval₂RingHom f
        ((C.f j).appTop (IntersectionProductScaf_familyParameterSections X M Polynomial.X))).comp
          (IntersectionProductScaf_substLine0 M).toRingHom := by
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  let f := (IntersectionProductScaf_chartCoordinates X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left j).comp
      (a3r_lin (a3r_mat a)).toRingHom
  let t := (C.f j).appTop.hom.comp (IntersectionProductScaf_familyParameterSections X M)
  dsimp only
  rw [IntersectionProductScaf_translatedComplexSections_matrix X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    (IntersectionProductScaf_familyMatrix X M) (Over.w (IntersectionProductScaf_familyBase X M))]
  change IntersectionProductScaf_matrixSections
    (t.mapMatrix (IntersectionProductScaf_lineMatrix M)) f =
      (Polynomial.eval₂RingHom f (t Polynomial.X)).comp
        (IntersectionProductScaf_substLine0 M).toRingHom
  apply IntersectionProductScaf_matrixSections_substLine0
  intro c
  change (C.f j).appTop (IntersectionProductScaf_familyParameterSections X M (Polynomial.C c)) =
    IntersectionProductScaf_chartCoordinates X (IntersectionProductScaf_familyOpen X M)
      (IntersectionProductScaf_familyBase X M).left j
      (a3r_lin (a3r_mat a) (MvPolynomial.C c))
  rw [IntersectionProductScaf_familyParameterSections_C, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq]
  rw [IntersectionProductScaf_chartCoordinates_scalar X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    (Over.w (IntersectionProductScaf_familyBase X M))]
  change (C.f j).appTop ((IntersectionProductScaf_familyOpen X M).hom.appTop
    ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
    (C.f j ≫ (IntersectionProductScaf_familyOpen X M).hom).appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  exact (a3m_appTop_comp_apply _ _ _).symm

#print axioms IntersectionProductScaf_familySections_substLine0

/-- Affine chart components of the open line family are the minimal primes of its evaluated
polynomial translation ideal. -/
theorem IntersectionProductScaf_familyChart_minimalPrimes
    (z : (a3h_PnO n).left) (j : Fin (a3s_N X + 1)) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    let f := (IntersectionProductScaf_chartCoordinates X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left j).comp
        (a3r_lin (a3r_mat a)).toRingHom
    (((ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z).comap
      (C.f j)).ideal ⟨⊤, isAffineOpen_top _⟩).minimalPrimes =
      (Ideal.map (Polynomial.eval₂RingHom f
        ((C.f j).appTop (IntersectionProductScaf_familyParameterSections X M Polynomial.X)))
          (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
            ((a3m_projCharts n).prime z))).minimalPrimes := by
  have h := congrArg (fun I => I.minimalPrimes)
    (IntersectionProductScaf_translatedProjection_chart_radical X hfin
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
      (IntersectionProductScaf_familyMatrix X M) (IntersectionProductScaf_familyMatrix_det X M) z j)
  simp only [Ideal.radical_minimalPrimes] at h
  rw [IntersectionProductScaf_familySections_substLine0 X M j, ← Ideal.map_map] at h
  exact h

#print axioms IntersectionProductScaf_familyChart_minimalPrimes

/-- Each prime line-family member is represented by a minimal prime of the evaluated
translation ideal on an affine projection chart. -/
theorem IntersectionProductScaf_theta₀_single_chart_component
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z
    ∃ (j : Fin (a3s_N X + 1))
      (v : Spec (.of (Γ(C.X j, ⊤) ⧸ ((I.comap (C.f j)).ideal
        ⟨⊤, isAffineOpen_top _⟩)))),
      (IntersectionProductScaf_familyInclusion X M).left
        (C.f j ((I.comap (C.f j)).subschemeι
          ((I.comap (C.f j)).subschemeCover.f ⟨⊤, isAffineOpen_top _⟩ v))) = w ∧
      v.asIdeal.comap (Ideal.Quotient.mk _) ∈
        (Ideal.map (Polynomial.eval₂RingHom
          ((IntersectionProductScaf_chartCoordinates X
            (IntersectionProductScaf_familyOpen X M)
            (IntersectionProductScaf_familyBase X M).left j).comp
            (a3r_lin (a3r_mat a)).toRingHom)
          ((C.f j).appTop (IntersectionProductScaf_familyParameterSections X M Polynomial.X)))
            (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
              ((a3m_projCharts n).prime z))).minimalPrimes := by
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z
  obtain ⟨u, huw, hu⟩ := (IntersectionProductScaf_openFamilyCycle_single_support
    (IntersectionProductScaf_familyInclusion X M)
    (IntersectionProductScaf_familyMap₀ X hfin M) z w).mp hw
  obtain ⟨x, hx⟩ := C.covers (I.subschemeι u)
  let j := C.idx (I.subschemeι u)
  letI : IsOpenImmersion (C.f j) := C.map_prop j
  obtain ⟨v, hvx, hv⟩ := IntersectionProductScaf_comap_component I (C.f j) u hu x hx
  obtain ⟨p, hpv, hp⟩ := IntersectionProductScaf_subscheme_component_on_affine
    (I.comap (C.f j)) ⟨⊤, isAffineOpen_top _⟩ v hv (by trivial)
  refine ⟨j, p, ?_, ?_⟩
  · rw [hpv, hvx, hx]
    exact huw
  · rw [← IntersectionProductScaf_familyChart_minimalPrimes X hfin M z j]
    exact hp

#print axioms IntersectionProductScaf_theta₀_single_chart_component

/-- The affine coordinate prime of a line-family component is minimal over the evaluated
translation ideal. -/
theorem IntersectionProductScaf_theta₀_single_coordinate_prime
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      ((C.X j).toSpecΓ x).asIdeal ∈
        (Ideal.map (Polynomial.eval₂RingHom
          ((IntersectionProductScaf_chartCoordinates X
            (IntersectionProductScaf_familyOpen X M)
            (IntersectionProductScaf_familyBase X M).left j).comp
            (a3r_lin (a3r_mat a)).toRingHom)
          ((C.f j).appTop (IntersectionProductScaf_familyParameterSections X M Polynomial.X)))
            (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
              ((a3m_projCharts n).prime z))).minimalPrimes := by
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z
  obtain ⟨u, huw, hu⟩ := (IntersectionProductScaf_openFamilyCycle_single_support
    (IntersectionProductScaf_familyInclusion X M)
    (IntersectionProductScaf_familyMap₀ X hfin M) z w).mp hw
  obtain ⟨x, hx⟩ := C.covers (I.subschemeι u)
  let j := C.idx (I.subschemeι u)
  letI : IsOpenImmersion (C.f j) := C.map_prop j
  obtain ⟨v, hvx, hv⟩ := IntersectionProductScaf_comap_component I (C.f j) u hu x hx
  refine ⟨j, x, (congrArg (IntersectionProductScaf_familyInclusion X M).left hx).trans huw, ?_⟩
  rw [← IntersectionProductScaf_familyChart_minimalPrimes X hfin M z j, ← hvx]
  exact IntersectionProductScaf_affine_subscheme_component (I.comap (C.f j)) v hv

#print axioms IntersectionProductScaf_theta₀_single_coordinate_prime

/-- Actual prime line-family members are represented by minimal primes in localized chart polynomials. -/
theorem IntersectionProductScaf_theta₀_single_localized_chart_prime
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      (letI : Algebra ℂ ((a3s_CX X).T j) :=
        (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
       (((C.X j).toSpecΓ x).asIdeal.comap
         (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom) ∈
         (Ideal.map (algebraMap _ _)
           (Ideal.map (Polynomial.mapRingHom
             (((a3s_CX X).θ j).comp (a3r_lin (a3r_mat a)).toRingHom))
             (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
               ((a3m_projCharts n).prime z)))).minimalPrimes) := by
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  obtain ⟨j, x, hx, hP⟩ := IntersectionProductScaf_theta₀_single_coordinate_prime X hfin M z w hw
  refine ⟨j, x, hx, ?_⟩
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  let f := IntersectionProductScaf_chartCoordinates X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left j
  let t := (C.f j).appTop (IntersectionProductScaf_familyParameterSections X M Polynomial.X)
  let l := (a3r_lin (a3r_mat a)).toRingHom
  let J := Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
    ((a3m_projCharts n).prime z)
  have heval : (Polynomial.eval₂RingHom f t).comp (Polynomial.mapRingHom l) =
      Polynomial.eval₂RingHom (f.comp l) t := by
    apply RingHom.ext
    intro F
    exact Polynomial.eval₂_map l f t
  have hP' : ((C.X j).toSpecΓ x).asIdeal ∈
      (Ideal.map (Polynomial.eval₂RingHom f t) (Ideal.map (Polynomial.mapRingHom l) J)).minimalPrimes := by
    rw [Ideal.map_map, heval]
    exact hP
  have h := IntersectionProductScaf_familyChartPolynomialSectionsEquiv_minimalPrime X M j
    (Ideal.map (Polynomial.mapRingHom l) J) ((C.X j).toSpecΓ x).asIdeal hP'
  have hm : Ideal.map (Polynomial.mapRingHom ((a3s_CX X).θ j))
      (Ideal.map (Polynomial.mapRingHom l) J) =
      Ideal.map (Polynomial.mapRingHom (((a3s_CX X).θ j).comp l)) J := by
    rw [Ideal.map_map, Polynomial.mapRingHom_comp]
  rw [hm] at h
  exact h

#print axioms IntersectionProductScaf_theta₀_single_localized_chart_prime

/-- Actual prime line-family members lift to minimal primes of their normalized cone equations. -/
theorem IntersectionProductScaf_theta₀_single_normalized_cone_prime
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j)
      (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left)),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      (letI : Algebra ℂ ((a3s_CX X).T j) :=
        (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
       ∃ Q ∈ (Ideal.map (IntersectionProductScaf_familyChartConeMap X M j hj)
         (Ideal.map (algebraMap _ _)
           (Ideal.map (Polynomial.mapRingHom
             (((a3s_CX X).θ j).comp (a3r_lin (a3r_mat a)).toRingHom))
             (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
               ((a3m_projCharts n).prime z))))).minimalPrimes,
         Q.comap (IntersectionProductScaf_familyChartConeMap X M j hj) =
           ((C.X j).toSpecΓ x).asIdeal.comap
             (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom) := by
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  obtain ⟨j, x, hx, hP⟩ :=
    IntersectionProductScaf_theta₀_single_localized_chart_prime X hfin M z w hw
  have hj := IntersectionProductScaf_chart_coordinate_not_mem (a3s_CX X) j
    ((pullback.snd (IntersectionProductScaf_familyBase X M).left ((a3s_CX X).κ j)) x)
  refine ⟨j, x, hj, hx, ?_⟩
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  exact IntersectionProductScaf_familyChartConeMap_minimalPrime X M j hj _ _ hP

#print axioms IntersectionProductScaf_theta₀_single_normalized_cone_prime

/-- Actual prime line-family members lift to minimal primes of the homogeneous translated cone ideal. -/
theorem IntersectionProductScaf_theta₀_single_homogeneous_cone_prime
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j)
      (hj : MvPolynomial.X j ∉ (a3s_CX X).prime (genericPoint X.left)),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      (letI : Algebra ℂ ((a3s_CX X).T j) :=
        (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
       ∃ Q : Ideal (Localization.Away
         ((Polynomial.mapRingHom (a3t_phi (a3s_CX X) j hj))
           ((IntersectionProductScaf_lineDet M).map (algebraMap ℂ ((a3s_CX X).T j))))),
         Q ∈ (Ideal.map (algebraMap _ _)
         (Ideal.map (Polynomial.mapRingHom
           ((algebraMap (a3t_A (a3s_CX X)) (a3t_Ax (a3s_CX X) j)).comp
             ((Ideal.Quotient.mk _).comp (a3r_lin (a3r_mat a)).toRingHom)))
           (Ideal.map (IntersectionProductScaf_substLine0 M).toRingHom
             ((a3m_projCharts n).prime z)))).minimalPrimes ∧
         Q.comap (IntersectionProductScaf_familyChartConeMap X M j hj) =
           ((C.X j).toSpecΓ x).asIdeal.comap
             (IntersectionProductScaf_familyChartPolynomialSectionsEquiv X M j).toRingHom) := by
  obtain ⟨j, x, hj, hx, Q, hQ, hQP⟩ :=
    IntersectionProductScaf_theta₀_single_normalized_cone_prime X hfin M z w hw
  letI : Algebra ℂ ((a3s_CX X).T j) :=
    (((a3s_CX X).θ j).comp MvPolynomial.C).toAlgebra
  refine ⟨j, x, hj, hx, Q, ?_, hQP⟩
  rw [IntersectionProductScaf_familyChartConeMap_ideal X M j hj (a3r_mat a)
    ((a3m_projCharts n).prime z) ((a3m_projCharts n).isHomogeneous_prime z)] at hQ
  exact hQ

#print axioms IntersectionProductScaf_theta₀_single_homogeneous_cone_prime

/-- Every member of the explicit prime line family has a source-chart representative
where the input's universal homogeneous equations have nonunit translated germs. -/
theorem IntersectionProductScaf_theta₀_single_equations
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      ∀ (F : UniversalRing n) (d : ℕ), 0 < d → F ∈ UniversalGrading n d →
        F ∈ (pullback.snd (terminal.from (Spec ↧ℂ))
          (terminal.from (g3c_P n)) z).asHomogeneousIdeal →
        ¬ IsUnit ((C.X j).presheaf.germ ⊤ x (by trivial)
          (IntersectionProductScaf_translatedSections X (a := a)
            (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
            (IntersectionProductScaf_familyMatrix X M) j F)) := by
  obtain ⟨u, hu, _⟩ := (IntersectionProductScaf_openFamilyCycle_single_support
    (IntersectionProductScaf_familyInclusion X M)
    (IntersectionProductScaf_familyMap₀ X hfin M) z w).mp hw
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  let v := (ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z).subschemeι u
  obtain ⟨x, hx⟩ := C.covers v
  refine ⟨C.idx v, x, ?_, ?_⟩
  · exact (congrArg (IntersectionProductScaf_familyInclusion X M).left hx).trans hu
  · intro F d hd hF hz
    exact IntersectionProductScaf_translatedProjection_inverseIdeal_equation X hfin
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
      (IntersectionProductScaf_familyMatrix X M) (IntersectionProductScaf_familyMatrix_det X M)
      z u (C.idx v) x hx F d hd hF hz

#print axioms IntersectionProductScaf_theta₀_single_equations

/-- Prime line-family members satisfy all complex homogeneous equations on a source chart. -/
theorem IntersectionProductScaf_theta₀_single_complex_equations
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      ∀ (F : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ), F.IsHomogeneous d →
        F ∈ (a3m_projCharts n).prime z →
          ¬ IsUnit ((C.X j).presheaf.germ ⊤ x (by trivial)
            (IntersectionProductScaf_translatedComplexSections X (a := a)
              (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
              (IntersectionProductScaf_familyMatrix X M) j F)) := by
  obtain ⟨u, hu, _⟩ := (IntersectionProductScaf_openFamilyCycle_single_support
    (IntersectionProductScaf_familyInclusion X M)
    (IntersectionProductScaf_familyMap₀ X hfin M) z w).mp hw
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z
  let v := I.subschemeι u
  obtain ⟨x, hx⟩ := C.covers v
  refine ⟨C.idx v, x, ?_, ?_⟩
  · exact (congrArg (IntersectionProductScaf_familyInclusion X M).left hx).trans hu
  · apply (IntersectionProductScaf_translatedProjection_support_iff X hfin
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
      (IntersectionProductScaf_familyMatrix X M) (IntersectionProductScaf_familyMatrix_det X M)
      z (C.idx v) x).mp
    change C.f (C.idx v) x ∈ I.support
    rw [hx]
    change v ∈ (I.support : Set (IntersectionProductScaf_familyOpen X M).left)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨u, rfl⟩

#print axioms IntersectionProductScaf_theta₀_single_complex_equations

/-- Every input ideal polynomial vanishes on a source-chart representative of a prime line member. -/
theorem IntersectionProductScaf_theta₀_single_polynomial_equations
    (z : (a3h_PnO n).left) (w : (a3n_T X).left)
    (hw : IntersectionProductScaf_theta₀ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    let C := IntersectionProductScaf_projectionCover X
      (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
    ∃ (j : Fin (a3s_N X + 1)) (x : C.X j),
      (IntersectionProductScaf_familyInclusion X M).left (C.f j x) = w ∧
      ∀ F ∈ (a3m_projCharts n).prime z,
        ¬ IsUnit ((C.X j).presheaf.germ ⊤ x (by trivial)
          (Polynomial.eval₂
            ((IntersectionProductScaf_chartCoordinates X (IntersectionProductScaf_familyOpen X M)
              (IntersectionProductScaf_familyBase X M).left j).comp
                (a3r_lin (a3r_mat a)).toRingHom)
            ((C.f j).appTop (IntersectionProductScaf_familyParameterSections X M Polynomial.X))
            (IntersectionProductScaf_substLine0 M F))) := by
  obtain ⟨j, x, hx, heq⟩ :=
    IntersectionProductScaf_theta₀_single_complex_equations X hfin M z w hw
  refine ⟨j, x, hx, ?_⟩
  intro F hF
  let C := IntersectionProductScaf_projectionCover X
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
  have hzero : ¬ IsUnit ((C.X j).presheaf.germ ⊤ x (by trivial)
      (IntersectionProductScaf_translatedComplexSections X (a := a)
        (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyBase X M).left
        (IntersectionProductScaf_familyMatrix X M) j F)) := by
    change _ ∈ IsLocalRing.maximalIdeal ((C.X j).presheaf.stalk x)
    rw [← MvPolynomial.sum_homogeneousComponent F, map_sum, map_sum]
    apply Ideal.sum_mem
    intro d hd
    change ¬ IsUnit _
    exact heq (MvPolynomial.homogeneousComponent d F) d
      (MvPolynomial.homogeneousComponent_isHomogeneous d F)
      (MvPolynomial.homogeneousComponent_mem_of_mem
        ((a3m_projCharts n).isHomogeneous_prime z) hF d)
  rw [IntersectionProductScaf_familySections_substLine0 X M j] at hzero
  exact hzero

#print axioms IntersectionProductScaf_theta₀_single_polynomial_equations

end FamilyEquations

/-- Every member of an explicit prime square family lies in the standard affine chart of
the translation parameter. -/
theorem IntersectionProductScaf_theta₁_single_mem_U
    (z : (a3n_T (a3h_PnO n)).left) (w : (a3n_T (a3n_T X)).left)
    (hw : IntersectionProductScaf_theta₁ X hfin M
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    w ∈ a3h_U (a3n_T X) := by
  obtain ⟨u, hu, -⟩ :=
    (IntersectionProductScaf_openFamilyCycle_single_support
      (IntersectionProductScaf_familyInclusion (a3n_T X) M)
      (IntersectionProductScaf_familyMap₁ X hfin M) z w).mp hw
  rw [← hu]
  exact IntersectionProductScaf_familyInclusion_mem_U (a3n_T X) M _

#print axioms IntersectionProductScaf_theta₁_single_mem_U
/-- Restriction of the family morphism to any invertible parameter is translation by its
restricted homogeneous matrix. -/
theorem IntersectionProductScaf_familyMap₀_section (c : ℂ)
    (hc : IsUnit ((IntersectionProductScaf_lineDet M).eval c)) :
    IntersectionProductScaf_familySection X M c hc ≫
      (IntersectionProductScaf_familyMap₀ X hfin M).left =
        (IntersectionProductScaf_translatedProjection X hfin X (𝟙 X.left)
          ((IntersectionProductScaf_familySection X M c hc).appTop.hom.mapMatrix
            (IntersectionProductScaf_familyMatrix X M)) (by
              rw [← RingHom.map_det]
              exact (IntersectionProductScaf_familyMatrix_det X M).map _)).left := by
  let e := IntersectionProductScaf_familySection X M c hc
  have hb : e ≫ (IntersectionProductScaf_familyBase X M).left = 𝟙 X.left :=
    pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · change (e ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
      (pullback.lift _ _ _) ≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    change e ≫ (IntersectionProductScaf_familyBase X M).left ≫ X.hom = X.hom
    rw [← Category.assoc, hb, Category.id_comp]
  · change (e ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ =
      (pullback.lift _ _ _) ≫ pullback.snd _ _
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [IntersectionProductScaf_translatedProjection₀_natural X hfin _ X _ e _ _
      (by rw [← RingHom.map_det]; exact (IntersectionProductScaf_familyMatrix_det X M).map _), hb]

#print axioms IntersectionProductScaf_familyMap₀_section

/-- Every invertible fibre of the extended ideal is the inverse image under the evaluated
translation morphism. -/
theorem IntersectionProductScaf_familyIdeal_section (c : ℂ)
    (hc : IsUnit ((IntersectionProductScaf_lineDet M).eval c))
    (I : (a3h_PnO n).left.IdealSheafData) :
    ((I.comap (IntersectionProductScaf_familyMap₀ X hfin M).left).map
      (IntersectionProductScaf_familyInclusion X M).left).comap (a3n_σ X c) =
        I.comap (IntersectionProductScaf_translatedProjection X hfin X (𝟙 X.left)
          ((IntersectionProductScaf_familySection X M c hc).appTop.hom.mapMatrix
            (IntersectionProductScaf_familyMatrix X M)) (by
              rw [← RingHom.map_det]
              exact (IntersectionProductScaf_familyMatrix_det X M).map _)).left := by
  rw [← IntersectionProductScaf_familySection_inclusion X M c hc,
    Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_open_ideal_restrict,
    ← Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_familyMap₀_section]

#print axioms IntersectionProductScaf_familyIdeal_section

/-- The zero section of the actual one-parameter map is the finite projection. -/
theorem IntersectionProductScaf_familyMap₀_zero :
    IntersectionProductScaf_familySection X M 0 (by
      rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one) ≫
        (IntersectionProductScaf_familyMap₀ X hfin M).left = (a3h_πO X hfin).left := by
  let e := IntersectionProductScaf_familySection X M 0 (by
    rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one)
  have hm : e.appTop.hom.mapMatrix (IntersectionProductScaf_familyMatrix X M) = 1 := by
    convert IntersectionProductScaf_familySection_matrix_zero X M using 1 <;>
      (ext i j; first | rfl | (by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ite_true, ite_false]))
  have hb : e ≫ (IntersectionProductScaf_familyBase X M).left = 𝟙 X.left :=
    pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · change (e ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, pullback.lift_fst]
    change e ≫ (pullback.fst X.hom (IntersectionProductScaf_parameterOver M).hom ≫ X.hom) = _
    rw [← Category.assoc]
    change (e ≫ (IntersectionProductScaf_familyBase X M).left) ≫ X.hom = _
    rw [hb, Category.id_comp]
    exact (a3h_π_fst X hfin).symm
  · change (e ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ = _
    rw [Category.assoc, pullback.lift_snd]
    have hi : IsUnit (e.appTop.hom.mapMatrix (IntersectionProductScaf_familyMatrix X M)).det := by
      rw [hm, Matrix.det_one]
      exact isUnit_one
    rw [IntersectionProductScaf_translatedProjection₀_natural X hfin _ X _ e _ _ hi]
    simp only [hm, hb, IntersectionProductScaf_translatedProjection₀_one, Category.id_comp]
    exact (a3h_π_snd X hfin).symm

#print axioms IntersectionProductScaf_familyMap₀_zero

/-- The extended inverse-image ideal has the finite-projection inverse image as its zero fibre. -/
theorem IntersectionProductScaf_familyIdeal_zero
    (I : (a3h_PnO n).left.IdealSheafData) :
    ((I.comap (IntersectionProductScaf_familyMap₀ X hfin M).left).map
      (IntersectionProductScaf_familyInclusion X M).left).comap (a3n_σ X 0) =
        I.comap (a3h_πO X hfin).left := by
  rw [← IntersectionProductScaf_familySection_inclusion X M 0 (by
    rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one),
    Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_open_ideal_restrict,
    ← Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_familyMap₀_zero]

#print axioms IntersectionProductScaf_familyIdeal_zero

/-- The fundamental cycle of the zero fibre of the extended prime family is the finite
projection's prime inverse-image cycle, including its generic-length coefficients. -/
theorem IntersectionProductScaf_family_zero_fundCycle (z : (a3h_PnO n).left) :
    a2g_fundCycle (((ccm3_inverseIdeal (IntersectionProductScaf_familyMap₀ X hfin M).left z).map
      (IntersectionProductScaf_familyInclusion X M).left).comap (a3n_σ X 0)).subschemeι =
        ccm3_flatPullbackPrime (a3h_π X hfin) z := by
  change a2g_fundCycle ((((ccm3_primeIdeal _ z).comap
    (IntersectionProductScaf_familyMap₀ X hfin M).left).map
      (IntersectionProductScaf_familyInclusion X M).left).comap (a3n_σ X 0)).subschemeι = _
  rw [IntersectionProductScaf_familyIdeal_zero]
  rfl

#print axioms IntersectionProductScaf_family_zero_fundCycle

end ExplicitFamilies


#print axioms IntersectionProductScaf_familyMatrix_det
#print axioms IntersectionProductScaf_familyOpen_noetherian
#print axioms IntersectionProductScaf_familyOpen_lft
#print axioms IntersectionProductScaf_familyMap₀
#print axioms IntersectionProductScaf_familyMap₁
#print axioms IntersectionProductScaf_theta₀
#print axioms IntersectionProductScaf_theta₁

end TranslationCycles

end HodgeLean.Adapters
