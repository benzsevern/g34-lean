module

public import HodgeLean.Adapters.IntersectionProductScafPart07

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart08.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {X} {n : ℕ}


section ProjectiveSectionFactorization
open CategoryTheory.Limits MvPolynomial HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
/-- A homogeneous section is invertible when its projective map factors through its affine chart. -/
theorem IntersectionProductScaf_projectiveSections_chart_unit {n : ℕ} (Z : Scheme.{0})
    (f : UniversalRing.{0} n →+* Γ(Z, ⊤))
    (hf : (HomogeneousIdeal.irrelevant (UniversalGrading.{0} n)).toIdeal.map f = ⊤)
    (j : Fin (n + 1)) (r : Z ⟶ Spec (.of (Away (UniversalGrading.{0} n) (MvPolynomial.X j))))
    (he : Proj.fromOfGlobalSections (UniversalGrading.{0} n) f hf = r ≫ g3c_chartι n j) :
    IsUnit (f (MvPolynomial.X j)) := by
  apply Z.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  apply (Scheme.mem_basicOpen Z _ x hx).mp
  rw [← Proj.fromOfGlobalSections_preimage_basicOpen (UniversalGrading.{0} n) f hf
    zero_lt_one (isHomogeneous_X (ULift.{0} ℤ) j), he]
  change (r ≫ g3c_chartι n j) x ∈ Proj.basicOpen (UniversalGrading.{0} n) (MvPolynomial.X j)
  rw [← Proj.opensRange_awayι (UniversalGrading.{0} n) (MvPolynomial.X j)
    (isHomogeneous_X (ULift.{0} ℤ) j) zero_lt_one]
  exact ⟨r x, rfl⟩
#print axioms IntersectionProductScaf_projectiveSections_chart_unit

/-- Chart factorization identifies coordinate ratios with normalized homogeneous sections. -/
theorem IntersectionProductScaf_projectiveSections_chart_coordinate {n : ℕ} (Z : Scheme.{0})
    (f : UniversalRing.{0} n →+* Γ(Z, ⊤))
    (hf : (HomogeneousIdeal.irrelevant (UniversalGrading.{0} n)).toIdeal.map f = ⊤)
    (j k : Fin (n + 1)) (r : Z ⟶ Spec (.of (Away (UniversalGrading.{0} n) (MvPolynomial.X j))))
    (he : Proj.fromOfGlobalSections (UniversalGrading.{0} n) f hf = r ≫ g3c_chartι n j) :
    f (MvPolynomial.X j) * r.appTop
      ((Scheme.ΓSpecIso (.of (Away (UniversalGrading.{0} n) (MvPolynomial.X j)))).inv
        (chartCoordinate j k)) = f (MvPolynomial.X k) := by
  have hu := IntersectionProductScaf_projectiveSections_chart_unit Z f hf j r he
  have he' := he
  rw [a3h_fromOf_eq (UniversalGrading.{0} n) f hf zero_lt_one
    (isHomogeneous_X (ULift.{0} ℤ) j) hu] at he'
  have e : Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (a3h_awayLift (UniversalGrading.{0} n) f hu)) = r :=
    (cancel_mono (g3c_chartι n j)).mp he'
  have hv := congrArg (fun m : Z ⟶ Spec (.of (Away (UniversalGrading.{0} n) (MvPolynomial.X j))) =>
    m.appTop ((Scheme.ΓSpecIso (.of (Away (UniversalGrading.{0} n) (MvPolynomial.X j)))).inv
      (chartCoordinate j k))) e
  rw [a3m_appTop_comp_SpecMap, Scheme.toSpecΓ_appTop] at hv
  have hv' : a3h_awayLift (UniversalGrading.{0} n) f hu (chartCoordinate j k) =
      r.appTop ((Scheme.ΓSpecIso (.of (Away (UniversalGrading.{0} n) (MvPolynomial.X j)))).inv
        (chartCoordinate j k)) := by simpa using hv
  rw [← hv']
  simpa only [chartCoordinate, pow_one] using
    a3h_awayLift_mk (UniversalGrading.{0} n) f hu
      (isHomogeneous_X (ULift.{0} ℤ) j) 1 (MvPolynomial.X k)
      (isHomogeneous_X (ULift.{0} ℤ) k)
#print axioms IntersectionProductScaf_projectiveSections_chart_coordinate

/-- The projective matrix action transforms any global homogeneous section presentation. -/
theorem IntersectionProductScaf_projectiveMatrixMap_ofSections {n : ℕ} (Z : Scheme.{0})
    (q : Z ⟶ a3m_Pn n) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Z, ⊤))
    (hA : IsUnit A.det) (f : UniversalRing.{0} n →+* Γ(Z, ⊤))
    (hf : (HomogeneousIdeal.irrelevant (UniversalGrading.{0} n)).toIdeal.map f = ⊤)
    (hq : q ≫ pullback.snd (terminal.from (Spec ↧ℂ)) (terminal.from (g3c_P n)) =
      Proj.fromOfGlobalSections (UniversalGrading.{0} n) f hf) :
    IntersectionProductScaf_projectiveMatrixMap Z q A hA =
      Proj.fromOfGlobalSections (UniversalGrading.{0} n)
        (IntersectionProductScaf_matrixSections A f)
        (by rw [IntersectionProductScaf_matrixSections_irrelevant A hA]; exact hf) := by
  let C := IntersectionProductScaf_actionCover Z q
  apply C.hom_ext
  intro j
  let f' := (C.f j).appTop.hom.comp f
  have hf' : (HomogeneousIdeal.irrelevant (UniversalGrading.{0} n)).toIdeal.map f' = ⊤ := by
    dsimp only [f']
    rw [← Ideal.map_map, hf, Ideal.map_top]
  let r := pullback.snd q (a3m_Pnκ n j) ≫ Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
      (B := Away (UniversalGrading.{0} n) (MvPolynomial.X j))).toRingHom)
  have he : Proj.fromOfGlobalSections (UniversalGrading.{0} n) f' hf' =
      r ≫ g3c_chartι n j := by
    rw [← spec_g3c_comp_fromOfGlobalSections_aux (UniversalGrading.{0} n) (C.f j) f hf hf',
      ← hq]
    change pullback.fst q (a3m_Pnκ n j) ≫ q ≫ _ = _
    rw [pullback.condition_assoc]
    rw [show a3m_Pnκ n j ≫ pullback.snd (terminal.from (Spec ↧ℂ))
      (terminal.from (g3c_P n)) = _ from
        a3m_prodChart_snd (𝟙 (Spec ↧ℂ)) (g3c_chartι n j)]
    rfl
  have hu := IntersectionProductScaf_projectiveSections_chart_unit (C.X j) f' hf' j r he
  have hcoords (k : Fin (n + 1)) : f' (MvPolynomial.X k) =
      f' (MvPolynomial.X j) * IntersectionProductScaf_actionSections Z q j (MvPolynomial.X k) := by
    have h := IntersectionProductScaf_projectiveSections_chart_coordinate (C.X j) f' hf' j k r he
    dsimp only [r] at h
    rw [a3m_appTop_comp_SpecMap] at h
    simp only [IntersectionProductScaf_actionSections, IntersectionProductScaf_actionCoordinates,
      RingHom.comp_apply, MvPolynomial.map_X, a3m_Pnθ, MvPolynomial.eval₂Hom_X']
    exact h.symm
  have htf : (HomogeneousIdeal.irrelevant (UniversalGrading.{0} n)).toIdeal.map
      ((C.f j).appTop.hom.comp (IntersectionProductScaf_matrixSections A f)) = ⊤ := by
    rw [← Ideal.map_map, IntersectionProductScaf_matrixSections_irrelevant A hA, hf, Ideal.map_top]
  change (IntersectionProductScaf_actionCover Z q).f j ≫ _ = _
  rw [IntersectionProductScaf_projectiveMatrixMap, Scheme.Cover.ι_glueMorphisms,
    spec_g3c_comp_fromOfGlobalSections_aux _ _ _ _ htf]
  unfold IntersectionProductScaf_actionChart
  apply spec_g3c_fromOfGlobalSections_unit_twist_aux _ _ _ _ _ hu.unit
  intro d F hF
  rw [hu.unit_spec]
  change ((C.f j).appTop.hom.comp (IntersectionProductScaf_matrixSections A f)) F =
    f' (MvPolynomial.X j) ^ d * IntersectionProductScaf_actionTransformedSections Z q A j F
  rw [IntersectionProductScaf_matrixSections_map]
  apply IntersectionProductScaf_matrixSections_twist _ f'
    (IntersectionProductScaf_actionSections Z q j) (f' (MvPolynomial.X j)) _ hcoords F d hF
  intro ⟨z⟩
  have hz : (MvPolynomial.C (ULift.up z) : UniversalRing.{0} n) =
      (z : UniversalRing.{0} n) := by norm_cast
  rw [hz]
  simp only [map_intCast]
#print axioms IntersectionProductScaf_projectiveMatrixMap_ofSections

/-- Successive projective matrix actions multiply the matrices in order. -/
theorem IntersectionProductScaf_projectiveMatrixMap_mul {n : ℕ} (Z : Scheme.{0})
    (q q' : Z ⟶ a3m_Pn n) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Z, ⊤))
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hq' : q' ≫ pullback.snd (terminal.from (Spec ↧ℂ)) (terminal.from (g3c_P n)) =
      IntersectionProductScaf_projectiveMatrixMap Z q A hA) :
    IntersectionProductScaf_projectiveMatrixMap Z q' B hB =
      IntersectionProductScaf_projectiveMatrixMap Z q (B * A)
        (by rw [Matrix.det_mul]; exact hB.mul hA) := by
  let C := IntersectionProductScaf_actionCover Z q
  apply C.hom_ext
  intro j
  have hBj : IsUnit ((C.f j).appTop.hom.mapMatrix B).det := by
    rw [← RingHom.map_det]
    exact hB.map _
  have hcA : C.f j ≫ IntersectionProductScaf_projectiveMatrixMap Z q A hA =
      IntersectionProductScaf_actionChart Z q A hA j :=
    C.ι_glueMorphisms _ _ j
  have hcBA : C.f j ≫ IntersectionProductScaf_projectiveMatrixMap Z q (B * A)
      (by rw [Matrix.det_mul]; exact hB.mul hA) =
      IntersectionProductScaf_actionChart Z q (B * A)
        (by rw [Matrix.det_mul]; exact hB.mul hA) j :=
    C.ι_glueMorphisms _ _ j
  rw [hcBA, IntersectionProductScaf_projectiveMatrixMap_natural Z (C.X j) q' (C.f j) B hB hBj]
  have he : (C.f j ≫ q') ≫ pullback.snd (terminal.from (Spec ↧ℂ)) (terminal.from (g3c_P n)) =
      Proj.fromOfGlobalSections (UniversalGrading.{0} n)
        (IntersectionProductScaf_actionTransformedSections Z q A j)
        (IntersectionProductScaf_actionTransformedSections_irrelevant Z q A hA j) := by
    rw [Category.assoc, hq', hcA]
    rfl
  rw [IntersectionProductScaf_projectiveMatrixMap_ofSections (C.X j) (C.f j ≫ q')
    ((C.f j).appTop.hom.mapMatrix B) hBj
    (IntersectionProductScaf_actionTransformedSections Z q A j)
    (IntersectionProductScaf_actionTransformedSections_irrelevant Z q A hA j) he]
  unfold IntersectionProductScaf_actionChart IntersectionProductScaf_actionTransformedSections
  congr 1
  rw [IntersectionProductScaf_matrixSections_mul, ← map_mul]
#print axioms IntersectionProductScaf_projectiveMatrixMap_mul

/-- Matrix composition respects the complex structure morphism. -/
theorem IntersectionProductScaf_projectiveMatrixOverMap_mul {n : ℕ}
    (Y : Over (Spec ↧ℂ)) (q : Y.left ⟶ a3m_Pn n)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Y.left, ⊤))
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IntersectionProductScaf_projectiveMatrixOverMap Y
      (IntersectionProductScaf_projectiveMatrixOverMap Y q A hA).left B hB =
      IntersectionProductScaf_projectiveMatrixOverMap Y q (B * A)
        (by rw [Matrix.det_mul]; exact hB.mul hA) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (pullback.lift _ _ _) ≫ pullback.fst _ _ =
      (pullback.lift _ _ _) ≫ pullback.fst _ _
    rw [pullback.lift_fst, pullback.lift_fst]
  · change (pullback.lift _ _ _) ≫ pullback.snd _ _ =
      (pullback.lift _ _ _) ≫ pullback.snd _ _
    rw [pullback.lift_snd, pullback.lift_snd]
    exact IntersectionProductScaf_projectiveMatrixMap_mul Y.left q _ A B hA hB
      (pullback.lift_snd _ _ _)
#print axioms IntersectionProductScaf_projectiveMatrixOverMap_mul

/-- The projective matrix action over the complex base commutes with domain restriction. -/
theorem IntersectionProductScaf_projectiveMatrixOverMap_natural {n : ℕ}
    (Y V : Over (Spec ↧ℂ)) (g : V ⟶ Y) (q : Y.left ⟶ a3m_Pn n)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Y.left, ⊤)) (hA : IsUnit A.det)
    (hB : IsUnit (g.left.appTop.hom.mapMatrix A).det) :
    g ≫ IntersectionProductScaf_projectiveMatrixOverMap Y q A hA =
      IntersectionProductScaf_projectiveMatrixOverMap V (g.left ≫ q)
        (g.left.appTop.hom.mapMatrix A) hB := by
  apply Over.OverMorphism.ext
  change g.left ≫ pullback.lift _ _ _ = pullback.lift _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact g.w
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact IntersectionProductScaf_projectiveMatrixMap_natural Y.left V.left q g.left A hA hB
#print axioms IntersectionProductScaf_projectiveMatrixOverMap_natural

open MonoidalCategory CartesianMonoidalCategory
/-- Any parameter-preserving endomorphism leaves the family matrix unchanged. -/
theorem IntersectionProductScaf_familyMatrix_invariant {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (g : IntersectionProductScaf_familyOpen (a3h_PnO n) M ⟶
      IntersectionProductScaf_familyOpen (a3h_PnO n) M)
    (hg : g ≫ snd (a3h_PnO n) (IntersectionProductScaf_parameterOver M) =
      snd (a3h_PnO n) (IntersectionProductScaf_parameterOver M)) :
    g.left.appTop.hom.mapMatrix (IntersectionProductScaf_familyMatrix (a3h_PnO n) M) =
      IntersectionProductScaf_familyMatrix (a3h_PnO n) M := by
  have he : g.left ≫
      pullback.snd (a3h_PnO n).hom (IntersectionProductScaf_parameterOver M).hom =
        pullback.snd (a3h_PnO n).hom (IntersectionProductScaf_parameterOver M).hom :=
    congrArg Over.Hom.left hg
  ext i j
  change g.left.appTop
    ((pullback.snd (a3h_PnO n).hom (IntersectionProductScaf_parameterOver M).hom).appTop
      ((Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv
        (IntersectionProductScaf_localLineMatrix M i j))) = _
  erw [← a3m_appTop_comp_apply]
  rw [he]
  rfl
#print axioms IntersectionProductScaf_familyMatrix_invariant

/-- A ring endomorphism fixing an invertible matrix also fixes its inverse. -/
theorem IntersectionProductScaf_matrix_inverse_invariant
    {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    (φ : R →+* R) (A : Matrix σ σ R) (hA : IsUnit A.det)
    (hφ : φ.mapMatrix A = A) : φ.mapMatrix A⁻¹ = A⁻¹ := by
  have h := congrArg φ.mapMatrix (Matrix.nonsing_inv_mul A hA)
  simp only [map_mul, map_one, hφ] at h
  exact (Matrix.inv_eq_left_inv h).symm
#print axioms IntersectionProductScaf_matrix_inverse_invariant

/-- The inverse projective matrix action retaining the translation parameter. -/
def IntersectionProductScaf_targetFamilyInverse {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    IntersectionProductScaf_familyOpen (a3h_PnO n) M ⟶
      IntersectionProductScaf_familyOpen (a3h_PnO n) M :=
  lift (IntersectionProductScaf_projectiveMatrixOverMap
    (IntersectionProductScaf_familyOpen (a3h_PnO n) M)
    (IntersectionProductScaf_familyBase (a3h_PnO n) M).left
    (IntersectionProductScaf_familyMatrix (a3h_PnO n) M)⁻¹
    (Matrix.isUnit_nonsing_inv_det _ (IntersectionProductScaf_familyMatrix_det (a3h_PnO n) M)))
    (snd (a3h_PnO n) (IntersectionProductScaf_parameterOver M))
/-- The inverse projective matrix action retains the translation parameter. -/
theorem IntersectionProductScaf_targetFamilyInverse_parameter {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    IntersectionProductScaf_targetFamilyInverse M ≫
      snd (a3h_PnO n) (IntersectionProductScaf_parameterOver M) =
        snd (a3h_PnO n) (IntersectionProductScaf_parameterOver M) := by
  rw [IntersectionProductScaf_targetFamilyInverse, lift_snd]
#print axioms IntersectionProductScaf_targetFamilyInverse_parameter

/-- The inverse matrix action undoes the target family action. -/
theorem IntersectionProductScaf_targetFamilyAction_inv {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    IntersectionProductScaf_targetFamilyAction M ≫ IntersectionProductScaf_targetFamilyInverse M = 𝟙 _ := by
  let Y := IntersectionProductScaf_familyOpen (a3h_PnO n) M
  let A := IntersectionProductScaf_familyMatrix (a3h_PnO n) M
  have hA : IsUnit A.det := IntersectionProductScaf_familyMatrix_det (a3h_PnO n) M
  have hiA : IsUnit A⁻¹.det := Matrix.isUnit_nonsing_inv_det _ hA
  let e := IntersectionProductScaf_targetFamilyAction M
  have hmap : e.left.appTop.hom.mapMatrix A⁻¹ = A⁻¹ :=
    IntersectionProductScaf_matrix_inverse_invariant _ A hA
      (IntersectionProductScaf_targetFamilyAction_matrix M)
  have hq : e.left ≫ (IntersectionProductScaf_familyBase (a3h_PnO n) M).left =
      (IntersectionProductScaf_projectiveMatrixOverMap Y
        (IntersectionProductScaf_familyBase (a3h_PnO n) M).left A hA).left :=
    congrArg Over.Hom.left (lift_fst _ _)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, IntersectionProductScaf_targetFamilyInverse, lift_fst, Category.id_comp]
    change e ≫ IntersectionProductScaf_projectiveMatrixOverMap Y
      (IntersectionProductScaf_familyBase (a3h_PnO n) M).left A⁻¹ hiA = _
    rw [IntersectionProductScaf_projectiveMatrixOverMap_natural Y Y e _ A⁻¹ hiA
      (by rw [← RingHom.map_det]; exact hiA.map _)]
    dsimp only [Y, a3h_PnO] at *
    simp only [hmap, hq]
    rw [IntersectionProductScaf_projectiveMatrixOverMap_mul]
    simp only [Matrix.nonsing_inv_mul A hA]
    exact IntersectionProductScaf_projectiveMatrixOverMap_one Y
      (IntersectionProductScaf_familyBase (a3h_PnO n) M)
  · rw [Category.assoc, IntersectionProductScaf_targetFamilyInverse_parameter,
      IntersectionProductScaf_targetFamilyAction, lift_snd, Category.id_comp]
#print axioms IntersectionProductScaf_targetFamilyAction_inv

/-- The target family action undoes its inverse matrix action. -/
theorem IntersectionProductScaf_targetFamilyInverse_inv {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    IntersectionProductScaf_targetFamilyInverse M ≫ IntersectionProductScaf_targetFamilyAction M = 𝟙 _ := by
  let Y := IntersectionProductScaf_familyOpen (a3h_PnO n) M
  let A := IntersectionProductScaf_familyMatrix (a3h_PnO n) M
  have hA : IsUnit A.det := IntersectionProductScaf_familyMatrix_det (a3h_PnO n) M
  have hiA : IsUnit A⁻¹.det := Matrix.isUnit_nonsing_inv_det _ hA
  let e := IntersectionProductScaf_targetFamilyInverse M
  have hmap : e.left.appTop.hom.mapMatrix A = A :=
    IntersectionProductScaf_familyMatrix_invariant M e
      (IntersectionProductScaf_targetFamilyInverse_parameter M)
  have hq : e.left ≫ (IntersectionProductScaf_familyBase (a3h_PnO n) M).left =
      (IntersectionProductScaf_projectiveMatrixOverMap Y
        (IntersectionProductScaf_familyBase (a3h_PnO n) M).left A⁻¹ hiA).left :=
    congrArg Over.Hom.left (lift_fst _ _)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, IntersectionProductScaf_targetFamilyAction, lift_fst, Category.id_comp]
    change e ≫ IntersectionProductScaf_projectiveMatrixOverMap Y
      (IntersectionProductScaf_familyBase (a3h_PnO n) M).left A hA = _
    rw [IntersectionProductScaf_projectiveMatrixOverMap_natural Y Y e _ A hA
      (by rw [← RingHom.map_det]; exact hA.map _)]
    dsimp only [Y, a3h_PnO] at *
    simp only [hmap, hq]
    rw [IntersectionProductScaf_projectiveMatrixOverMap_mul]
    simp only [Matrix.mul_nonsing_inv A hA]
    exact IntersectionProductScaf_projectiveMatrixOverMap_one Y
      (IntersectionProductScaf_familyBase (a3h_PnO n) M)
  · rw [Category.assoc, IntersectionProductScaf_targetFamilyAction, lift_snd,
      IntersectionProductScaf_targetFamilyInverse_parameter, Category.id_comp]
#print axioms IntersectionProductScaf_targetFamilyInverse_inv

/-- The determinant-open target family is carried isomorphically by its projective matrix action. -/
def IntersectionProductScaf_targetFamilyIso {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    IntersectionProductScaf_familyOpen (a3h_PnO n) M ≅
      IntersectionProductScaf_familyOpen (a3h_PnO n) M where
  hom := IntersectionProductScaf_targetFamilyAction M
  inv := IntersectionProductScaf_targetFamilyInverse M
  hom_inv_id := IntersectionProductScaf_targetFamilyAction_inv M
  inv_hom_id := IntersectionProductScaf_targetFamilyInverse_inv M
#print axioms IntersectionProductScaf_targetFamilyIso

/-- The translated projection is the projective matrix action on the original projection. -/
theorem IntersectionProductScaf_translatedProjection₀_matrixMap
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (Z : Over (Spec ↧ℂ)) (q : Z.left ⟶ X.left)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Z.left, ⊤)) (hA : IsUnit A.det) :
    IntersectionProductScaf_translatedProjection₀ X hfin Z q A hA =
      IntersectionProductScaf_projectiveMatrixMap Z.left (q ≫ (a3h_πO X hfin).left) A hA := by
  let C := IntersectionProductScaf_projectionCover X Z q
  apply C.hom_ext
  intro j
  have hAj : IsUnit ((C.f j).appTop.hom.mapMatrix A).det := by
    rw [← RingHom.map_det]
    exact hA.map _
  let f := IntersectionProductScaf_projectionSections X (a := a) Z q j
  have hf : (HomogeneousIdeal.irrelevant (UniversalGrading.{0} n)).toIdeal.map f = ⊤ := by
    dsimp only [f, IntersectionProductScaf_projectionSections]
    rw [← Ideal.map_map, a3h_sect_irrelevant X hfin, Ideal.map_top]
  have he : (C.f j ≫ (q ≫ (a3h_πO X hfin).left)) ≫
      pullback.snd (terminal.from (Spec ↧ℂ)) (terminal.from (g3c_P n)) =
      Proj.fromOfGlobalSections (UniversalGrading.{0} n) f hf := by
    simp only [Category.assoc]
    change C.f j ≫ q ≫ a3h_π X hfin ≫ _ = _
    rw [a3h_π_snd, ← IntersectionProductScaf_translatedProjection₀_one X hfin Z q,
      IntersectionProductScaf_translatedProjection₀_chart]
    unfold IntersectionProductScaf_translatedChart IntersectionProductScaf_translatedSections
      IntersectionProductScaf_chartMatrix
    simp only [map_one, IntersectionProductScaf_matrixSections_one]
    rfl
  rw [IntersectionProductScaf_translatedProjection₀_chart,
    IntersectionProductScaf_projectiveMatrixMap_natural Z.left (C.X j)
      (q ≫ (a3h_πO X hfin).left) (C.f j) A hA hAj,
    IntersectionProductScaf_projectiveMatrixMap_ofSections (C.X j) _ _ hAj f hf he]
  rfl
#print axioms IntersectionProductScaf_translatedProjection₀_matrixMap

/-- The translated projection over the complex base is the matrix action on the original projection. -/
theorem IntersectionProductScaf_translatedProjection_matrixOverMap
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (Z : Over (Spec ↧ℂ)) (q : Z.left ⟶ X.left)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Z.left, ⊤)) (hA : IsUnit A.det) :
    IntersectionProductScaf_translatedProjection X hfin Z q A hA =
      IntersectionProductScaf_projectiveMatrixOverMap Z (q ≫ (a3h_πO X hfin).left) A hA := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (pullback.lift _ _ _) ≫ pullback.fst _ _ =
      (pullback.lift _ _ _) ≫ pullback.fst _ _
    rw [pullback.lift_fst, pullback.lift_fst]
  · change (pullback.lift _ _ _) ≫ pullback.snd _ _ =
      (pullback.lift _ _ _) ≫ pullback.snd _ _
    rw [pullback.lift_snd, pullback.lift_snd]
    exact IntersectionProductScaf_translatedProjection₀_matrixMap X hfin Z q A hA
#print axioms IntersectionProductScaf_translatedProjection_matrixOverMap

/-- The translated family projection factors through the target projective matrix action. -/
theorem IntersectionProductScaf_familyMap₀_factor
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    IntersectionProductScaf_familyMap₀ X hfin M =
      IntersectionProductScaf_familyProjection X hfin M ≫
        IntersectionProductScaf_targetFamilyAction M ≫
          IntersectionProductScaf_familyBase (a3h_PnO n) M := by
  have hbase : IntersectionProductScaf_targetFamilyAction M ≫
      IntersectionProductScaf_familyBase (a3h_PnO n) M =
      IntersectionProductScaf_projectiveMatrixOverMap
        (IntersectionProductScaf_familyOpen (a3h_PnO n) M)
        (IntersectionProductScaf_familyBase (a3h_PnO n) M).left
        (IntersectionProductScaf_familyMatrix (a3h_PnO n) M)
        (IntersectionProductScaf_familyMatrix_det (a3h_PnO n) M) := lift_fst _ _
  rw [IntersectionProductScaf_familyMap₀, IntersectionProductScaf_translatedProjection_matrixOverMap,
    hbase]
  symm
  rw [IntersectionProductScaf_projectiveMatrixOverMap_natural
    (IntersectionProductScaf_familyOpen (a3h_PnO n) M)
    (IntersectionProductScaf_familyOpen X M)
    (IntersectionProductScaf_familyProjection X hfin M) _ _ _
    (by rw [← RingHom.map_det]; exact (IntersectionProductScaf_familyMatrix_det (a3h_PnO n) M).map _)]
  congr 1
  · exact congrArg Over.Hom.left (IntersectionProductScaf_familyProjection_base X hfin M)
  · exact IntersectionProductScaf_familyProjection_matrix X hfin M
#print axioms IntersectionProductScaf_familyMap₀_factor

/-- The relative matrix action preserves flatness of the translated family map. -/
theorem IntersectionProductScaf_familyMap₀_flat_of_projection
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    [Flat (a3h_πO X hfin).left] (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    Flat (IntersectionProductScaf_familyMap₀ X hfin M).left := by
  have := IntersectionProductScaf_familyProjection_flat X hfin M
  have := IntersectionProductScaf_familyBase_smooth (a3h_PnO n) M
  rw [IntersectionProductScaf_familyMap₀_factor]
  change Flat ((IntersectionProductScaf_familyProjection X hfin M).left ≫
    (IntersectionProductScaf_targetFamilyIso M).hom.left ≫
      (IntersectionProductScaf_familyBase (a3h_PnO n) M).left)
  infer_instance
#print axioms IntersectionProductScaf_familyMap₀_flat_of_projection

/-- Reordering the original parameter preserves flatness of the square-family map. -/
theorem IntersectionProductScaf_familyMap₁_flat_of_projection
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    [Flat (a3h_πO X hfin).left] (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    Flat (IntersectionProductScaf_familyMap₁ X hfin M).left := by
  have := IntersectionProductScaf_familyMap₀_flat_of_projection X hfin M
  have : Flat (a3h_G (IntersectionProductScaf_familyMap₀ X hfin M)).left := by
    rw [Over.whiskerRight_left]
    exact MorphismProperty.pullbackMap (P := @Flat)
      inferInstance (inferInstance : Flat (𝟙 a3n_P1.left))
      (Over.w _).symm (Category.id_comp _).symm
  rw [IntersectionProductScaf_familyMap₁_product]
  change Flat ((IntersectionProductScaf_originalProductIso X M).hom.left ≫ _)
  infer_instance
#print axioms IntersectionProductScaf_familyMap₁_flat_of_projection

/-- The square-family map lifts generalizations for every translation matrix. -/
theorem IntersectionProductScaf_familyMap₁_generalizing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] [Smooth X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (hn : Order.height (genericPoint X.left) = n) :
    GeneralizingMap (IntersectionProductScaf_familyMap₁ X hfin M).left := by
  exact IntersectionProductScaf_familyMap₁_generalizing_of_action X hfin M hn
    (IntersectionProductScaf_targetFamilyIso M) (IntersectionProductScaf_familyMap₀_factor X hfin M)
#print axioms IntersectionProductScaf_familyMap₁_generalizing

end ProjectiveSectionFactorization

end HodgeLean.Adapters
