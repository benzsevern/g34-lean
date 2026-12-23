module

public import HodgeLean.Foundations.Program.CompensationContractionProofs

@[expose] public section

/-! C8 surface pairing and matched tensor contraction. Implication from the exterior
cohomology description of abelian varieties. The comparison with the geometric
projection remains in C7. -/
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open scoped TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- The geometric Weil line has zero cup square.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, Lemma 1.3.1; exterior algebra in rank two. -/
theorem cq9_surface_square (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) :
    (cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w w = 0 :=
  cq9_surface_square_aux Y hY W hW w hw

example := @cq9_surface_square

/-- Every top-degree coordinate detects the conjugate pairing.
Source: G34 v1.5, proof of Proposition 10.2; complementary top exterior powers of Vs and Vsbar. -/
theorem cq9_surface_pair (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (hw0 : w ≠ 0) :
    cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)) ≠ 0 :=
  cq9_surface_pair_aux Y hY W hW I w hw hw0

example := @cq9_surface_pair

/-- The conjugate pairing is real.
Source: Hatcher, Algebraic Topology, §3.2; graded commutativity in degree two. -/
theorem cq9_surface_pair_real (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) :
    conj (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w))) = cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)) :=
  cq9_surface_pair_real_aux Y hY W hW I w hw

example := @cq9_surface_pair_real

/-- The matched tensor contraction has the displayed coefficients.
Source: G34 v1.5, proof of Proposition 10.2; Hatcher, Algebraic Topology, §3.2. -/
theorem cq9_contract_formula {U : Type*} [AddCommGroup U] [Module ℂ U]
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (u ub : U) (c : ℂ) (a : ℂ) :
    cq9_contract Y I.toLinearMap (((1 : ℂ) * a) • w + conj ((1 : ℂ) * a) • (HodgeBlocks.sigmaQ (HQ Y 2) w))
      (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w)) =
      (c * conj ((1 : ℂ) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • u + conj (c * conj ((1 : ℂ) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • ub :=
  cq9_contract_formula_aux Y hY W hW I w hw u ub c a

example := @cq9_contract_formula

/-- The matched tensor contraction has the displayed coefficients.
Source: G34 v1.5, proof of Proposition 10.2; Hatcher, Algebraic Topology, §3.2. -/
theorem cq9_twisted_formula {U : Type*} [AddCommGroup U] [Module ℂ U]
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (u ub : U) (c : ℂ) (a : ℂ) :
    cq9_contract Y I.toLinearMap ((((1 + cp_zeta) ^ 2) * a) • w + conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ Y 2) w))
      (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w)) =
      (c * conj (((1 + cp_zeta) ^ 2) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • u + conj (c * conj (((1 + cp_zeta) ^ 2) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • ub :=
  cq9_twisted_formula_aux Y hY W hW I w hw u ub c a

example := @cq9_twisted_formula

/-- The two contracted vectors are independent.
Source: G34 v1.5, proof of Proposition 10.2, two independent classes; g34c_two_independent. -/
theorem cq9_contract_independent {U : Type*} [AddCommGroup U] [Module ℂ U]
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (hw0 : w ≠ 0)
    (u ub : U) (hu : LinearIndependent ℂ (![u, ub] : Fin 2 → U))
    (c a : ℂ) (hc : c ≠ 0) (ha : a ≠ 0) :
    LinearIndependent ℂ (![cq9_contract Y I.toLinearMap (a • w + conj a • (HodgeBlocks.sigmaQ (HQ Y 2) w)) (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w)),
      cq9_contract Y I.toLinearMap ((((1 + cp_zeta) ^ 2) * a) • w + conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ Y 2) w)) (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w))] : Fin 2 → U) :=
  cq9_contract_independent_aux Y hY W hW I w hw hw0 u ub hu c a hc ha

example := @cq9_contract_independent

section cq9_checks
open MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable (E : Over (Spec ↧ℂ)) [GrpObj E] [IsCommMonObj E] [IsIntegral E.left]
  [Smooth E.hom] [IsProjective E.hom]
/-- Instance check, not degenerate: for the actual Weil action of `E × Ē` the surface has
dimension two, `k = 1`, `Vs` has rank two and its top line has rank one, so the eigenvalue
statements quantify over a nonzero line and the rank-two statement applies. -/
example (hE : TopologicalSpace.dim E.left = 1) (ρ : E ⟶ E) [IsMonHom ρ]
    (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1) :
    letI := (finiteBetti_abelian (E ⊗ E)).finite 1
    0 < TopologicalSpace.dim (E ⊗ E).left ∧
      Module.finrank ℂ ↥((cp_weilAction (E ⊗ E) (cp_conjAut E ρ)
        (cp_weilOperator_sq _ _ (cp_conjAut_relation E ρ hρ))).Vs ⊓
          (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) = 1 ∧
      Module.finrank ℂ ↥(LinearMap.range (exteriorPower.map 2
        (cp_weilAction (E ⊗ E) (cp_conjAut E ρ)
          (cp_weilOperator_sq _ _ (cp_conjAut_relation E ρ hρ))).Vs.subtype)) = 1 := by
  let := (finiteBetti_abelian (E ⊗ E)).finite 1
  have hdim : TopologicalSpace.dim (E ⊗ E).left = 2 := by rw [cp_product_dim, hE]
  have hW := cp_cm_surface_weilType E ρ hρ (cp_weilAction (E ⊗ E) (cp_conjAut E ρ)
    (cp_weilOperator_sq _ _ (cp_conjAut_relation E ρ hρ))) rfl
  have h2 := two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian (E ⊗ E))
    (spec_bettiDeRhamIso_abelian (E ⊗ E)) (hodgeDecomposition_of_abelian (E ⊗ E))
    (torusCohomology_cupProductOf (E ⊗ E)) (by norm_num : (0 : ℚ) < 3) _ hW
  have hk : 2 * Module.finrank ℂ ↥((cp_weilAction (E ⊗ E) (cp_conjAut E ρ)
        (cp_weilOperator_sq _ _ (cp_conjAut_relation E ρ hρ))).Vs ⊓
          (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) = 2 := by
    rw [hdim] at h2; exact h2
  have hw : 2 * Module.finrank ℂ ↥((cp_weilAction (E ⊗ E) (cp_conjAut E ρ)
        (cp_weilOperator_sq _ _ (cp_conjAut_relation E ρ hρ))).Vs ⊓
          (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) =
      Module.finrank ℂ ↥(cp_weilAction (E ⊗ E) (cp_conjAut E ρ)
        (cp_weilOperator_sq _ _ (cp_conjAut_relation E ρ hρ))).Vs := hW
  refine ⟨by rw [hdim]; norm_num, by omega, ?_⟩
  exact HodgeBlocks.finrank_range_exteriorPower_map_subtype_of_finrank ℂ _ _ 2 (by omega)

/-- Instance check: a curve satisfying every hypothesis exists (C3). -/
example : ∃ (E : Over (Spec ↧ℂ)) (_ : GrpObj E) (_ : IsCommMonObj E) (_ : IsIntegral E.left)
    (ρ : E ⟶ E), Smooth E.hom ∧ IsProjective E.hom ∧ TopologicalSpace.dim E.left = 1 ∧
      IsMonHom ρ ∧ 𝟙 E * ρ * (ρ ≫ ρ) = 1 ∧ ρ ≠ 𝟙 E := by
  obtain ⟨E, G, hI, ρ, hS, hP, hd, hM, hρ, e, -, he⟩ := cp_exists_cm_curve
  have hc : IsCommMonObj E :=
    isCommMonObj_of_complexSelfProductIntegral E (complexSelfProductIntegral_of_isIntegral E)
  refine ⟨E, G, hc, hI, ρ, hS, hP, hd, hM, hρ, fun h => ?_⟩
  obtain ⟨P, hP⟩ := e.surjective (.some 2 3 cp_W_nonsingular_two_three)
  have := he P
  rw [h, Category.comp_id, hP] at this
  have h' : cp_cubicAut (.some 2 3 cp_W_nonsingular_two_three) =
      .some (cp_zeta * 2) 3 _ := rfl
  rw [h', WeierstrassCurve.Affine.Point.some.injEq] at this
  have hz : cp_zeta = 1 := by linear_combination -this.1 / 2
  have := cp_zeta_sq_add
  rw [hz] at this
  norm_num at this


end cq9_checks

/-- Multiplication by a pulled-back surface class stays in the surviving summand.
Source: Hatcher, Algebraic Topology, §3.2, naturality and associativity of cup product. -/
theorem cq9_cross_cup (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (u : ℂ ⊗[ℚ] HQ A 6) (w y : ℂ ⊗[ℚ] HQ Y 2) :
    (cupProductOf (A ⊗ Y)).cupC (by norm_num)
      (cq8_crossC A Y 6 2 u w) ((homPullback
        (CategoryTheory.CartesianMonoidalCategory.snd A Y) 2).baseChange ℂ y) =
      cq8_crossC A Y 6 4 u ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w y) :=
  cq9_cross_cup_aux A Y u w y

example := @cq9_cross_cup

/-- Chain check toward hind: complex independence also excludes rational relations. -/
example {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℚ U] [IsScalarTower ℚ ℂ U]
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (hw0 : w ≠ 0)
    (u ub : U) (hu : LinearIndependent ℂ (![u, ub] : Fin 2 → U))
    (c a : ℂ) (hc : c ≠ 0) (ha : a ≠ 0) :
    LinearIndependent ℚ (![cq9_contract Y I.toLinearMap (a • w + conj a • (HodgeBlocks.sigmaQ (HQ Y 2) w)) (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w)),
      cq9_contract Y I.toLinearMap ((((1 + cp_zeta) ^ 2) * a) • w + conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ Y 2) w)) (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w))] : Fin 2 → U) := by
  exact (cq9_contract_independent Y hY W hW I w hw hw0 u ub hu c a hc ha).restrict_scalars' ℚ

/-- Both same-line terms vanish in the contraction expansion. -/
example (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) :
    (cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) (HodgeBlocks.sigmaQ (HQ Y 2) w) (HodgeBlocks.sigmaQ (HQ Y 2) w) = 0 := by
  rw [← CupProduct.sigmaQ_cupC, cq9_surface_square Y hY W hW w hw, map_zero]

end HodgeLean.Foundations.Program
