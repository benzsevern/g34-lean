module

public import HodgeLean.Foundations.Program.UniversalFamilyB60cSignature
public import HodgeLean.Papers.WeilTransferDefs

@[expose] public section

/-! The geometric Hermitian signature at arbitrary balanced dimension. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open HodgeBlocks Module
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open HodgeLean.Foundations.HermitianForm HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program

private theorem weil_real_commutes
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (I : Module.End ℝ (ℝ ⊗[ℚ] V)) (T : Module.End ℚ V)
    (h : complexifyRealEnd I * T.baseChange ℂ =
      T.baseChange ℂ * complexifyRealEnd I) :
    I * T.baseChange ℝ = T.baseChange ℝ * I := by
  apply LinearMap.baseChangeHom_injective (R := ℝ) (S := ℂ)
    (M := ℝ ⊗[ℚ] V) (N := ℝ ⊗[ℚ] V)
  change (I * T.baseChange ℝ).baseChange ℂ =
    (T.baseChange ℝ * I).baseChange ℂ
  rw [LinearMap.baseChange_mul, LinearMap.baseChange_mul,
    LinearMap.baseChange_baseChange]
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ V
  change I.baseChange ℂ * (e.symm.toLinearMap ∘ₗ T.baseChange ℂ ∘ₗ e.toLinearMap) =
    (e.symm.toLinearMap ∘ₗ T.baseChange ℂ ∘ₗ e.toLinearMap) * I.baseChange ℂ
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h (e x)
  simpa only [e, Module.End.mul_apply, complexifyRealEnd, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply] using congrArg e.symm hx

private theorem weil_grading_commutes
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (M : QHodgeStructure 1 V) (T : M.Hom M) :
    (-gradingOperator M.H M.isInternal).comp (T.toLinearMap.baseChange ℂ) =
      (T.toLinearMap.baseChange ℂ).comp (-gradingOperator M.H M.isInternal) := by
  apply linearMap_ext_of_isInternal M.isInternal
  intro pq z hz
  obtain ⟨p, q⟩ := pq
  have hTz : T.toLinearMap.baseChange ℂ z ∈ M.H (p, q) :=
    T.maps_pieces (p, q) (Submodule.mem_map_of_mem hz)
  simp only [LinearMap.comp_apply, LinearMap.neg_apply,
    gradingOperator_apply_of_mem M.H M.isInternal hz,
    gradingOperator_apply_of_mem M.H M.isInternal hTz]
  rw [map_neg, map_smul]

/-- The Hermitian form of the given polarization and quadratic action.
Source: van Geemen, LNM 1594, §5.2. -/
def weil_member_hermitian {n : ℕ} (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P) :=
  weilHermitian (polarizationForm (torusCohomology_cupProductOf P.X) hP.nondegenerate)
    (b60c_J P)
    (by simpa [polarizationForm, b60c_J] using
      (isRosatiSkew_iff_dualForm hP.nondegenerate P.W.J).1 hP.rosati)

example {n : ℕ} (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P) :
    weil_member_hermitian P hP 0 0 = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

/-- A positive polarized Weil variety of dimension `2n` has signature `(n,n)`.
Source: van Geemen, LNM 1594, §§5.2–5.3. -/
theorem weil_member_signature {n : ℕ} (P : wtr_Variety n)
    (hP : wtr_PolarizedWeil n P) :
    hermSignature (weil_member_hermitian P hP) = (n, n) := by
  let X := P.X
  let hF := finiteBetti_abelian X
  let hB := spec_bettiDeRhamIso_abelian X
  let hT := torusCohomology_cupProductOf X
  letI := hT.finite
  let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
    (spec_cupLeft_cupProductOf X)
  let S := abelianVarietyCohomologyOf hF hB hD hT
  let A : HodgeBlocks.WeilAction S.weight1 3 := P.W
  obtain ⟨I, hI, hIC, hdict⟩ :=
    spec_exists_weightOneComplexStructure_dictionary_aux X hF hB
  have hpositive :=
    (spec_polarizationPositive_iff_aux X hF hB hP.nondegenerate I hIC).mp hP.positive
  let AJ : S.weight1.Hom S.weight1 := ⟨A.J, A.preserves⟩
  have hcommC : complexifyRealEnd I * A.J.baseChange ℂ =
      A.J.baseChange ℂ * complexifyRealEnd I := by
    apply LinearMap.ext
    intro x
    change complexifyRealEnd I (A.J.baseChange ℂ x) =
      A.J.baseChange ℂ (complexifyRealEnd I x)
    rw [hIC]
    exact LinearMap.congr_fun (weil_grading_commutes S.weight1 AJ) x
  have hcommR := weil_real_commutes I A.J hcommC
  have hs := hermSignature_polarizationForm hF hB hD hT
    (by norm_num : (0 : ℚ) < 3) A hP.nondegenerate hP.rosati I hI
    (fun x => LinearMap.congr_fun hcommR x) hpositive.2 (hdict (by norm_num) A)
  change hermSignature (weil_member_hermitian P hP) = _ at hs
  rw [hs]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.Vs A.Vsbar
  have hc := HodgeBlocks.WeilAction.isCompl_Vs_Vsbar A (by norm_num : (0 : ℚ) < 3)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_baseChange, hT.finrank_eq, A.finrank_Vsbar_eq_Vs,
    hP.dim_eq] at hsum
  have hdim2 := Submodule.finrank_sup_add_finrank_inf_eq
    (A.Vs ⊓ S.weight1.H (1, 0)) (A.Vs ⊓ S.weight1.H (0, 1))
  rw [A.inf_H10_H01_Vs, ← A.Vs_eq_sup (h10_sup_h01_eq_top hF hB hD hT),
    finrank_bot, add_zero] at hdim2
  have hw : A.IsWeilType := hP.isWeilType
  rw [isWeilType_iff_finrank_eq] at hw
  dsimp only [S] at hdim2 hw
  apply Prod.ext <;> dsimp only [Prod.fst, Prod.snd] <;> omega

#print axioms weil_member_signature

end HodgeLean.Foundations.Program
