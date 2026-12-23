module

public import HodgeLean.Foundations.Program.CompensationContractionDefs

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

theorem cq9_scalar_conj {V : Type*} [AddCommGroup V] [Module ℚ V]
    (I : V →ₗ[ℚ] ℚ) (x : ℂ ⊗[ℚ] V) :
    conj (cq8_scalarC I x) = cq8_scalarC I (HodgeBlocks.sigmaQ V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z v =>
    change conj (cq8_scalarC I (z ⊗ₜ v)) = cq8_scalarC I (HodgeBlocks.sigmaQR V (z ⊗ₜ v))
    rw [HodgeBlocks.sigmaQ_tmul]
    simp [cq8_scalarC, Algebra.smul_def]

theorem cq9_scalar_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    (I : V ≃ₗ[ℚ] ℚ) : Function.Injective (cq8_scalarC I.toLinearMap) := by
  exact ((LinearEquiv.baseChange ℚ ℂ V ℚ I).trans
    (Algebra.TensorProduct.rid ℚ ℂ ℂ).toLinearEquiv).injective

theorem cq9_multi_one {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (μ : CupProduct X) (v : Fin 1 → ℂ ⊗[ℚ] HQ X 1) :
    μ.cupMultiC 1 v = v 0 := by
  rw [CupProduct.cupMultiC_succ]
  rw [hlredA_cupC_comm μ (show 0 + 1 = 1 from rfl) (show 1 + 0 = 1 from rfl)]
  rw [cupC_one_unit]
  norm_num

theorem cq9_multi_two {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (μ : CupProduct X) (v : Fin 2 → ℂ ⊗[ℚ] HQ X 1) :
    μ.cupMultiC 2 v = μ.cupC rfl (v 0) (v 1) := by
  rw [CupProduct.cupMultiC_succ, cq9_multi_one]
  rfl

theorem cq9_cup_pair_pair {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (μ : CupProduct X) (a b c d : ℂ ⊗[ℚ] HQ X 1) :
    μ.cupC rfl (μ.cupC rfl a b) (μ.cupC rfl c d) =
      μ.cupMultiC 4 (![a, b, c, d] : Fin 4 → ℂ ⊗[ℚ] HQ X 1) := by
  have h := cupC_cupMultiC_cupMultiC μ 2 2 4 rfl ![a, b] ![c, d]
  rw [cq9_multi_two, cq9_multi_two] at h
  change μ.cupC rfl (μ.cupC rfl a b) (μ.cupC rfl c d) = _ at h
  refine h.trans ?_
  congr 1
  ext i
  fin_cases i <;> rfl

theorem cq9_surface_rank (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3) :
    Module.finrank ℂ W.Vs = 2 := by
  letI := (finiteBetti_abelian Y).finite 1
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W.Vs W.Vsbar
  have hc := HodgeBlocks.WeilAction.isCompl_Vs_Vsbar W (by norm_num : (0 : ℚ) < 3)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_baseChange, (torusCohomology_cupProductOf Y).finrank_eq,
    W.finrank_Vsbar_eq_Vs, hY] at hsum
  omega

theorem cq9_cup1_self {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (μ : CupProduct X) (x : ℂ ⊗[ℚ] HQ X 1) :
    μ.cupC (show 1 + 1 = 2 from rfl) x x = 0 := by
  have h := hlredA_cupC_comm μ (show 1 + 1 = 2 from rfl) rfl x x
  rw [show (-1 : ℂ) ^ (1 * 1) = -1 by norm_num, neg_one_smul] at h
  have h2 : (2 : ℂ) • μ.cupC (show 1 + 1 = 2 from rfl) x x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem cq9_line_basis {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1))
    (b : Module.Basis (Fin 2) ℂ S) :
    cq9_line X S ≤ Submodule.span ℂ
      {(cupProductOf X).cupC (show 1 + 1 = 2 from rfl) (b 0) (b 1)} := by
  classical
  let μ := cupProductOf X
  have hcomm : μ.cupC (show 1 + 1 = 2 from rfl) (b 1) (b 0) =
      -μ.cupC (show 1 + 1 = 2 from rfl) (b 0) (b 1) := by
    simpa only [show (-1 : ℂ) ^ (1 * 1) = -1 by norm_num, neg_one_smul] using
      hlredA_cupC_comm μ (show 1 + 1 = 2 from rfl) rfl (b 0) (b 1)
  apply Submodule.span_le.mpr
  rintro z ⟨x, hx, y, hy, rfl⟩
  have he (x : S) : (x : ℂ ⊗[ℚ] HQ X 1) =
      b.repr x 0 • (b 0 : ℂ ⊗[ℚ] HQ X 1) + b.repr x 1 • (b 1 : ℂ ⊗[ℚ] HQ X 1) := by
    simpa only [Fin.sum_univ_two, map_add, map_smul, Submodule.coe_subtype] using
      (congrArg S.subtype (b.sum_repr x)).symm
  change μ.cupC rfl x y ∈ _
  have hx0 := he ⟨x, hx⟩
  have hy0 := he ⟨y, hy⟩
  change x = _ at hx0
  change y = _ at hy0
  rw [hx0, hy0]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cq9_cup1_self μ (b 0), cq9_cup1_self μ (b 1), hcomm, smul_zero, zero_add, add_zero, smul_neg]
  apply Submodule.add_mem
  all_goals first
    | exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton _)))
    | exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton _))))

theorem cq9_wedge_nonzero {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    (v : Fin n → E) (hv : LinearIndependent ℂ v) : exteriorPower.ιMulti ℂ n v ≠ 0 := by
  classical
  let S := Submodule.span ℂ (Set.range v)
  let b : Module.Basis (Fin n) ℂ S := Module.Basis.span hv
  have hb : exteriorPower.ιMulti ℂ n (fun i => b i) ≠ 0 := by
    intro hz
    have ht := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hz
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self,
      map_zero] at ht
    exact one_ne_zero ht
  intro hz
  apply hb
  apply exteriorPower.map_injective_field (Submodule.subtype_injective S)
  rw [map_zero, exteriorPower.map_apply_ιMulti]
  have he : (fun i => S.subtype (b i)) = v := by
    funext i
    exact Module.Basis.coe_span_apply hv i
  change exteriorPower.ιMulti ℂ n (fun i => S.subtype (b i)) = 0
  rw [he]
  exact hz

theorem cq9_multi_nonzero {X : Over (Spec ↧ℂ)} [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] {μ : CupProduct X}
    (hT : TorusCohomology μ) (n : ℕ) (v : Fin n → ℂ ⊗[ℚ] HQ X 1)
    (hv : LinearIndependent ℂ v) : μ.cupMultiC n v ≠ 0 := by
  intro hz
  rw [← hT.complexificationCongr_symm_ιMulti] at hz
  apply cq9_wedge_nonzero v hv
  letI := hT.finite
  let e := HodgeBlocks.QHodgeStructure.complexificationCongr (⋀[ℚ]^n (HQ X 1))
    (hT.cupWedgeEquiv n)
  have h1 := e.injective (hz.trans (map_zero e).symm)
  exact (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ X 1) n).symm.injective
    (h1.trans (map_zero _).symm)

theorem cq9_surface_square_aux (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) :
    (cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w w = 0 := by
  letI := (finiteBetti_abelian Y).finite 1
  have hr := cq9_surface_rank Y hY W
  have hz : ∀ z ∈ cq9_line Y W.Vs, ∀ t ∈ cq9_line Y W.Vs,
      (cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) z t = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨c, hc, d, hd, rfl⟩ := ht
        rw [cq9_cup_pair_pair]
        apply cupMultiC_eq_zero_of_not_linearIndependent (torusCohomology_cupProductOf Y)
        intro hli
        have hcard := card_filter_le_finrank hli Finset.univ (P := W.Vs) (by
          intro i hi
          fin_cases i <;> assumption)
        norm_num only [Finset.card_univ, Fintype.card_fin, hr] at hcard
      | zero => simp only [map_zero]
      | add x y hx hy hx' hy' => simp only [map_add, hx', hy', add_zero]
      | smul c x hx hx' => simp only [map_smul, hx', smul_zero]
    | zero => intro t ht; simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy hx' hy' =>
      intro t ht
      simp only [map_add, LinearMap.add_apply, hx' t ht, hy' t ht, add_zero]
    | smul c x hx hx' =>
      intro t ht
      simp only [map_smul, LinearMap.smul_apply, hx' t ht, smul_zero]
  exact hz w hw w hw

theorem cq9_surface_pair_aux (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (hw0 : w ≠ 0) :
    cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)) ≠ 0 := by
  letI := (finiteBetti_abelian Y).finite 1
  let b := Module.finBasisOfFinrankEq ℂ W.Vs (cq9_surface_rank Y hY W)
  let v : Fin 2 → ℂ ⊗[ℚ] HQ Y 1 := fun i => b i
  let σ := HodgeBlocks.sigmaQ (HQ Y 1)
  have hv : LinearIndependent ℂ v :=
    b.linearIndependent.map' W.Vs.subtype (LinearMap.ker_eq_bot.mpr W.Vs.subtype_injective)
  have hσv : LinearIndependent ℂ (fun i => σ (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hh := congrArg σ hf
    simp only [σ, map_sum, map_smulₛₗ, HodgeBlocks.sigmaQ_involutive, map_zero] at hh
    have hzero := Fintype.linearIndependent_iff.mp hv (fun i => conj (f i)) hh
    intro i
    exact (map_eq_zero (starRingEnd ℂ)).mp (hzero i)
  have hcompl := W.isCompl_Vs_Vsbar (by norm_num : (0 : ℚ) < 3)
  have hsum := hv.sum_type hσv (hcompl.disjoint.mono
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).property))
    (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      rw [← W.map_Vs_sigmaQ]
      exact ⟨v i, (b i).property, rfl⟩)))
  have hfour : LinearIndependent ℂ (![v 0, v 1, σ (v 0), σ (v 1)] :
      Fin 4 → ℂ ⊗[ℚ] HQ Y 1) := by
    convert hsum.comp ((finSumFinEquiv (m := 2) (n := 2)).symm : Fin 4 → Fin 2 ⊕ Fin 2)
      ((finSumFinEquiv (m := 2) (n := 2)).symm : Fin 4 ≃ Fin 2 ⊕ Fin 2).injective using 1
    ext i
    fin_cases i <;> rfl
  let g := (cupProductOf Y).cupC (show 1 + 1 = 2 from rfl) (v 0) (v 1)
  have hg : (cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) g
      (HodgeBlocks.sigmaQ (HQ Y 2) g) ≠ 0 := by
    dsimp only [g]
    rw [CupProduct.sigmaQ_cupC, cq9_cup_pair_pair]
    exact cq9_multi_nonzero (torusCohomology_cupProductOf Y) 4 _ hfour
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (cq9_line_basis W.Vs b hw)
  change r • g = w at hr
  have hr0 : r ≠ 0 := by
    intro h
    apply hw0
    rw [← hr, h, zero_smul]
  have hcup : (cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w
      (HodgeBlocks.sigmaQ (HQ Y 2) w) ≠ 0 := by
    rw [← hr, map_smulₛₗ (HodgeBlocks.sigmaQ (HQ Y 2))]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hr0) (smul_ne_zero hr0 hg)
  intro hz
  apply hcup
  exact cq9_scalar_injective I (hz.trans (map_zero _).symm)

theorem cq9_surface_pair_real_aux (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ)
    (w : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) :
    conj (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w))) = cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)) := by
  rw [cq9_scalar_conj, CupProduct.sigmaQ_cupC, HodgeBlocks.sigmaQ_involutive]
  congr 1
  simpa only [show (-1 : ℂ) ^ (2 * 2) = 1 by norm_num, one_smul] using
    hlredA_cupC_comm (cupProductOf Y) (show 2 + 2 = 4 from rfl) rfl w
      (HodgeBlocks.sigmaQ (HQ Y 2) w)

theorem cq9_contract_formula_aux {U : Type*} [AddCommGroup U] [Module ℂ U]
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
      (c * conj ((1 : ℂ) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • u + conj (c * conj ((1 : ℂ) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • ub := by
  have hs := cq9_surface_square_aux Y hY W hW w hw
  have hsb : (cupProductOf Y).cupC rfl (HodgeBlocks.sigmaQ (HQ Y 2) w)
      (HodgeBlocks.sigmaQ (HQ Y 2) w) = 0 := by
    rw [← CupProduct.sigmaQ_cupC, hs, map_zero]
  have hr := cq9_surface_pair_real_aux Y hY W hW I w hw
  have hcmm : (cupProductOf Y).cupC rfl (HodgeBlocks.sigmaQ (HQ Y 2) w) w =
      (cupProductOf Y).cupC rfl w (HodgeBlocks.sigmaQ (HQ Y 2) w) := by
    simpa only [show (-1 : ℂ) ^ (2 * 2) = 1 by norm_num, one_smul] using
      hlredA_cupC_comm (cupProductOf Y) rfl rfl w (HodgeBlocks.sigmaQ (HQ Y 2) w)
  simp only [one_mul, cq9_matched, map_add, map_smul, cq9_contract,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.flip_apply, LinearMap.add_apply, LinearMap.smul_apply, hs, hsb,
    hcmm, map_zero, smul_zero, zero_add, add_zero, smul_smul, map_mul,
    RingHomCompTriple.comp_apply, Complex.conj_conj, hr]
  simp only [LinearEquiv.coe_coe, TensorProduct.rid_tmul, smul_eq_mul, smul_smul, mul_assoc, RingHom.id_apply]

theorem cq9_twisted_formula_aux {U : Type*} [AddCommGroup U] [Module ℂ U]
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
      (c * conj (((1 + cp_zeta) ^ 2) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • u + conj (c * conj (((1 + cp_zeta) ^ 2) * a) * (cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w)))) • ub := by
  simpa only [one_mul] using
    cq9_contract_formula_aux Y hY W hW I w hw u ub c (((1 + cp_zeta) ^ 2) * a)

theorem cq9_combinations {U : Type*} [AddCommGroup U] [Module ℂ U]
    (u ub : U) (hu : LinearIndependent ℂ (![u, ub] : Fin 2 → U)) (d t : ℂ)
    (hd : !![d, conj d; d * t, conj (d * t)].det ≠ 0) :
    LinearIndependent ℂ (![d • u + conj d • ub,
      (d * t) • u + conj (d * t) • ub] : Fin 2 → U) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_add, smul_smul] at hf
  have hrel : ∑ i : Fin 2,
      (![f 0 * d + f 1 * (d * t), f 0 * conj d + f 1 * conj (d * t)] : Fin 2 → ℂ) i •
      (![u, ub] : Fin 2 → U) i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_smul]
    convert hf using 1 <;> abel
  have h0 := Fintype.linearIndependent_iff.mp hu _ hrel 0
  have h1 := Fintype.linearIndependent_iff.mp hu _ hrel 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hd
  have hf0 : f 0 = 0 := by
    apply (mul_eq_zero.mp (show f 0 * (d * conj (d * t) - conj d * (d * t)) = 0 by
      linear_combination conj (d * t) * h0 - (d * t) * h1)).resolve_right hd
  have hf1 : f 1 = 0 := by
    apply (mul_eq_zero.mp (show f 1 * (d * conj (d * t) - conj d * (d * t)) = 0 by
      linear_combination d * h1 - conj d * h0)).resolve_right hd
  intro i
  fin_cases i <;> assumption

theorem cq9_contract_independent_aux {U : Type*} [AddCommGroup U] [Module ℂ U]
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
      cq9_contract Y I.toLinearMap ((((1 + cp_zeta) ^ 2) * a) • w + conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ Y 2) w)) (cq9_matched c u ub w (HodgeBlocks.sigmaQ (HQ Y 2) w))] : Fin 2 → U) := by
  let J := cq8_scalarC I.toLinearMap ((cupProductOf Y).cupC
    (show 2 + 2 = 4 from rfl) w (HodgeBlocks.sigmaQ (HQ Y 2) w))
  let d := c * conj a * J
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero hc
    (by simpa only [map_ne_zero] using ha))
      (cq9_surface_pair_aux Y hY W hW I w hw hw0)
  have hdet := HodgeLean.Papers.g34c_two_independent cp_zeta d cp_zeta_sq_add hd
  have hind := cq9_combinations u ub hu d (conj (1 + cp_zeta) ^ 2) hdet
  have hfirst := cq9_contract_formula_aux Y hY W hW I w hw u ub c a
  simp only [one_mul] at hfirst
  rw [hfirst, cq9_twisted_formula_aux Y hY W hW I w hw u ub c a]
  convert hind using 1 <;>
    simp only [d, J, map_mul, map_pow] <;> congr 1 <;> ring

theorem cq9_pull_cupC {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : Z ⟶ X) (w y : ℂ ⊗[ℚ] HQ X 2) :
    (homPullback f 4).baseChange ℂ ((cupProductOf X).cupC rfl w y) =
      (cupProductOf Z).cupC rfl ((homPullback f 2).baseChange ℂ w)
        ((homPullback f 2).baseChange ℂ y) := by
  induction w using TensorProduct.inductionOn with
  | add w v hw hv => simp only [map_add, LinearMap.add_apply, hw, hv]
  | tmul c w =>
    induction y using TensorProduct.inductionOn with
    | add y v hy hv => simp only [map_add, hy, hv]
    | tmul d y =>
      simp only [CupProduct.cupC_tmul, LinearMap.baseChange_tmul, spec_homPullback_cup]

theorem cq9_cross_cup_aux (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (u : ℂ ⊗[ℚ] HQ A 6) (w y : ℂ ⊗[ℚ] HQ Y 2) :
    (cupProductOf (A ⊗ Y)).cupC (by norm_num)
      (cq8_crossC A Y 6 2 u w) ((homPullback
        (CategoryTheory.CartesianMonoidalCategory.snd A Y) 2).baseChange ℂ y) =
      cq8_crossC A Y 6 4 u ((cupProductOf Y).cupC (show 2 + 2 = 4 from rfl) w y) := by
  simp only [cq8_crossC, LinearMap.compl₁₂_apply]
  rw [cupC_assoc (cupProductOf (A ⊗ Y)) rfl rfl (by norm_num) rfl,
    ← cq9_pull_cupC]

end HodgeLean.Foundations.Program
