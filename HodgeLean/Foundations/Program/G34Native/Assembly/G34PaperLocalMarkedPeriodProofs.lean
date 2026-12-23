module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodFiltration
import HodgeLean.Adapters.HolomorphicPeriods
import HodgeLean.Adapters.UniformizationBiholomorphic
import HodgeLean.Foundations.Library.Families.MarkedPeriodGraph
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.WeilPeriod.WeilChartFiltration
import HodgeLean.Foundations.Library.Families.RelativeTorusTrivialization
import HodgeLean.Foundations.Program.UniversalFamilyB60bTransport
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperFamilyFibreComparison
import HodgeLean.Foundations.Library.Analytic.AnalytificationContractibleChart
import HodgeLean.Foundations.Library.Analytic.AnalytificationChowProjective
import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
import HodgeLean.RealDefs.FiniteBettiCompact

/-! # Proofs for the local marked period of the actual G34 paper family
-/

public section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Manifold
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Analytic
open HodgeLean.Foundations (complexExponential complexExponential_smul complexExponential_zero)
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open scoped ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod

open G34PaperHmwc

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

private theorem riemann_of_markedCubic {L : Type} [AddCommGroup L]
    (ν : Λ ≃ₗ[ℤ] L) (F : Submodule ℂ (ℂ ⊗[ℤ] L)) (Q : LinearMap.BilinForm ℤ L)
    (hQ : b2_IsRiemannForm L F Q)
    (hform : ∀ l m, Q (ν l) (ν m) = 3 * weil_period_E (weil_period_diag 3 1) l m) :
    b2_IsRiemannForm Λ (F.map (ν.baseChange ℤ ℂ Λ L).symm.toLinearMap)
      (weil_period_E (weil_period_diag 3 1)) := by
  let C := ν.baseChange ℤ ℂ Λ L
  let E := weil_period_E (weil_period_diag 3 1)
  have hconj (x : ℂ ⊗[ℤ] Λ) : b2_conj L (C x) = C (b2_conj Λ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a l => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hforms (x y : ℂ ⊗[ℤ] Λ) : Q.baseChange ℂ (C x) (C y) = 3 * E.baseChange ℂ x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
    | tmul a l =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero]
      | tmul b m =>
        simp only [C, E, LinearEquiv.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          hform, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
        ring
      | add y z hy hz => simp only [map_add, hy, hz, mul_add]
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]
  have hmem (x : ℂ ⊗[ℤ] Λ) (hx : x ∈ F.map C.symm.toLinearMap) : C x ∈ F := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    change C (C.symm y) ∈ F
    rwa [C.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro l
    have h : 3 * E l l = 0 := (hform l l).symm.trans (hQ.alt (ν l))
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro x hx y hy
    have h : 3 * E.baseChange ℂ x y = 0 := (hforms x y).symm.trans
      (hQ.isotropic (C x) (hmem x hx) (C y) (hmem y hy))
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro x hx hx0
    have h := hQ.positive (C x) (hmem x hx) (fun h0 ↦ hx0 (C.injective (h0.trans C.map_zero.symm)))
    rw [hconj, hforms, ← mul_assoc, mul_comm Complex.I (3 : ℂ), mul_assoc] at h
    have hscaled (z : ℂ) : ((3 : ℂ) * z).re = 3 * z.re := by
      rw [Complex.mul_re]
      norm_num
    rw [hscaled] at h
    linarith

private theorem markedEigenspace_finrank_sum (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (hstable : ∀ x ∈ F, weil_period_omegaC x ∈ F) :
    Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))) +
    Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))) = Module.finrank ℂ F := by
  let α : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  let J : Module.End ℂ (ℂ ⊗[ℤ] Λ) := weil_period_omegaC
  let N := F ⊓ Module.End.eigenspace J (-α)
  let P := F ⊓ Module.End.eigenspace J α
  have hα : α ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')
  have hαsq : α * α = (-3 : ℂ) := by
    change (Complex.I * (Real.sqrt 3 : ℂ)) * (Complex.I * (Real.sqrt 3 : ℂ)) = -3
    rw [← sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hJ : J.comp J = (-3 : ℤ) • LinearMap.id := by
    change ((weil_period_omega (ι := Fin 4 ⊕ Fin 4)).baseChange ℂ).comp
      (weil_period_omega.baseChange ℂ) = _
    rw [← LinearMap.baseChange_comp, weil_period_omega_square, LinearMap.baseChange_smul,
      LinearMap.baseChange_id]
  have hsq (x : ℂ ⊗[ℤ] Λ) : J (J x) = (α * α) • x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hαsq,
      ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg, Int.cast_ofNat] using LinearMap.congr_fun hJ x
  have htwo : (2 : ℂ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have hsup : N ⊔ P = F := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x hx
    have hJx : J x ∈ F := hstable x hx
    have hn : α • x - J x ∈ N := Submodule.mem_inf.mpr
      ⟨F.sub_mem (F.smul_mem α hx) hJx, Module.End.mem_eigenspace_iff.mpr (by
        rw [map_sub, map_smul, hsq, neg_smul, smul_sub, smul_smul, neg_sub])⟩
    have hp : α • x + J x ∈ P := Submodule.mem_inf.mpr
      ⟨F.add_mem (F.smul_mem α hx) hJx, Module.End.mem_eigenspace_iff.mpr (by
        simp only [map_add, map_smul, hsq, smul_add, smul_smul, add_comm])⟩
    refine Submodule.mem_sup.mpr ⟨((2 : ℂ) * α)⁻¹ • (α • x - J x), N.smul_mem _ hn,
      ((2 : ℂ) * α)⁻¹ • (α • x + J x), P.smul_mem _ hp, ?_⟩
    have hadd : (α • x - J x) + (α • x + J x) = α • x + α • x := by abel
    rw [← smul_add, hadd, ← two_smul ℂ]
    simp only [← mul_smul, inv_mul_cancel₀ htwo, one_smul]
  have hinf : N ⊓ P = ⊥ := by
    apply (N ⊓ P).eq_bot_iff.mpr
    intro x hx
    have hn := Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hx.1).2
    have hp := Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hx.2).2
    have hzero : ((2 : ℂ) * α) • x = 0 := by
      rw [mul_smul, two_smul]
      calc
        α • x + α • x = (-α) • x + α • x := congrArg (fun v ↦ v + α • x) (hp.symm.trans hn)
        _ = 0 := by rw [neg_smul, neg_add_cancel]
    exact (smul_eq_zero.mp hzero).resolve_left htwo
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq N P
  rw [hsup, hinf, finrank_bot, add_zero] at hsum
  change Module.finrank ℂ F = Module.finrank ℂ ↥(F ⊓ J.eigenspace (-α)) +
    Module.finrank ℂ ↥(F ⊓ J.eigenspace α) at hsum
  rw [show -α = -Complex.I * (Real.sqrt 3 : ℂ) from (neg_mul _ _).symm] at hsum
  exact hsum.symm

private theorem markedEigenspace_finrank_bounds (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (hR : b2_IsRiemannForm Λ F (weil_period_E (weil_period_diag 3 1))) :
    Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))) ≤ 4 ∧
    Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))) ≤ 4 := by
  let N := F ⊓ Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ))
  let P := F ⊓ Module.End.eigenspace weil_period_omegaC (Complex.I * (Real.sqrt 3 : ℂ))
  have hq : (0 : ℚ) < 1 := by norm_num
  let d := weil_period_diag 3 1
  let r := weil_period_normalization 3 1
  let hr := weil_period_normalization_ne 3 1 hq
  have hnorm := weil_period_normalization_sign 3 1 hq
  let B := weil_chart_eigenBasis r hr
  have hbound (S : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (a : Fin 2) (index : Fin 4 → Fin 4 ⊕ Fin 4)
      (hzero : ∀ x ∈ S, (∀ i, B.repr x (a, index i) = 0) → x = 0) :
      Module.finrank ℂ S ≤ 4 := by
    let p : S →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.pi fun i => (B.coord (a, index i)).comp S.subtype
    have hinj : Function.Injective p := by
      apply (LinearMap.ker_eq_bot).mp
      apply (LinearMap.ker p).eq_bot_iff.mpr
      intro x hx
      change p x = 0 at hx
      exact Subtype.ext (hzero x x.property fun i ↦ congrFun hx i)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hinj
  refine ⟨hbound N 0 Sum.inl ?_, hbound P 1 Sum.inr ?_⟩
  · intro x hx hz
    by_contra hx0
    have hsign := weil_chart_negative_positive d r hr hnorm x
      (Module.End.mem_eigenspace_iff.mp hx.2) (hR.positive x hx.1 hx0)
    change ∑ i, Complex.normSq (B.repr x (0, Sum.inr i)) <
      ∑ i, Complex.normSq (B.repr x (0, Sum.inl i)) at hsign
    simp only [hz, Complex.normSq_zero, Finset.sum_const_zero] at hsign
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _)) hsign
  · intro x hx hz
    by_contra hx0
    let u : Fin 4 ⊕ Fin 4 → ℂ := fun i => B.repr x (1, i)
    have htail (i : Fin 4) : u (Sum.inr i) = 0 := hz i
    have hone : (1 : Fin 2) ≠ 0 := by decide
    have heig : weil_period_omegaC x =
        ((if (1 : Fin 2) = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) • x := by
      simpa only [if_neg hone, one_mul] using Module.End.mem_eigenspace_iff.mp hx.2
    have hrec : x = ∑ i, u i • weil_period_eigen r 1 i := by
      simpa only [u, B, weil_chart_eigenBasis_apply, if_neg hone] using
        weil_chart_eigen_reconstruction r hr 1 x heig
    have hsum : (∑ i, Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i *
        (Complex.normSq (u i) : ℂ)) = ((∑ i : Fin 4, Complex.normSq (u (Sum.inl i))) : ℝ) := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, htail,
        Complex.normSq_zero, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero,
        Complex.ofReal_sum]
    have hp := hR.positive x hx.1 hx0
    change 0 < (Complex.I * (weil_period_E d).baseChange ℂ x (b2_conj Λ x)).re at hp
    rw [hrec, weil_chart_eigen_sum_hermitian d r hnorm 1 (Or.inl rfl), hsum] at hp
    simp only [neg_one_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hp
    have hfactor : 0 ≤ (2 : ℝ) / Real.sqrt 3 := by positivity
    have hsum_nonnegative : 0 ≤ ∑ i : Fin 4, Complex.normSq (u (Sum.inl i)) :=
      Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfactor) hsum_nonnegative)) hp

private theorem boundedPeriod_of_normalizedFiltration {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : (ℂ ⊗[ℤ] Λ) ≃ₗ[ℂ] V) (F : Submodule ℂ V)
    (hrank : Module.finrank ℂ (F.map c.symm.toLinearMap) = 8)
    (hneg : Module.finrank ℂ ↥(F.map c.symm.toLinearMap ⊓
      Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ))) = 4)
    (hpos : Module.finrank ℂ ↥(F.map c.symm.toLinearMap ⊓
      Module.End.eigenspace weil_period_omegaC (Complex.I * (Real.sqrt 3 : ℂ))) = 4)
    (hR : b2_IsRiemannForm Λ (F.map c.symm.toLinearMap) (weil_period_E (weil_period_diag 3 1))) :
    ∃ period : wtr_Domain 4, F = (BoundaryPeriodTorus.filtration period).map c.toLinearMap := by
  have hq : (0 : ℚ) < 1 := by norm_num
  obtain ⟨period, hp⟩ := weil_chart_filtration (n := 4) (weil_period_diag 3 1)
    (weil_period_normalization 3 1) (weil_period_normalization_ne 3 1 hq)
    (weil_period_normalization_sign 3 1 hq) (F.map c.symm.toLinearMap) hrank hneg hpos hR
  refine ⟨period, ?_⟩
  change F.map c.symm.toLinearMap = BoundaryPeriodTorus.filtration period at hp
  rw [← hp, ← Submodule.map_comp, c.comp_symm, Submodule.map_id]

private theorem linear_eq_of_exponential_along_lines
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsCommMonObj X] {d : ℕ}
    [SmoothOfRelativeDimension d X.hom] {v w : Fin d → ℂ}
    (h : ∀ t : ℝ, (complexExponential X d (t • v)).toMul =
      (complexExponential X d (t • w)).toMul) : v = w := by
  obtain ⟨chart, hzero, hchart, _⟩ := spec_complexExponential_localBiholomorph X d 0
  have near (z : Fin d → ℂ) : ∀ᶠ t : ℝ in nhds 0, t • z ∈ chart.source := by
    have hc : Continuous fun t : ℝ ↦ t • z := continuous_id.smul continuous_const
    apply hc.continuousAt.eventually_mem
    exact chart.open_source.mem_nhds (by simpa only [zero_smul] using hzero)
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp ((near v).and (near w))
  have ht : dist (ε / 2) 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨hv, hw⟩ := hsmall ht
  have heq : (ε / 2) • v = (ε / 2) • w := chart.injOn hv hw
    ((hchart hv).symm.trans ((h (ε / 2)).trans (hchart hw)))
  exact smul_right_injective (Fin d → ℂ) (by linarith : ε / 2 ≠ 0) heq

private theorem mem_boundaryGraph_iff {m k : ℕ} (A : Matrix (Fin k) (Fin m) ℂ)
    (v : Fin m ⊕ Fin k → ℂ) :
    v ∈ Submodule.span ℂ (Set.range (boundary_graphFrame A)) ↔
      ∀ j : Fin k, v (Sum.inr j) = ∑ i : Fin m, v (Sum.inl i) * A j i := by
  have hleft (c : Fin m → ℂ) (j : Fin m) :
      (∑ i, c i • boundary_graphFrame A i) (Sum.inl j) = c j := by
    simp only [Finset.sum_apply, Pi.smul_apply, boundary_graphFrame, Sum.elim_inl,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hright (c : Fin m → ℂ) (j : Fin k) :
      (∑ i, c i • boundary_graphFrame A i) (Sum.inr j) = ∑ i, c i * A j i := by
    simp only [Finset.sum_apply, Pi.smul_apply, boundary_graphFrame, Sum.elim_inr, smul_eq_mul]
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ j
    simp only [hleft, hright]
  · intro hv
    refine ⟨fun i ↦ v (Sum.inl i), ?_⟩
    funext j
    cases j with
    | inl i => exact hleft _ i
    | inr i => exact (hright _ i).trans (hv i).symm

private noncomputable def dualGraphCoordinates {V : Type} [AddCommGroup V] [Module ℂ V]
    {m k : ℕ} (B : Module.Basis (Fin m ⊕ Fin k) ℂ V) :
    Module.Dual ℂ V ≃ₗ[ℂ] (Fin k ⊕ Fin m → ℂ) :=
  (B.constr ℂ (M' := ℂ)).symm.trans (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.sumComm _ _))

private theorem map_dualGraph_span {V : Type} [AddCommGroup V] [Module ℂ V] {m k : ℕ}
    (B : Module.Basis (Fin m ⊕ Fin k) ℂ V) (A : Matrix (Fin k) (Fin m) ℂ) :
    (Submodule.span ℂ (Set.range fun j : Fin m ↦
      B (Sum.inl j) + ∑ i : Fin k, A i j • B (Sum.inr i))).dualAnnihilator.map
        (dualGraphCoordinates B).toLinearMap =
      Submodule.span ℂ (Set.range (boundary_graphFrame (-A.transpose))) := by
  let c := dualGraphCoordinates B
  let g := fun j : Fin m ↦ B (Sum.inl j) + ∑ i : Fin k, A i j • B (Sum.inr i)
  have heval (φ : Module.Dual ℂ V) (j : Fin m) :
      φ (g j) = c φ (Sum.inr j) + ∑ i : Fin k, c φ (Sum.inl i) * A i j := by
    change φ (B (Sum.inl j) + ∑ i : Fin k, A i j • B (Sum.inr i)) =
      φ (B (Sum.inl j)) + ∑ i : Fin k, φ (B (Sum.inr i)) * A i j
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm (A _ _) _]
  have hgraph (φ : Module.Dual ℂ V) :
      c φ ∈ Submodule.span ℂ (Set.range (boundary_graphFrame (-A.transpose))) ↔
        ∀ j, φ (g j) = 0 := by
    simp only [mem_boundaryGraph_iff, heval, Matrix.neg_apply, Matrix.transpose_apply, mul_neg,
      Finset.sum_neg_distrib, add_eq_zero_iff_eq_neg]
  have hspan (φ : Module.Dual ℂ V) :
      φ ∈ (Submodule.span ℂ (Set.range g)).dualAnnihilator ↔ ∀ j, φ (g j) = 0 := by
    rw [Submodule.mem_dualAnnihilator]
    change Submodule.span ℂ (Set.range g) ≤ LinearMap.ker φ ↔ ∀ j, φ (g j) = 0
    simp only [Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (hgraph φ).2 ((hspan φ).1 hφ)
  · intro hv
    have he : c (c.symm v) = v := c.apply_symm_apply v
    exact ⟨c.symm v, (hspan _).2 ((hgraph _).1 (he.symm ▸ hv)), he⟩

private def markedHomologyOrder :
    ((Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 4)) ≃ (Fin 2 × (Fin 4 ⊕ Fin 4)) where
  toFun
    | .inl (.inl i) => (0, .inl i)
    | .inl (.inr i) => (1, .inr i)
    | .inr (.inl i) => (0, .inr i)
    | .inr (.inr i) => (1, .inl i)
  invFun
    | (j, .inl i) => if j = 0 then .inl (.inl i) else .inr (.inr i)
    | (j, .inr i) => if j = 0 then .inr (.inl i) else .inl (.inr i)
  left_inv := by rintro ((i | i) | (i | i)) <;> rfl
  right_inv := by rintro ⟨j, i | i⟩ <;> fin_cases j <;> rfl

private abbrev markedFinSum : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private noncomputable def markedHomologyBasis : Module.Basis (Fin 8 ⊕ Fin 8) ℂ (ℂ ⊗[ℤ] Λ) :=
  (weil_chart_eigenBasis (weil_period_normalization 3 1)
    (weil_period_normalization_ne 3 1 (by decide))).reindex
      ((Equiv.sumCongr markedFinSum.symm markedFinSum.symm).trans markedHomologyOrder).symm

private theorem markedHomologyBasis_leading (a : Fin 4 ⊕ Fin 4) :
    markedHomologyBasis (Sum.inl (markedFinSum a)) =
      Sum.elim (fun i ↦ weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inl i))
        (fun i ↦ weil_period_eigen (weil_period_normalization 3 1) 1 (Sum.inr i)) a := by
  rw [markedHomologyBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply]
  change weil_chart_eigenBasis _ _ (markedHomologyOrder (Sum.inl (markedFinSum.symm (markedFinSum a)))) = _
  rw [Equiv.symm_apply_apply]
  cases a <;> rw [weil_chart_eigenBasis_apply] <;> rfl

private theorem markedHomologyBasis_tail (a : Fin 4 ⊕ Fin 4) :
    markedHomologyBasis (Sum.inr (markedFinSum a)) =
      Sum.elim (fun i ↦ weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inr i))
        (fun i ↦ weil_period_eigen (weil_period_normalization 3 1) 1 (Sum.inl i)) a := by
  rw [markedHomologyBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply]
  change weil_chart_eigenBasis _ _ (markedHomologyOrder (Sum.inr (markedFinSum.symm (markedFinSum a)))) = _
  rw [Equiv.symm_apply_apply]
  cases a <;> rw [weil_chart_eigenBasis_apply] <;> rfl

private def markedGraphBlock (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of (fun i j ↦ Matrix.fromBlocks A 0 0 A.transpose (markedFinSum.symm i) (markedFinSum.symm j))

private theorem markedCoverFiltration_eq_graph (τ : wtr_Domain 4) :
    BoundaryPeriodTorus.filtration τ = Submodule.span ℂ (Set.range fun j : Fin 8 ↦
      markedHomologyBasis (Sum.inl j) +
        ∑ i : Fin 8, markedGraphBlock (wtr_toMat 4 τ) i j • markedHomologyBasis (Sum.inr i)) := by
  let A := wtr_toMat 4 τ
  let g := fun j : Fin 8 ↦ markedHomologyBasis (Sum.inl j) +
    ∑ i : Fin 8, markedGraphBlock A i j • markedHomologyBasis (Sum.inr i)
  have hframe : weil_period_frame (weil_period_normalization 3 1) A = g ∘ markedFinSum := by
    funext a
    change weil_period_frame (weil_period_normalization 3 1) A a =
      markedHomologyBasis (Sum.inl (markedFinSum a)) +
        ∑ i : Fin 8, markedGraphBlock A i (markedFinSum a) • markedHomologyBasis (Sum.inr i)
    rw [← markedFinSum.sum_comp (fun i ↦ markedGraphBlock A i (markedFinSum a) •
      markedHomologyBasis (Sum.inr i)), Fintype.sum_sum_type, markedHomologyBasis_leading]
    cases a <;>
      simp only [weil_period_frame, Sum.elim_inl, Sum.elim_inr, markedHomologyBasis_tail,
        markedGraphBlock, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
        add_zero]
  change Submodule.span ℂ (Set.range (weil_period_frame (weil_period_normalization 3 1) A)) =
    Submodule.span ℂ (Set.range g)
  rw [hframe, Set.range_comp, markedFinSum.range_eq_univ, Set.image_univ]

private noncomputable def markedPeriodReadout : (Fin 8 → Fin 8 → ℂ) →L[ℂ] (Fin (4 ^ 2) → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun F k :=
      let ij := finProdFinEquiv.symm (Fin.cast (sq 4) k)
      Neg.neg (F (markedFinSum (Sum.inl ij.2)) (markedFinSum (Sum.inl ij.1)))
    map_add' F G := by
      funext k
      simp only [Pi.add_apply, neg_add]
    map_smul' c F := by
      funext k
      simp only [Pi.smul_apply, RingHom.id_apply, smul_neg] }

private theorem markedPeriodReadout_graph (τ : wtr_Domain 4) :
    markedPeriodReadout (-(markedGraphBlock (wtr_toMat 4 τ)).transpose) = τ.val := by
  funext k
  let ij := finProdFinEquiv.symm (Fin.cast (sq 4) k)
  change Neg.neg ((-(markedGraphBlock (wtr_toMat 4 τ)).transpose)
    (markedFinSum (Sum.inl ij.2)) (markedFinSum (Sum.inl ij.1))) = τ.val k
  simp only [Matrix.neg_apply, neg_neg, Matrix.transpose_apply, markedGraphBlock, Matrix.of_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, wtr_toMat, ij, Prod.mk.eta,
    Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq]

section MarkedCoverGraph

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

private theorem paperFibre_generator_on_periods {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n} {x : ComplexPoint (K.paper D)}
    (mark : PaperFibreMarking K D hn x) :
    ∃ A : (Fin (dim (paperFibre K D hn x).left) → ℂ) →ₗ[ℂ]
        (Fin (dim (paperFibre K D hn x).left) → ℂ),
      ∀ l : Λ, A (mark.lattice l).val = (mark.lattice (weil_period_omega l)).val := by
  let X := paperFibre K D hn x
  letI : IsProjective X.hom := mark.projective
  let P := mark.presentation.pair
  let j : QuadraticAlgebra ℤ (-3) 0 := ⟨0, 1⟩
  let a : Over.mk P.1.val.f ⟶ Over.mk P.1.val.f := Over.homMk (P.2.act j) (P.2.act_over j)
  let e := mark.presentation.fibreIso hn
  let f : X ⟶ X := e.hom ≫ a ≫ e.inv
  have hloop (l : Λ) (t : ℝ) :
      Point.map f (abelianLatticeLoop X (mark.lattice l) (t : UnitAddCircle)) =
        abelianLatticeLoop X (mark.lattice (weil_period_omega l)) (t : UnitAddCircle) :=
    congrFun (mark.order l) (t : UnitAddCircle)
  have hline (p : abelianPeriodLattice X) (t : ℝ) :
      (complexExponential X (dim X.left) (t • (p : Fin (dim X.left) → ℂ))).toMul =
        abelianLatticeLoop X p (t : UnitAddCircle) := by
    rw [complexExponential_smul]
    rfl
  have hpoint := hloop 0 0
  simp only [← hline, zero_smul, complexExponential_zero] at hpoint
  letI : IsMonHom f := G34PaperModuliU4cPointed.isMonHom_of_pointed f hpoint
  obtain ⟨A, hA⟩ := spec_abelianHom_analyticRepresentation f
  refine ⟨A, fun l ↦ linear_eq_of_exponential_along_lines (X := X) (fun t ↦ ?_)⟩
  have hs : A (t • (mark.lattice l).val) = t • A (mark.lattice l).val :=
    (A.restrictScalars ℝ).map_smul t (mark.lattice l).val
  rw [← hs, hA, hline, hline]
  exact hloop l t

private theorem paperFibre_normalizedFiltration {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n} {x : ComplexPoint (K.paper D)}
    (mark : PaperFibreMarking K D hn x) :
    letI := mark.projective
    let C := mark.coordinates.toIntLinearEquiv.baseChange ℤ ℂ Λ _
    let F := mark.uniformization.filtration.map C.symm.toLinearMap
    Module.finrank ℂ F = 8 ∧
      (∀ v ∈ F, weil_period_omegaC v ∈ F) ∧
      b2_IsRiemannForm Λ F (weil_period_E (weil_period_diag 3 1)) := by
  let X := paperFibre K D hn x
  letI : IsProjective X.hom := mark.projective
  let F := mark.uniformization.filtration
  let C := mark.coordinates.toIntLinearEquiv.baseChange ℤ ℂ Λ (Fin mark.uniformization.rank → ℤ)
  change Module.finrank ℂ (F.map C.symm.toLinearMap) = 8 ∧
    (∀ v ∈ F.map C.symm.toLinearMap, weil_period_omegaC v ∈ F.map C.symm.toLinearMap) ∧ _
  refine ⟨?_, ?_, riemann_of_markedCubic mark.coordinates.toIntLinearEquiv F mark.form
    mark.riemann mark.polarization⟩
  · have hbase : Module.finrank ℂ (ℂ ⊗[ℤ] Λ) = 16 := by
      rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card]
      decide
    have hcoeff := C.finrank_eq
    rw [hbase] at hcoeff
    have hsum := Submodule.finrank_add_eq_of_isCompl mark.uniformization.weightOne
    change Module.finrank ℂ F +
      Module.finrank ℂ (b2_conjSubmodule (Fin mark.uniformization.rank → ℤ) F) = _ at hsum
    rw [b2a_finrank_conjSubmodule, ← hcoeff] at hsum
    rw [← (C.symm.submoduleMap F).finrank_eq]
    omega
  · let μ := (mark.coordinates.symm.trans mark.lattice).toAddMonoidHom
    let B := mark.lattice.toIntLinearEquiv.baseChange ℤ ℂ Λ (abelianPeriodLattice X)
    let q := (b2_abelianEval X).comp B.toLinearMap
    have hmaps : B.toLinearMap.comp C.symm.toLinearMap = b2_cplxMap μ := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a l
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, C, B, ← LinearEquiv.baseChange_symm,
        LinearEquiv.baseChange_tmul, b2_cplxMap, LinearMap.baseChange_tmul]
      rfl
    have hFiltration : F.map C.symm.toLinearMap = LinearMap.ker q := by
      have h := mark.filtration_map_eq_abelianF
      change F.map (b2_cplxMap μ) = LinearMap.ker (b2_abelianEval X) at h
      rw [show q = (b2_abelianEval X).comp B.toLinearMap from rfl, LinearMap.ker_comp, ← h,
        ← hmaps, Submodule.map_comp, Submodule.comap_map_eq_of_injective B.injective]
    obtain ⟨A, hA⟩ := paperFibre_generator_on_periods mark
    have hq (a : ℂ) (l : Λ) : q (a ⊗ₜ[ℤ] l) = a • (mark.lattice l).val := by
      simp only [q, B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul,
        b2_abelianEval, LinearMap.liftBaseChange_tmul]
      rfl
    have haction : q.comp weil_period_omegaC = A.comp q := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a l
      change q (a ⊗ₜ[ℤ] weil_period_omega l) = A (q (a ⊗ₜ[ℤ] l))
      rw [hq, hq, map_smul, hA]
    change ∀ v ∈ F.map C.symm.toLinearMap, weil_period_omegaC v ∈ F.map C.symm.toLinearMap
    rw [hFiltration]
    intro v hv
    change q (weil_period_omegaC v) = 0
    have hv0 : q v = 0 := hv
    exact (LinearMap.congr_fun haction v).trans (by rw [LinearMap.comp_apply, hv0, map_zero])

private theorem paperFibre_hasBoundedMarkedCover {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n} {x : ComplexPoint (K.paper D)}
    (mark : PaperFibreMarking K D hn x) :
    letI := mark.projective
    ∃ period : wtr_Domain 4, mark.uniformization.filtration = (BoundaryPeriodTorus.filtration period).map
      (mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ) := by
  letI := mark.projective
  let C := mark.coordinates.toIntLinearEquiv.baseChange ℤ ℂ Λ (Fin mark.uniformization.rank → ℤ)
  let F := mark.uniformization.filtration.map C.symm.toLinearMap
  let N := F ⊓ Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ))
  let P := F ⊓ Module.End.eigenspace weil_period_omegaC (Complex.I * (Real.sqrt 3 : ℂ))
  obtain ⟨hrank, hstable, hR⟩ := paperFibre_normalizedFiltration mark
  have hsum : Module.finrank ℂ N + Module.finrank ℂ P = 8 :=
    (markedEigenspace_finrank_sum F hstable).trans hrank
  obtain ⟨hneg, hpos⟩ : Module.finrank ℂ N ≤ 4 ∧ Module.finrank ℂ P ≤ 4 :=
    markedEigenspace_finrank_bounds F hR
  have balanced (a b : ℕ) (hs : a + b = 8) (ha : a ≤ 4) (hb : b ≤ 4) : a = 4 ∧ b = 4 := by
    omega
  obtain ⟨hneg_eq, hpos_eq⟩ := balanced (Module.finrank ℂ N) (Module.finrank ℂ P) hsum hneg hpos
  exact boundedPeriod_of_normalizedFiltration C mark.uniformization.filtration hrank hneg_eq hpos_eq hR

section PeriodPairing

open HodgeLean.Topology.RationalSheafComparison (sheafPullback)

variable (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]

private noncomputable def periodPairingEquiv :
    (ℂ ⊗[ℚ] HQ X 1) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℤ] b2_abelianLattice X) :=
  (LinearEquiv.baseChange ℚ ℂ _ _ (b60b_periodLinearEquiv X)).trans
    (LinearEquiv.ofBijective _ (b2bpol_pairing_bijective (b2_abelianLattice X)))

private theorem periodPairingEquiv_toLinearMap :
    (periodPairingEquiv X).toLinearMap = b2_abelianPairing X := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  apply TensorProduct.AlgebraTensorModule.ext
  intro d l
  rfl

private theorem periodPairingEquiv_map_holomorphic :
    (complexHolomorphicH1 X).map (periodPairingEquiv X).toLinearMap =
      (b2_abelianF X).dualAnnihilator := by
  letI := (finiteBetti_abelian X).finite 1
  have hH : (abelianWeightOneHodgeStructure X).H (1, 0) = complexHolomorphicH1 X := by
    change cohomologyHodgePiece X 1 (1, 0) = _
    rw [spec_g4_cohomologyHodgePiece_one_eq X, latticeHodgePieces, if_pos rfl]
  rw [periodPairingEquiv_toLinearMap, ← b2_abelianHodgeF_eq X, b2_abelianHodgeF,
    Subspace.dualCoannihilator_dualAnnihilator_eq, hH]

private theorem complexPeriod_on_tmul (c : ℂ) (x : HQ X 1) (l : b2_abelianLattice X) :
    complexAbelianPeriod X (c ⊗ₜ[ℚ] x) l = c * (abelianPeriod X x l : ℂ) := by
  simp only [complexAbelianPeriod, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.compLeft_apply,
    Algebra.linearMap_apply, Pi.smul_apply, smul_eq_mul]
  change c * algebraMap ℚ ℂ (abelianPeriod X x l) = c * (abelianPeriod X x l : ℂ)
  rfl

private theorem periodPairingEquiv_natural
    {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y))
    (e : b2_abelianLattice X ≃+ b2_abelianLattice Y)
    (hf : ∀ (x : HQ Y 1) (l : b2_abelianLattice X),
      abelianPeriod X (sheafPullback f 1 x) l = abelianPeriod Y x (e l)) :
    (periodPairingEquiv X).toLinearMap.comp
        ((HodgeLean.Foundations.CupProductOfNatural.sheafPullbackLinear f 1).baseChange ℂ) =
      (b2_cplxMap e.toAddMonoidHom).dualMap.comp (periodPairingEquiv Y).toLinearMap := by
  rw [periodPairingEquiv_toLinearMap, periodPairingEquiv_toLinearMap]
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  apply TensorProduct.AlgebraTensorModule.ext
  intro d l
  change b2_abelianPairing X
      ((HodgeLean.Foundations.CupProductOfNatural.sheafPullbackLinear f 1).baseChange ℂ
        (c ⊗ₜ[ℚ] x)) (d ⊗ₜ[ℤ] l) =
    b2_abelianPairing Y (c ⊗ₜ[ℚ] x) (b2_cplxMap e.toAddMonoidHom (d ⊗ₜ[ℤ] l))
  rw [LinearMap.baseChange_tmul, b2_cplxMap, LinearMap.baseChange_tmul,
    b2a_pairing_tmul, b2a_pairing_tmul, complexPeriod_on_tmul, complexPeriod_on_tmul]
  have hpull : HodgeLean.Foundations.CupProductOfNatural.sheafPullbackLinear f 1 x =
      sheafPullback f 1 x := rfl
  have hel : e.toAddMonoidHom.toIntLinearMap l = e l := rfl
  rw [hpull, hel, hf x l]

end PeriodPairing

private noncomputable def complexifiedMarking {L L' : Type} [AddCommGroup L] [AddCommGroup L']
    (e : L ≃+ L') : (ℂ ⊗[ℤ] L) ≃ₗ[ℂ] (ℂ ⊗[ℤ] L') :=
  e.toIntLinearEquiv.baseChange ℤ ℂ L L'

private theorem complexifiedMarking_trans {L L' L'' : Type}
    [AddCommGroup L] [AddCommGroup L'] [AddCommGroup L'']
    (e : L ≃+ L') (f : L' ≃+ L'') :
    (complexifiedMarking (e.trans f)).toLinearMap =
      (complexifiedMarking f).toLinearMap.comp (complexifiedMarking e).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a l
  simp only [complexifiedMarking, LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul,
    LinearMap.comp_apply]
  rfl

private theorem map_dualAnnihilator {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (F : Submodule ℂ V) :
    (F.map e.toLinearMap).dualAnnihilator.map e.dualMap.toLinearMap = F.dualAnnihilator := by
  ext φ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 fun v hv ↦
      (Submodule.mem_dualAnnihilator _).1 hψ (e v) (Submodule.mem_map_of_mem hv)
  · intro hφ
    refine ⟨e.dualMap.symm φ, (Submodule.mem_dualAnnihilator _).2 ?_, e.dualMap.apply_symm_apply φ⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    exact (LinearMap.congr_fun (e.dualMap.apply_symm_apply φ) v).trans
      ((Submodule.mem_dualAnnihilator _).1 hφ v hv)

variable {n : ℕ} {M : OrdinaryModel n} {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n}
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom] [IsSeparated (K.paper D).hom]
    {U : Opens (ComplexPoint (K.paper D))} {y : U} {seed : PaperFibreMarking K D hn y.val}

variable (fibre : ∀ b : U, PaperFibreMarking K D hn b.val)
    (product : letI := seed.projective
      RelativePolarizationMarking.IntegralProductMarking (K.paperFamily D hn)
        (fun b : U ↦ b.val) (paperFibre K D hn y.val) (fun b ↦ (fibre b).projective))
    (continued : ∀ (b : U) l,
      letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
      letI : IsProjective (paperFibre K D hn b.val).hom := (fibre b).projective
      (fibre b).lattice l = product.lattice b ((product.lattice y).symm (seed.lattice l)))

set_option maxRecDepth 2048 in
include continued in
private theorem transportedDegreeOne_eq_markedCoverAnnihilator
    (period : U → wtr_Domain 4)
    (hcover : ∀ b : U, letI := (fibre b).projective
      (fibre b).uniformization.filtration = (BoundaryPeriodTorus.filtration (period b)).map
        ((fibre b).coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ)) :
    letI := seed.projective
    let e := complexifiedMarking (seed.lattice.trans (product.lattice y).symm)
    ∀ b : U, (RelativeDegreeOneFrames.transportedDegreeOneHodgePlane (K.paperFamily D hn)
      b.val (fibre b).projective (product.fibre b)).map
        ((periodPairingEquiv (paperFibre K D hn y.val)).trans e.dualMap).toLinearMap =
          (BoundaryPeriodTorus.filtration (period b)).dualAnnihilator := by
  letI := seed.projective
  dsimp only
  intro b
  letI := (fibre b).projective
  let X := paperFibre K D hn y.val
  let Y := paperFibre K D hn b.val
  let m : Λ ≃+ b2_abelianLattice X := seed.lattice.trans (product.lattice y).symm
  let eb : b2_abelianLattice X ≃+ b2_abelianLattice Y := product.lattice b
  let F := BoundaryPeriodTorus.filtration (period b)
  let T := complexifiedMarking (fibre b).lattice
  have he : m.trans eb = (fibre b).lattice := by
    apply AddEquiv.ext
    intro l
    exact (continued b l).symm
  have heC : T.toLinearMap = (complexifiedMarking eb).toLinearMap.comp
      (complexifiedMarking m).toLinearMap := by
    rw [← complexifiedMarking_trans, he]
  have hF : b2_abelianF Y = F.map T.toLinearMap := by
    rw [← (fibre b).filtration_map_eq_abelianF,
      hcover b, ← Submodule.map_comp]
    congr 1
    apply TensorProduct.AlgebraTensorModule.ext
    intro a l
    change b2_cplxMap ((fibre b).coordinates.symm.trans (fibre b).lattice).toAddMonoidHom
      ((complexifiedMarking (fibre b).coordinates) (a ⊗ₜ[ℤ] l)) = T (a ⊗ₜ[ℤ] l)
    simp only [T, complexifiedMarking, LinearEquiv.baseChange_tmul, b2_cplxMap,
      LinearMap.baseChange_tmul]
    change a ⊗ₜ[ℤ] (fibre b).lattice ((fibre b).coordinates.symm ((fibre b).coordinates l)) =
      a ⊗ₜ[ℤ] (fibre b).lattice l
    rw [AddEquiv.symm_apply_apply]
  let f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom ⟨product.fibre b, (product.fibre b).continuous⟩
  let pull := (HodgeLean.Foundations.CupProductOfNatural.sheafPullbackLinear f 1).baseChange ℂ
  have hperiod (x : HQ Y 1) (l : b2_abelianLattice X) :
      abelianPeriod X (HodgeLean.Topology.RationalSheafComparison.sheafPullback f 1 x) l =
        abelianPeriod Y x (eb l) := product.preservesPeriods b x l
  have hpair := periodPairingEquiv_natural X (Y := Y) f eb hperiod
  have hcomp : ((periodPairingEquiv X).trans (complexifiedMarking m).dualMap).toLinearMap.comp pull =
      T.dualMap.toLinearMap.comp (periodPairingEquiv Y).toLinearMap := by
    apply LinearMap.ext
    intro ξ
    apply LinearMap.ext
    intro v
    change ((periodPairingEquiv X).toLinearMap.comp pull) ξ (complexifiedMarking m v) =
      periodPairingEquiv Y ξ (T.toLinearMap v)
    rw [heC, LinearMap.comp_apply]
    exact LinearMap.congr_fun (LinearMap.congr_fun hpair ξ) (complexifiedMarking m v)
  change ((complexHolomorphicH1 Y).map pull).map
      ((periodPairingEquiv X).trans (complexifiedMarking m).dualMap).toLinearMap = F.dualAnnihilator
  rw [← Submodule.map_comp, hcomp, Submodule.map_comp, periodPairingEquiv_map_holomorphic, hF]
  exact map_dualAnnihilator T F

include continued in
/-- The cover filtration of a continued normalized marking determines the bounded graph
period and the graph of the same transported degree-one Hodge plane.
Source: G34 v1.5, proof of `thm:transfer`, TeX 369–371 (checked against source), and
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§1.2–1.3 and 9.6. -/
private theorem transportedDegreeOne_hasMarkedCoverGraph :
    letI := seed.projective
    ∃ period : U → wtr_Domain 4,
      (∀ b : U,
        letI := (fibre b).projective
        (fibre b).uniformization.filtration = (BoundaryPeriodTorus.filtration (period b)).map
          ((fibre b).coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ)) ∧
      ∃ (c : (ℂ ⊗[ℚ] HQ (paperFibre K D hn y.val) 1) ≃ₗ[ℂ] (Fin 8 ⊕ Fin 8 → ℂ))
        (Z : U → Fin 8 → Fin 8 → ℂ) (read : (Fin 8 → Fin 8 → ℂ) →L[ℂ] (Fin (4 ^ 2) → ℂ)),
        (∀ b, read (Z b) = (period b).val) ∧
        ∀ b : U, (RelativeDegreeOneFrames.transportedDegreeOneHodgePlane (K.paperFamily D hn)
          b.val (fibre b).projective (product.fibre b)).map c.toLinearMap =
            Submodule.span ℂ (Set.range (boundary_graphFrame (Z b))) := by
  letI := seed.projective
  choose period hcover using fun b : U ↦ paperFibre_hasBoundedMarkedCover (fibre b)
  let e := complexifiedMarking (seed.lattice.trans (product.lattice y).symm)
  let c := (periodPairingEquiv (paperFibre K D hn y.val)).trans e.dualMap
  refine ⟨period, hcover, c.trans (dualGraphCoordinates markedHomologyBasis),
    (fun b ↦ -(markedGraphBlock (wtr_toMat 4 (period b))).transpose), markedPeriodReadout,
    (fun b ↦ markedPeriodReadout_graph (period b)), ?_⟩
  intro b
  have h := transportedDegreeOne_eq_markedCoverAnnihilator fibre product continued period hcover b
  change (RelativeDegreeOneFrames.transportedDegreeOneHodgePlane (K.paperFamily D hn)
    b.val (fibre b).projective (product.fibre b)).map c.toLinearMap =
      (BoundaryPeriodTorus.filtration (period b)).dualAnnihilator at h
  rw [show (c.trans (dualGraphCoordinates markedHomologyBasis)).toLinearMap =
    (dualGraphCoordinates markedHomologyBasis).toLinearMap.comp c.toLinearMap from rfl,
    Submodule.map_comp, h, markedCoverFiltration_eq_graph]
  exact map_dualGraph_span markedHomologyBasis (markedGraphBlock (wtr_toMat 4 (period b)))

include continued in
private theorem chart_of_continuedMarkings {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E U] [T2Space U] [SecondCountableTopology U]
    [IsManifold 𝓘(ℂ, E) ω U] [Module.Finite ℚ (HQ (paperFibre K D hn y.val) 1)]
    (hq : an_IsHom (an_manifoldSpace E U) (f4_analytification (K.paper D)) (fun b : U ↦ b.val))
    (hS : an_IsHom (anrem_openSpace (f4_analytification (K.paper D)) U.isOpen)
      (an_manifoldSpace E U) id) :
    Nonempty (PaperLocalMarkedPeriodChart K D hn U y seed) := by
  letI := seed.projective
  obtain ⟨period, hCover, c, Z, read, hread, hGraph⟩ :=
    transportedDegreeOne_hasMarkedCoverGraph fibre product continued
  refine ⟨⟨fibre, product, continued, period, hCover, ?_⟩⟩
  exact MarkedPeriodGraph.isHom_of_markedGraph (K.paper D) (K.paperFamily D hn) (fun b : U ↦ b.val) hq
    (paperFibre K D hn y.val) product.fibre ⟨product.product, product.on_fibre⟩
    (fun b ↦ (fibre b).projective) c period Z read hread hGraph _ hS

#print axioms transportedDegreeOne_hasMarkedCoverGraph
#print axioms chart_of_continuedMarkings

end MarkedCoverGraph

/-- Proofs for continuing one ordered marking across a paper neighborhood.
Source: G34 v1.5, `lem:constancy` and proof of `thm:transfer`, TeX 209–214 and 369–371
(checked against source). -/
theorem paperFamily_hasLocalMarkedPeriodChart_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (x : ComplexPoint (K.paper D))
    (hsym : ∃ W : Opens (ComplexPoint (K.paper D)), x ∈ W ∧
      ∀ (b : W) (P : PaperFibrePresentation K D b.val), P.IsSymmetric hn) :
    paperFamily_hasLocalMarkedPeriodChart_target K D hn x := by
  obtain ⟨U, d, _, _, _, _, hxU, _, hq, hS⟩ := f4_exists_contractibleManifoldChart (K.paper D) x
  have hpres (b : ComplexPoint (K.paper D)) : Nonempty (PaperFibrePresentation K D b) := by
    let q := b.left ≫ (G34PaperModuli.paperModuliOpens K.ptK D.obj D.thetaType D.w).ι
    have hq' : q ≫ K.πK = 𝟙 _ := (Category.assoc _ _ _).trans (Over.w b)
    obtain ⟨u, hu⟩ := K.fine.pt_surjective ℂ (𝟙 _) ⟨q, hq'⟩
    exact ⟨⟨u, congrArg Subtype.val hu⟩⟩
  have hfibre (b : ComplexPoint (K.paper D)) :
      IsProjective (paperFibre K D hn b).hom ∧ Smooth (paperFibre K D hn b).hom := by
    obtain ⟨P⟩ := hpres b
    let e := P.fibreIso hn
    haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    haveI : Smooth (Over.mk P.pair.1.val.f).hom := P.pair.1.val.bundle.smooth
    haveI : IsProjective (Over.mk P.pair.1.val.f).hom :=
      FLTComplexAdapters.isProjective_hom P.pair.1.val
    show IsProjective (b1_complexFiber (K.paperFamily D hn) b).total.hom ∧
      Smooth (b1_complexFiber (K.paperFamily D hn) b).total.hom
    rw [← Over.w e.hom]
    exact ⟨AnalytificationChow_isProjective_comp_of_isClosedImmersion e.hom.left _, inferInstance⟩
  haveI : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (Fin d → ℂ) U
  refine ⟨U, hxU, isPathConnected_iff_pathConnectedSpace.mpr
    (inferInstanceAs (PathConnectedSpace U)), fun y seed ↦ ?_⟩
  have hP (b : U) : IsProjective (paperFibre K D hn b.val).hom := (hfibre b.val).1
  obtain ⟨product, -, -, hline⟩ :=
    G34PaperFamilyFibreComparison.paperFamily_actualLine_in_product K D hn U y seed hP
  have hmark := fun b : U ↦ (hline b (Classical.choice (hpres b.val))).2
  choose fibre _ continued using hmark
  letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
  letI : IsIntegral (paperFibre K D hn y.val).left :=
    b1_baseChange_isIntegral_of_field (K.paperFamily D hn) y.val.left
  haveI : Smooth (paperFibre K D hn y.val).hom := (hfibre y.val).2
  haveI : Module.Finite ℚ (HQ (paperFibre K D hn y.val) 1) :=
    (finbetti_finiteBetti (paperFibre K D hn y.val)).finite 1
  exact chart_of_continuedMarkings fibre product continued hq hS

#print axioms paperFamily_hasLocalMarkedPeriodChart_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod
