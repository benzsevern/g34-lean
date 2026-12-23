module
-- shake: keep-all

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Analytic.Constructions

public section

noncomputable section
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

namespace BoundaryGraphColumnsProofs

variable {n r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]

/-- The chart matrix of a column family: column `k` is `π (τ k u)`.
Source: Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 1, §5 (affine charts of
the Grassmannian). -/
def chartMatrix (π : E →ₗ[ℂ] (Fin r → ℂ)) (τ : Fin r → (Fin n → ℂ) → E) (u : Fin n → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun j k ↦ π (τ k u) j

/-- The column family normalized by the chart: `τ · (π ∘ τ)⁻¹`.
Source: Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 1, §5. -/
def normalized (π : E →ₗ[ℂ] (Fin r → ℂ)) (τ : Fin r → (Fin n → ℂ) → E) (i : Fin r)
    (u : Fin n → ℂ) : E :=
  ∑ k, (chartMatrix π τ u)⁻¹ k i • τ k u

theorem chartMatrix_isUnit {π : E →ₗ[ℂ] (Fin r → ℂ)} {τ : Fin r → (Fin n → ℂ) → E}
    {u : Fin n → ℂ} (h : LinearIndependent ℂ (fun k ↦ π (τ k u))) :
    IsUnit (chartMatrix π τ u) :=
  Matrix.linearIndependent_col_iff_isUnit.mp h

theorem chartMatrix_det_ne_zero {π : E →ₗ[ℂ] (Fin r → ℂ)} {τ : Fin r → (Fin n → ℂ) → E}
    {u : Fin n → ℂ} (h : LinearIndependent ℂ (fun k ↦ π (τ k u))) :
    (chartMatrix π τ u).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (chartMatrix_isUnit h)).ne_zero

theorem linearIndependent_of_det_ne_zero {π : E →ₗ[ℂ] (Fin r → ℂ)}
    {τ : Fin r → (Fin n → ℂ) → E} {u : Fin n → ℂ} (h : (chartMatrix π τ u).det ≠ 0) :
    LinearIndependent ℂ (fun k ↦ π (τ k u)) :=
  Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

theorem map_normalized {π : E →ₗ[ℂ] (Fin r → ℂ)} {τ : Fin r → (Fin n → ℂ) → E}
    {u : Fin n → ℂ} (h : LinearIndependent ℂ (fun k ↦ π (τ k u))) (i : Fin r) :
    π (normalized π τ i u) = Pi.single i 1 := by
  have hM := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (chartMatrix_isUnit h))
  funext j
  have hji := congrFun (congrFun hM j) i
  rw [Matrix.mul_apply, Matrix.one_apply] at hji
  rw [Pi.single_apply, ← hji, normalized, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem normalized_mem_span (π : E →ₗ[ℂ] (Fin r → ℂ)) (τ : Fin r → (Fin n → ℂ) → E)
    (i : Fin r) (u : Fin n → ℂ) :
    normalized π τ i u ∈ Submodule.span ℂ (Set.range fun k ↦ τ k u) :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem linearIndependent_of_map_single {π : E →ₗ[ℂ] (Fin r → ℂ)} {v : Fin r → E}
    (h : ∀ i, π (v i) = Pi.single i 1) : LinearIndependent ℂ v := by
  apply LinearIndependent.of_comp π
  have hv : (π ∘ v) = ⇑(Pi.basisFun ℂ (Fin r)) := by
    funext i
    rw [Function.comp_apply, h i, Pi.basisFun_apply]
  rw [hv]
  exact (Pi.basisFun ℂ (Fin r)).linearIndependent

theorem eq_of_map_eq {π : E →ₗ[ℂ] (Fin r → ℂ)} {S : Submodule ℂ E}
    (hS : Disjoint S (LinearMap.ker π)) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (h : π x = π y) : x = y := by
  have hm : x - y ∈ S ⊓ LinearMap.ker π :=
    Submodule.mem_inf.mpr ⟨S.sub_mem hx hy, by rw [LinearMap.mem_ker, map_sub, h, sub_self]⟩
  rw [hS.eq_bot, Submodule.mem_bot, sub_eq_zero] at hm
  exact hm

theorem span_eq_of_map_single {π : E →ₗ[ℂ] (Fin r → ℂ)} {S : Submodule ℂ E}
    (hS : Disjoint S (LinearMap.ker π)) {v : Fin r → E} (hv : ∀ i, v i ∈ S)
    (h : ∀ i, π (v i) = Pi.single i 1) : Submodule.span ℂ (Set.range v) = S := by
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)) fun x hx ↦ ?_
  have hy : ∑ i, π x i • v i ∈ S := Submodule.sum_mem _ fun i _ ↦ S.smul_mem _ (hv i)
  have hxy : x = ∑ i, π x i • v i := by
    refine eq_of_map_eq hS hx hy ?_
    rw [map_sum]
    simp only [map_smul, h]
    funext j
    simp [Pi.single_apply]
  rw [hxy]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem det_analyticAt {m : Type*} [Fintype m] [DecidableEq m]
    {A : (Fin n → ℂ) → Matrix m m ℂ} {x : Fin n → ℂ}
    (hA : ∀ j k, AnalyticAt ℂ (fun u ↦ A u j k) x) :
    AnalyticAt ℂ (fun u ↦ (A u).det) x := by
  have hdet : (fun u ↦ (A u).det) =
      fun u ↦ ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A u (σ i) i :=
    funext fun u ↦ Matrix.det_apply' _
  rw [hdet]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hA _ _)

theorem adjugate_analyticAt {m : Type*} [Fintype m] [DecidableEq m]
    {A : (Fin n → ℂ) → Matrix m m ℂ} {x : Fin n → ℂ}
    (hA : ∀ j k, AnalyticAt ℂ (fun u ↦ A u j k) x) (k i : m) :
    AnalyticAt ℂ (fun u ↦ (A u).adjugate k i) x := by
  simp only [Matrix.adjugate_apply]
  refine det_analyticAt fun a b ↦ ?_
  by_cases h : a = i
  · subst h
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hA a b

theorem inv_analyticAt {m : Type*} [Fintype m] [DecidableEq m]
    {A : (Fin n → ℂ) → Matrix m m ℂ} {x : Fin n → ℂ}
    (hA : ∀ j k, AnalyticAt ℂ (fun u ↦ A u j k) x) (hdet : (A x).det ≠ 0) (k i : m) :
    AnalyticAt ℂ (fun u ↦ (A u)⁻¹ k i) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((det_analyticAt hA).inv hdet).fun_mul (adjugate_analyticAt hA k i)

theorem chartMatrix_entry_analyticAt {π : E →ₗ[ℂ] (Fin r → ℂ)}
    {τ : Fin r → (Fin n → ℂ) → E} {x : Fin n → ℂ}
    (hτ : ∀ k, AnalyticAt ℂ (fun u ↦ d1_coord E (τ k u)) x) (j k : Fin r) :
    AnalyticAt ℂ (fun u ↦ chartMatrix π τ u j k) x := by
  let L : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ) ∘ₗ π ∘ₗ (d1_coord E).symm.toLinearMap)
  have h : (fun u ↦ chartMatrix π τ u j k) = fun u ↦ L (d1_coord E (τ k u)) := by
    funext u
    simp [L, chartMatrix]
  rw [h]
  exact (L.analyticAt _).comp (hτ k)

theorem normalized_analyticAt {π : E →ₗ[ℂ] (Fin r → ℂ)} {τ : Fin r → (Fin n → ℂ) → E}
    {x : Fin n → ℂ} (hτ : ∀ k, AnalyticAt ℂ (fun u ↦ d1_coord E (τ k u)) x)
    (h : LinearIndependent ℂ (fun k ↦ π (τ k x))) (i : Fin r) :
    AnalyticAt ℂ (fun u ↦ d1_coord E (normalized π τ i u)) x := by
  simp only [normalized, map_sum, map_smul]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦
    (inv_analyticAt (chartMatrix_entry_analyticAt hτ) (chartMatrix_det_ne_zero h) k i).fun_smul
      (hτ k)

end BoundaryGraphColumnsProofs

open BoundaryGraphColumnsProofs in
set_option maxHeartbeats 400000 in
theorem boundary_graph_columns_aux {n r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E]
    (P : (Fin n → ℍ) → Submodule ℂ E) (π : E →ₗ[ℂ] (Fin r → ℂ))
    (U U₀ : TopologicalSpace.Opens (Fin n → ℂ))
    (hboundary : ∀ u ∈ U, u ∉ boundary_punctured n → u ∈ U₀)
    (τ₀ : Fin r → (Fin n → ℂ) → E)
    (hτ₀ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord E (τ₀ i u)) U₀)
    (hτ₀π : ∀ u ∈ U₀, LinearIndependent ℂ (fun i ↦ π (τ₀ i u)))
    (hτ₀span : ∀ z, (boundary_cover n z).val ∈ U₀ →
      Submodule.span ℂ (Set.range fun i ↦ τ₀ i (boundary_cover n z).val) = P z)
    (hloc : ∀ a ∈ U, a ∈ boundary_punctured n →
      ∃ Ua : TopologicalSpace.Opens (Fin n → ℂ), a ∈ Ua ∧
        ∃ τ : Fin r → (Fin n → ℂ) → E,
          (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord E (τ i u)) Ua) ∧
          (∀ u ∈ Ua, LinearIndependent ℂ (fun i ↦ τ i u)) ∧
          (∀ z, (boundary_cover n z).val ∈ Ua →
            Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover n z).val) = P z))
    (htrans : ∀ z, (boundary_cover n z).val ∈ U → Disjoint (P z) (LinearMap.ker π)) :
    ∃ σ : Fin r → (Fin n → ℂ) → E,
      (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord E (σ i u)) U) ∧
      (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
      (∀ z, (boundary_cover n z).val ∈ U →
        Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) = P z) ∧
      ∀ u ∈ U, ∀ i, π (σ i u) = Pi.single i 1 := by
  classical
  choose! Uloc hUloc τloc hτloc hindloc hspanloc using hloc
  have hlift : ∀ v ∈ boundary_punctured n, ∃ z, (boundary_cover n z).val = v :=
    fun v hv ↦ ⟨_, congrArg Subtype.val (boundary_cover_principalLift ⟨v, hv⟩)⟩
  -- The local family at a punctured point is chart-transverse at every cover point of `U`.
  have hlocal : ∀ a ∈ U, a ∈ boundary_punctured n → ∀ z,
      (boundary_cover n z).val ∈ Uloc a → (boundary_cover n z).val ∈ U →
      LinearIndependent ℂ (fun k ↦ π (τloc a k (boundary_cover n z).val)) ∧
        ∀ i, normalized π (τloc a) i (boundary_cover n z).val ∈ P z := by
    intro a ha hp z hz hzU
    have hspan := hspanloc a ha hp z hz
    refine ⟨(hindloc a ha hp _ hz).map (f := π) ?_, fun i ↦ ?_⟩
    · rw [hspan]
      exact htrans z hzU
    · rw [← hspan]
      exact normalized_mem_span π (τloc a) i _
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin r → (Fin n → ℂ) → E, ∀ i u, σ i u =
      if u ∈ U₀ then normalized π τ₀ i u else normalized π (τloc u) i u :=
    ⟨_, fun _ _ ↦ rfl⟩
  -- Every value of `σ` on `U` is normalized and lies in the plane at every lift.
  have hgood : ∀ u ∈ U, (∀ i, π (σ i u) = Pi.single i 1) ∧
      ∀ z, (boundary_cover n z).val = u → ∀ i, σ i u ∈ P z := by
    intro u hu
    by_cases h0 : u ∈ U₀
    · refine ⟨fun i ↦ ?_, fun z hz i ↦ ?_⟩
      · rw [hσ, if_pos h0]
        exact map_normalized (hτ₀π u h0) i
      · subst hz
        rw [hσ, if_pos h0, ← hτ₀span z h0]
        exact normalized_mem_span π τ₀ i _
    · have hp : u ∈ boundary_punctured n := by
        by_contra hp
        exact h0 (hboundary u hu hp)
      have huU := hUloc u hu hp
      refine ⟨fun i ↦ ?_, fun z hz i ↦ ?_⟩
      · obtain ⟨z, hz⟩ := hlift u hp
        rw [hσ, if_neg h0]
        subst hz
        exact map_normalized (hlocal _ hu hp z huU hu).1 i
      · subst hz
        rw [hσ, if_neg h0]
        exact (hlocal _ hu hp z huU hu).2 i
  have hnorm : ∀ u ∈ U, ∀ i, π (σ i u) = Pi.single i 1 := fun u hu ↦ (hgood u hu).1
  refine ⟨σ, fun i u hu ↦ ?_, fun u hu ↦ linearIndependent_of_map_single (hnorm u hu),
    fun z hz ↦ span_eq_of_map_single (htrans z hz) ((hgood _ hz).2 z rfl) (hnorm _ hz), hnorm⟩
  by_cases h0 : u ∈ U₀
  · refine (normalized_analyticAt (fun k ↦ hτ₀ k u h0) (hτ₀π u h0) i).congr ?_
    refine Filter.eventuallyEq_of_mem (U₀.isOpen.mem_nhds h0) fun v hv ↦ ?_
    change d1_coord E (normalized π τ₀ i v) = d1_coord E (σ i v)
    rw [hσ, if_pos (show v ∈ U₀ from hv)]
  · have hp : u ∈ boundary_punctured n := by
      by_contra hp
      exact h0 (hboundary u hu hp)
    have huU := hUloc u hu hp
    have hind : LinearIndependent ℂ (fun k ↦ π (τloc u k u)) := by
      obtain ⟨z, hz⟩ := hlift u hp
      have h := (hlocal u hu hp z (hz ▸ huU) (hz ▸ hu)).1
      rw [hz] at h
      exact h
    refine (normalized_analyticAt (fun k ↦ hτloc u hu hp k u huU) hind i).congr ?_
    have hN : ((Uloc u : Set (Fin n → ℂ)) ∩ U) ∩ boundary_punctured n ∈ nhds u :=
      (((Uloc u).isOpen.inter U.isOpen).inter (boundary_punctured n).isOpen).mem_nhds
        ⟨⟨huU, hu⟩, hp⟩
    refine Filter.eventuallyEq_of_mem hN fun v hv ↦ ?_
    change d1_coord E (normalized π (τloc u) i v) = d1_coord E (σ i v)
    obtain ⟨⟨hvU', hvU⟩, hvp⟩ := hv
    obtain ⟨z, hz⟩ := hlift v hvp
    subst hz
    have hl := hlocal u hu hp z hvU' hvU
    congr 1
    exact eq_of_map_eq (htrans z hvU) (hl.2 i) ((hgood _ hvU).2 z rfl i)
      ((map_normalized hl.1 i).trans (hnorm _ hvU i).symm)

#print axioms boundary_graph_columns_aux

end HodgeLean.Foundations.Program
