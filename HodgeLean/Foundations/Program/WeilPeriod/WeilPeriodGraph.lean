module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodEigen

@[expose] public section

/-! Balanced graph filtrations with arbitrary rank and diagonal normalization. -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {n : ℕ}

/-- The two graph blocks in the two quadratic eigenspaces; the second uses transpose.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
def weil_period_frame (r : Fin n ⊕ Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Fin n ⊕ Fin n → ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n) :=
  Sum.elim
    (fun i => weil_period_eigen r (-1) (Sum.inl i) +
      ∑ j, Z j i • weil_period_eigen r (-1) (Sum.inr j))
    (fun i => weil_period_eigen r 1 (Sum.inr i) +
      ∑ j, Z i j • weil_period_eigen r 1 (Sum.inl j))

example (r : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    weil_period_frame r 0 (Sum.inl i) = weil_period_eigen r (-1) (Sum.inl i) := by
  simp [weil_period_frame]

/-- The Hodge plane spanned by the balanced graph frame.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
def weil_period_F (r : Fin n ⊕ Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) :=
  Submodule.span ℂ (Set.range (weil_period_frame r Z))

example (r : Fin n ⊕ Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n ⊕ Fin n) : weil_period_frame r Z i ∈ weil_period_F r Z :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Each graph block lies in its specified quadratic eigenspace.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_omegaC_frame (r : Fin n ⊕ Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (i : Fin n ⊕ Fin n) :
    weil_period_omegaC (weil_period_frame r Z i) =
      (Sum.elim (fun _ => -Complex.I * (Real.sqrt 3 : ℂ))
        (fun _ => Complex.I * (Real.sqrt 3 : ℂ)) i) • weil_period_frame r Z i := by
  cases i <;> simp [weil_period_frame, weil_period_omegaC_eigen,
    Finset.smul_sum, smul_smul, mul_comm]

/-- The graph filtration is preserved by the integral quadratic action.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_omega_preserves (r : Fin n ⊕ Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    Submodule.map weil_period_omegaC (weil_period_F r Z) ≤ weil_period_F r Z := by
  rw [weil_period_F, Submodule.map_span]
  apply Submodule.span_le.2
  rintro y ⟨x, ⟨i, rfl⟩, rfl⟩
  rw [weil_period_omegaC_frame]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

#print axioms weil_period_omegaC_frame
#print axioms weil_period_omega_preserves
/-- Spectral coordinate functional, before division by the real normalization.
Source: the two eigenvalues ±i√3 of multiplication by √−3. -/
def weil_period_spectral {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℂ) (i : ι) :
    (ℂ ⊗[ℤ] weil_period_Lattice ι) →ₗ[ℂ] ℂ :=
  (weil_period_basis.coord (i, 0)) +
    (s * Complex.I * (Real.sqrt 3 : ℂ)) • (weil_period_basis.coord (i, 1))

example {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℂ) (i : ι) :
    weil_period_spectral s i 0 = 0 := map_zero _

/-- The spectral functional separates the two eigenvectors in each coordinate.
Source: the integral basis (1, √−3) and its quadratic eigenbasis. -/
theorem weil_period_spectral_eigen {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (s t : ℂ) (i j : ι) :
    weil_period_spectral s i (weil_period_eigen r t j) =
      if j = i then (r j : ℂ) * (1 + s * t) else 0 := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
  simp only [weil_period_spectral, LinearMap.add_apply, LinearMap.smul_apply,
    weil_period_eigen, map_smul, map_add, smul_eq_mul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : j = i
  · subst j
    simp only [Prod.mk.injEq, true_and, and_self, ite_true]
    norm_num
    field_simp [hs, Complex.I_ne_zero]
    ring
    simp
  · simp [h]

/-- A negative spectral coordinate sees just the leading negative-eigenvalue graph term.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_spectral_frame_left (r : Fin n ⊕ Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (j : Fin n ⊕ Fin n) :
    weil_period_spectral (-1) (Sum.inl i) (weil_period_frame r Z j) =
      if j = Sum.inl i then 2 * (r (Sum.inl i) : ℂ) else 0 := by
  cases j <;> simp [weil_period_frame, map_sum, weil_period_spectral_eigen]
  split_ifs <;> simp_all <;> ring

/-- A positive spectral coordinate sees just the leading positive-eigenvalue graph term.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_spectral_frame_right (r : Fin n ⊕ Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (j : Fin n ⊕ Fin n) :
    weil_period_spectral 1 (Sum.inr i) (weil_period_frame r Z j) =
      if j = Sum.inr i then 2 * (r (Sum.inr i) : ℂ) else 0 := by
  cases j <;> simp [weil_period_frame, map_sum, weil_period_spectral_eigen]
  split_ifs <;> simp_all <;> ring

/-- Every balanced graph frame is independent, with no restriction on its matrix.
Source: van Geemen, LNM 1594, §§5.7–5.10 (graph coordinates). -/
theorem weil_period_frame_independent (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ) :
    LinearIndependent ℂ (weil_period_frame r Z) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  cases p with
  | inl i =>
    have h := congrArg (weil_period_spectral (-1) (Sum.inl i)) hg
    simp only [map_sum, map_smul, weil_period_spectral_frame_left, map_zero] at h
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by norm_num) (by exact_mod_cast hr _))
  | inr i =>
    have h := congrArg (weil_period_spectral 1 (Sum.inr i)) hg
    simp only [map_sum, map_smul, weil_period_spectral_frame_right, map_zero] at h
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by norm_num) (by exact_mod_cast hr _))

/-- The balanced graph has complex dimension twice the block size.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_F_rank (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (weil_period_F r Z) = 2 * n := by
  rw [weil_period_F, finrank_span_eq_card (weil_period_frame_independent r hr Z)]
  simp [two_mul]

/-- The two quadratic eigenspaces each contribute exactly one graph block.
Source: van Geemen, LNM 1594, §5.1 and §§5.7–5.10. -/
theorem weil_period_weil_dimensions (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ ↥(weil_period_F r Z ⊓ Module.End.eigenspace weil_period_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))) = n ∧
    Module.finrank ℂ ↥(weil_period_F r Z ⊓ Module.End.eigenspace weil_period_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))) = n := by
  let P := weil_period_F r Z ⊓ Module.End.eigenspace weil_period_omegaC
    (Complex.I * (Real.sqrt 3 : ℂ))
  let N := weil_period_F r Z ⊓ Module.End.eigenspace weil_period_omegaC
    (-Complex.I * (Real.sqrt 3 : ℂ))
  let fp := fun i : Fin n => weil_period_frame r Z (Sum.inr i)
  let fn := fun i : Fin n => weil_period_frame r Z (Sum.inl i)
  have hpLI : LinearIndependent ℂ fp :=
    (weil_period_frame_independent r hr Z).comp Sum.inr Sum.inr_injective
  have hnLI : LinearIndependent ℂ fn :=
    (weil_period_frame_independent r hr Z).comp Sum.inl Sum.inl_injective
  have hp : Submodule.span ℂ (Set.range fp) ≤ P := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    refine ⟨Submodule.subset_span ⟨Sum.inr i, rfl⟩, ?_⟩
    apply Module.End.mem_eigenspace_iff.mpr
    exact weil_period_omegaC_frame r Z (Sum.inr i)
  have hn : Submodule.span ℂ (Set.range fn) ≤ N := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    refine ⟨Submodule.subset_span ⟨Sum.inl i, rfl⟩, ?_⟩
    apply Module.End.mem_eigenspace_iff.mpr
    exact weil_period_omegaC_frame r Z (Sum.inl i)
  have hsup : P ⊔ N = weil_period_F r Z := by
    apply le_antisymm
    · exact sup_le inf_le_left inf_le_left
    · rw [weil_period_F, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      cases p with
      | inl i => exact Submodule.mem_sup_right (hn (Submodule.subset_span ⟨i, rfl⟩))
      | inr i => exact Submodule.mem_sup_left (hp (Submodule.subset_span ⟨i, rfl⟩))
  have hinf : P ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hpos := Module.End.mem_eigenspace_iff.mp hx.1.2
    have hneg := Module.End.mem_eigenspace_iff.mp hx.2.2
    have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
    have hcoef : (Complex.I * (Real.sqrt 3 : ℂ) * 2) • x = 0 := by
      have h := sub_eq_zero.mpr (hpos.symm.trans hneg)
      rw [← sub_smul] at h
      convert h using 1 <;> ring
    exact (smul_eq_zero.mp hcoef).resolve_left
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hs) (by norm_num))
  have hsum : Module.finrank ℂ P + Module.finrank ℂ N = 2 * n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P N
    rw [hsup, hinf, weil_period_F_rank r hr Z] at h
    simpa using h.symm
  have hpN : n ≤ Module.finrank ℂ P := by
    calc
      n = Module.finrank ℂ (Submodule.span ℂ (Set.range fp)) := by
        rw [finrank_span_eq_card hpLI]; simp
      _ ≤ _ := Submodule.finrank_mono hp
  have hnN : n ≤ Module.finrank ℂ N := by
    calc
      n = Module.finrank ℂ (Submodule.span ℂ (Set.range fn)) := by
        rw [finrank_span_eq_card hnLI]; simp
      _ ≤ _ := Submodule.finrank_mono hn
  change Module.finrank ℂ P = n ∧ Module.finrank ℂ N = n
  omega

#print axioms weil_period_F_rank
#print axioms weil_period_weil_dimensions
#print axioms weil_period_spectral_eigen
#print axioms weil_period_spectral_frame_left
#print axioms weil_period_spectral_frame_right
#print axioms weil_period_frame_independent

end HodgeLean.Foundations.Program
