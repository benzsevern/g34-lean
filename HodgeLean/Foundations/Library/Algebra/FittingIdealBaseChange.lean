module

public import HodgeLean.Foundations.Library.Algebra.FittingIdeal
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

/-! # Base change of Fitting ideals

For an `R`-algebra `S` and a finite `R`-module `M`, `Fit_k (S ⊗[R] M)` is the extension of
`Fit_k M` to `S` (`fittingIdeal_baseChange`).

Source: The Stacks Project, Tag 07ZA (Lemma 15.8.6, Fitting ideals commute with base change),
version of 2026; citation not checked against the text.

The proof base-changes a presentation `R^n → M` to `S^n → S ⊗[R] M`, identifies the kernel with
the `S`-span of the image of the old kernel (right exactness of `S ⊗[R] -`), and compares the ideals
of minors through two multilinearity steps (`det_mem_of_mem_span`, `det_mul_mem`).
-/

noncomputable section

open Matrix TensorProduct

namespace HodgeLean.Foundations.Library.Fitting

section Span

variable {S : Type*} [CommRing S] {F : Type*} [AddCommGroup F] [Module S F]

/-- Multilinearity in the rows: if the determinants `det (φ_b (v_a))` lie in `J` whenever every
row lies in `T`, they lie in `J` whenever every row lies in the span of `T`. -/
theorem det_mem_of_mem_span (T : Set F) (J : Ideal S) {j : ℕ} (φ : Fin j → Module.Dual S F)
    (hT : ∀ v : Fin j → F, (∀ a, v a ∈ T) → (Matrix.of fun a b => φ b (v a)).det ∈ J)
    (v : Fin j → F) (hv : ∀ a, v a ∈ Submodule.span S T) :
    (Matrix.of fun a b => φ b (v a)).det ∈ J := by
  classical
  have key : ∀ s : Finset (Fin j), ∀ v : Fin j → F, (∀ a, a ∉ s → v a ∈ T) →
      (∀ a, v a ∈ Submodule.span S T) → (Matrix.of fun a b => φ b (v a)).det ∈ J := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun v hv _ => hT v fun a => hv a (Finset.notMem_empty a)
    | insert a s ha ih =>
      intro v hv hspan
      have hmat : ∀ y : F, (Matrix.of fun c b => φ b (Function.update v a y c)) =
          (Matrix.of fun c b => φ b (v c)).updateRow a (fun b => φ b y) := by
        intro y
        ext c b
        by_cases hc : c = a
        · subst hc
          simp only [of_apply, Function.update_self, updateRow_self]
        · simp only [of_apply, Function.update_of_ne hc, updateRow_ne hc]
      have hp : ∀ y (hy : y ∈ Submodule.span S T),
          ((Matrix.of fun c b => φ b (v c)).updateRow a (fun b => φ b y)).det ∈ J := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hyT =>
          rw [← hmat]
          refine ih _ (fun c hc => ?_) (fun c => ?_)
          · by_cases hca : c = a
            · rw [hca, Function.update_self]
              exact hyT
            · rw [Function.update_of_ne hca]
              exact hv c (by simp [hca, hc])
          · by_cases hca : c = a
            · rw [hca, Function.update_self]
              exact Submodule.subset_span hyT
            · rw [Function.update_of_ne hca]
              exact hspan c
        | zero =>
          rw [det_eq_zero_of_row_eq_zero a fun b => by simp]
          exact J.zero_mem
        | add y z _ _ hy hz =>
          have hyz : (fun b => φ b (y + z)) = (fun b => φ b y) + fun b => φ b z := by
            funext b
            simp
          rw [hyz, det_updateRow_add]
          exact J.add_mem hy hz
        | smul r y _ hy =>
          have hry : (fun b => φ b (r • y)) = r • fun b => φ b y := by
            funext b
            simp
          rw [hry, det_updateRow_smul]
          exact J.mul_mem_left r hy
      have h := hp (v a) (hspan a)
      have hva : (fun b => φ b (v a)) = (Matrix.of fun c b => φ b (v c)) a := by
        funext b
        simp
      rwa [hva, updateRow_eq_self] at h
  exact key Finset.univ v (fun a ha => absurd (Finset.mem_univ a) ha) hv

/-- Cauchy–Binet, inclusion form: `det (A * C)` lies in any ideal containing the maximal minors
`det (A_{a, σ b})` of `A`. -/
theorem det_mul_mem (J : Ideal S) {j n : ℕ} (A : Matrix (Fin j) (Fin n) S)
    (C : Matrix (Fin n) (Fin j) S)
    (hA : ∀ σ : Fin j → Fin n, (Matrix.of fun a b => A a (σ b)).det ∈ J) :
    (A * C).det ∈ J := by
  classical
  let col : Fin n → Fin j → S := fun i a => A a i
  let u : Fin j → Fin j → S := fun b a => ∑ i, A a i * C i b
  have hT : (A * C)ᵀ = Matrix.of fun b a => (LinearMap.proj a : (Fin j → S) →ₗ[S] S) (u b) := by
    ext b a
    rw [transpose_apply, of_apply, LinearMap.proj_apply, Matrix.mul_apply]
  rw [← det_transpose, hT]
  refine det_mem_of_mem_span (Set.range col) J (fun a => LinearMap.proj a) ?_ u ?_
  · intro v hv
    choose σ hσ using hv
    have hm : (Matrix.of fun b a => (LinearMap.proj a : (Fin j → S) →ₗ[S] S) (v b)) =
        (Matrix.of fun a b => A a (σ b))ᵀ := by
      ext b a
      simp [← hσ b, col]
    rw [hm, det_transpose]
    exact hA σ
  · intro b
    have hu : u b = ∑ i, C i b • col i := by
      funext a
      simp [u, col, Finset.sum_apply, mul_comm]
    rw [hu]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Span

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

/-- The coefficientwise image `R^n → S^n`.

Source: The Stacks Project, Tag 07ZA (Lemma 15.8.6, proof: the base-changed presentation
`S^n → S ⊗[R] M` has the image of the old relations as relations), version of 2026; citation not
checked against the text. -/
def scalarExtend {n : ℕ} (x : Fin n → R) : Fin n → S := fun i => algebraMap R S (x i)

/-- The ideal of minors of the `S`-span of the image of `K ⊆ R^n` is the extension of the ideal of
minors of `K`. -/
theorem minorIdeal_span_scalarExtend {n : ℕ} (K : Submodule R (Fin n → R)) (j : ℕ) :
    minorIdeal (Submodule.span S (scalarExtend S '' (K : Set (Fin n → R)))) j =
      (minorIdeal K j).map (algebraMap R S) := by
  classical
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨w, ψ, rfl⟩
    refine det_mem_of_mem_span _ _ ψ ?_ (fun a => (w a : Fin n → S)) fun a => (w a).2
    intro v hv
    choose k hk hkv using hv
    let Ak : Matrix (Fin j) (Fin n) S := Matrix.of fun a i => algebraMap R S (k a i)
    let Cψ : Matrix (Fin n) (Fin j) S :=
      Matrix.of fun i b => ψ b (fun l => if i = l then 1 else 0)
    have hmat : (Matrix.of fun a b => ψ b (v a)) = Ak * Cψ := by
      ext a b
      rw [of_apply, LinearMap.pi_apply_eq_sum_univ (ψ b), Matrix.mul_apply, ← hkv a]
      simp only [Ak, Cψ, of_apply, scalarExtend, smul_eq_mul]
    rw [hmat]
    refine det_mul_mem _ _ _ fun σ => ?_
    have hσ : (Matrix.of fun a b => Ak a (σ b)) =
        (algebraMap R S).mapMatrix (Matrix.of fun a b => k a (σ b)) := by
      ext a b
      simp [Ak]
    rw [hσ, ← RingHom.map_det]
    have h := det_mem_minorIdeal K (fun a => (⟨k a, hk a⟩ : K)) fun b => LinearMap.proj (σ b)
    simp only [LinearMap.proj_apply] at h
    exact Ideal.mem_map_of_mem _ h
  · rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, φ, rfl⟩
    let φS : Fin j → Module.Dual S (Fin n → S) := fun b =>
      ∑ i, algebraMap R S (φ b (fun l => if i = l then 1 else 0)) • LinearMap.proj i
    have hrow : ∀ a, scalarExtend S (v a : Fin n → R) ∈
        Submodule.span S (scalarExtend S '' (K : Set (Fin n → R))) :=
      fun a => Submodule.subset_span ⟨v a, (v a).2, rfl⟩
    have h := det_mem_minorIdeal (Submodule.span S (scalarExtend S '' (K : Set (Fin n → R))))
      (fun a => ⟨_, hrow a⟩) φS
    have hmat : (Matrix.of fun a b => φS b (scalarExtend S (v a : Fin n → R))) =
        (algebraMap R S).mapMatrix (Matrix.of fun a b => φ b (v a : Fin n → R)) := by
      ext a b
      rw [RingHom.mapMatrix_apply, map_apply, of_apply, of_apply,
        LinearMap.pi_apply_eq_sum_univ (φ b), map_sum]
      simp only [φS]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, smul_eq_mul, map_mul]
      exact mul_comm _ _
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.map_det, ← hmat]
    exact h

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The base change `S^n → S ⊗[R] M` of a presentation `R^n → M`.

Source: The Stacks Project, Tag 07ZA (Lemma 15.8.6, proof: a presentation of `M` base changes to
a presentation of `S ⊗[R] M`), version of 2026; citation not checked against the text. -/
def baseChangePresentation {n : ℕ} (f : (Fin n → R) →ₗ[R] M) :
    (Fin n → S) →ₗ[S] S ⊗[R] M :=
  f.baseChange S ∘ₗ (TensorProduct.piScalarRight R S S (Fin n)).symm.toLinearMap

theorem baseChangePresentation_surjective {n : ℕ} (f : (Fin n → R) →ₗ[R] M)
    (hf : Function.Surjective f) : Function.Surjective (baseChangePresentation S f) :=
  (LinearMap.baseChange_surjective S hf).comp (LinearEquiv.surjective _)

theorem piScalarRight_tmul_eq {n : ℕ} (s : S) (x : Fin n → R) :
    TensorProduct.piScalarRight R S S (Fin n) (s ⊗ₜ x) = s • scalarExtend S x := by
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext i
  simp [scalarExtend, Algebra.smul_def, mul_comm]

/-- Right exactness: the kernel of the base-changed presentation is the `S`-span of the image of
the old kernel. -/
theorem ker_baseChangePresentation {n : ℕ} (f : (Fin n → R) →ₗ[R] M)
    (hf : Function.Surjective f) :
    LinearMap.ker (baseChangePresentation S f) =
      Submodule.span S (scalarExtend S '' (LinearMap.ker f : Set (Fin n → R))) := by
  let e := TensorProduct.piScalarRight R S S (Fin n)
  apply le_antisymm
  · intro y hy
    rw [LinearMap.mem_ker, baseChangePresentation, LinearMap.comp_apply] at hy
    have hex : e.symm y ∈ LinearMap.range ((LinearMap.ker f).subtype.lTensor S) := by
      rw [← LinearMap.exact_iff.1 (lTensor_exact S (LinearMap.exact_subtype_ker_map f) hf),
        LinearMap.mem_ker]
      exact hy
    obtain ⟨t, ht⟩ := hex
    have claim : ∀ t : S ⊗[R] LinearMap.ker f,
        e ((LinearMap.ker f).subtype.lTensor S t) ∈
          Submodule.span S (scalarExtend S '' (LinearMap.ker f : Set (Fin n → R))) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul s x =>
        rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, piScalarRight_tmul_eq]
        exact Submodule.smul_mem _ s (Submodule.subset_span ⟨x, x.2, rfl⟩)
      | add a b ha hb =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ha hb
    have hy' : y = e ((LinearMap.ker f).subtype.lTensor S t) := by
      rw [ht, LinearEquiv.apply_symm_apply]
    rw [hy']
    exact claim t
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hsymm : e.symm (scalarExtend S x) = (1 : S) ⊗ₜ x := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, piScalarRight_tmul_eq, one_smul]
    rw [SetLike.mem_coe, LinearMap.mem_ker, baseChangePresentation, LinearMap.comp_apply,
      LinearEquiv.coe_coe, hsymm, LinearMap.baseChange_tmul, LinearMap.mem_ker.1 hx,
      TensorProduct.tmul_zero]

/-- Fitting ideals commute with base change.

Source: The Stacks Project, Tag 07ZA (Lemma 15.8.6), version of 2026; citation not checked against
the text. -/
theorem fittingIdeal_baseChange [Module.Finite R M] (k : ℕ) :
    fittingIdeal S (S ⊗[R] M) k = (fittingIdeal R M k).map (algebraMap R S) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  rw [fittingIdeal_eq_minorIdeal (baseChangePresentation S f)
      (baseChangePresentation_surjective S f hf),
    ker_baseChangePresentation S f hf, minorIdeal_span_scalarExtend,
    fittingIdeal_eq_minorIdeal f hf]

example [Module.Finite R M] : fittingIdeal S (S ⊗[R] M) 0 =
    (fittingIdeal R M 0).map (algebraMap R S) := fittingIdeal_baseChange S 0

end HodgeLean.Foundations.Library.Fitting
