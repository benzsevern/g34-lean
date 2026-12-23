module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepQuot
import all Mathlib.RingTheory.Grassmannian

@[expose] public section

/-! # Grassmannian representability: base change and localization of quotients

The base change `Module.Grassmannian.map f N` of a point `N` over `A` along `f : A → B` is the
`B`-span of the image of `N` in `B ⊗ ℤⁿ`, by right exactness of the tensor product. From this:
two points that agree on a Zariski cover agree; points given on a finite Zariski cover by
normalized matrices with compatible kernels glue; every point lies, near each prime, in the chart
of some index `I`.
-/

noncomputable section

open CategoryTheory TensorProduct Module

namespace HodgeLean.Foundations.Algebraic

variable {k n : ℕ} {A B : Type} [CommRing A] [CommRing B]

/-- The map `A ⊗ ℤⁿ → B ⊗ ℤⁿ` induced by a ring map `f : A → B`.
Source: Bourbaki, Algèbre, Ch. II, §5, no. 1 (extension of scalars). -/
def f5rep_bcVec (f : A →+* B) : A ⊗[ℤ] (Fin n → ℤ) →ₗ[ℤ] B ⊗[ℤ] (Fin n → ℤ) :=
  LinearMap.rTensor (Fin n → ℤ) f.toIntAlgHom.toLinearMap

example (f : A →+* B) (a : A) (m : Fin n → ℤ) : f5rep_bcVec f (a ⊗ₜ[ℤ] m) = f a ⊗ₜ[ℤ] m := rfl

theorem f5rep_bcVec_tmul (f : A →+* B) (a : A) (m : Fin n → ℤ) :
    f5rep_bcVec f (a ⊗ₜ[ℤ] m) = f a ⊗ₜ[ℤ] m := rfl

theorem f5rep_bcVec_smul (f : A →+* B) (a : A) (u : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_bcVec f (a • u) = f a • f5rep_bcVec f u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => rw [smul_tmul', f5rep_bcVec_tmul, f5rep_bcVec_tmul, smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]
  | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv, smul_add]

theorem f5rep_bcVec_basis (f : A →+* B) (j : Fin n) :
    f5rep_bcVec f (f5rep_basis A n j) = f5rep_basis B n j := by
  rw [f5rep_basis_apply, f5rep_basis_apply, f5rep_bcVec_tmul, map_one]

theorem f5rep_map_toSubmodule_eq_span (f : A →ₐ[ℤ] B) (N : f5rep_Gr k n A) :
    (Module.Grassmannian.map f N).toSubmodule =
      Submodule.span B (f5rep_bcVec f.toRingHom '' N.toSubmodule) := by
  rw [Module.Grassmannian.map_toSubmodule]
  letI : Algebra A B := f.toAlgebra
  haveI : IsScalarTower ℤ A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq ℤ A B)
  have hc : ∀ (b : B) (u : A ⊗[ℤ] (Fin n → ℤ)),
      AlgebraTensorModule.cancelBaseChange ℤ A B B (Fin n → ℤ) (b ⊗ₜ[A] u) =
        b • f5rep_bcVec f.toRingHom u := by
    intro b u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      rw [AlgebraTensorModule.cancelBaseChange_tmul, f5rep_bcVec_tmul, smul_tmul', smul_eq_mul,
        Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    | add u v hu hv => rw [tmul_add, map_add, hu, hv, map_add, smul_add]
  apply le_antisymm
  · intro w hw
    have hex : Function.Exact (N.toSubmodule.subtype.baseChange B)
        (N.toSubmodule.mkQ.baseChange B) := by
      rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
      exact lTensor_exact B (LinearMap.exact_subtype_mkQ N.toSubmodule)
        (Submodule.mkQ_surjective _)
    obtain ⟨z, hz⟩ := (hex _).mp hw
    have hw' : w = AlgebraTensorModule.cancelBaseChange ℤ A B B (Fin n → ℤ)
        (N.toSubmodule.subtype.baseChange B z) := by
      rw [hz]; exact (LinearEquiv.apply_symm_apply _ _).symm
    rw [hw']
    clear hz hw'
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v.1, v.2, rfl⟩)
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change Module.Grassmannian.baseChangeMkQ B N.toSubmodule _ = 0
    rw [Module.Grassmannian.baseChangeMkQ, LinearMap.comp_apply]
    have : (AlgebraTensorModule.cancelBaseChange ℤ A B B (Fin n → ℤ)).symm
        (f5rep_bcVec f.toRingHom v) = 1 ⊗ₜ[A] v := by
      rw [LinearEquiv.symm_apply_eq, hc, one_smul]
    rw [LinearEquiv.coe_coe, this, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hv, tmul_zero]


theorem f5rep_repr_bcVec (f : A →+* B) (u : A ⊗[ℤ] (Fin n → ℤ)) (j : Fin n) :
    (f5rep_basis B n).repr (f5rep_bcVec f u) j = f ((f5rep_basis A n).repr u j) := by
  conv_lhs => rw [← (f5rep_basis A n).sum_repr u]
  simp only [map_sum, f5rep_bcVec_smul, f5rep_bcVec_basis, map_smul, Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The localization of `A` away from `s`. It is `Localization.Away s`, as a type whose only
`ℤ`-algebra structure is the canonical one.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Ch. 3. -/
def f5rep_Loc (s : A) : Type := Localization.Away s

example (s : A) : f5rep_Loc s = Localization.Away s := rfl

instance (s : A) : CommRing (f5rep_Loc s) := inferInstanceAs (CommRing (Localization.Away s))

instance (s : A) : Algebra A (f5rep_Loc s) := inferInstanceAs (Algebra A (Localization.Away s))

instance (s : A) : IsLocalization.Away s (f5rep_Loc s) :=
  inferInstanceAs (IsLocalization.Away s (Localization.Away s))

example (s : A) : IsUnit (algebraMap A (f5rep_Loc s) s) := IsLocalization.Away.algebraMap_isUnit s

/-- The localization map, as a map of `ℤ`-algebras.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Ch. 3. -/
abbrev f5rep_loc (s : A) : A →ₐ[ℤ] f5rep_Loc s := (algebraMap A (f5rep_Loc s)).toIntAlgHom

example (s : A) (a : A) : f5rep_loc s a = algebraMap A (f5rep_Loc s) a := rfl

theorem f5rep_loc_toRingHom (s : A) : (f5rep_loc s).toRingHom = algebraMap A (f5rep_Loc s) := rfl

theorem f5rep_bcVec_loc_eq_zero {s : A} {u : A ⊗[ℤ] (Fin n → ℤ)}
    (hu : f5rep_bcVec (algebraMap A (f5rep_Loc s)) u = 0) : ∃ m : ℕ, s ^ m • u = 0 := by
  have hj : ∀ j, ∃ m : ℕ, s ^ m * (f5rep_basis A n).repr u j = 0 := by
    intro j
    have := f5rep_repr_bcVec (algebraMap A (f5rep_Loc s)) u j
    rw [hu, map_zero, Finsupp.zero_apply, eq_comm,
      IsLocalization.map_eq_zero_iff (Submonoid.powers s)] at this
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := this
    exact ⟨m, hm⟩
  choose m hm using hj
  refine ⟨∑ j, m j, (f5rep_basis A n).repr.injective ?_⟩
  ext j
  rw [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), pow_add, mul_assoc, hm j, mul_zero]

theorem f5rep_mem_of_bcVec_mem_map {s : A} (N : f5rep_Gr k n A) (v : A ⊗[ℤ] (Fin n → ℤ))
    (hv : f5rep_bcVec (algebraMap A (f5rep_Loc s)) v ∈
      (Module.Grassmannian.map (f5rep_loc s) N).toSubmodule) : ∃ m : ℕ, s ^ m • v ∈ N.toSubmodule := by
  rw [f5rep_map_toSubmodule_eq_span, f5rep_loc_toRingHom] at hv
  have key : ∀ w ∈ Submodule.span (f5rep_Loc s)
      (f5rep_bcVec (algebraMap A (f5rep_Loc s)) '' N.toSubmodule),
      ∃ (m : ℕ) (u : A ⊗[ℤ] (Fin n → ℤ)), u ∈ N.toSubmodule ∧
        algebraMap A (f5rep_Loc s) s ^ m • w =
          f5rep_bcVec (algebraMap A (f5rep_Loc s)) u := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨0, u, hu, by simp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨m₁, u₁, hu₁, e₁⟩ := h₁
      obtain ⟨m₂, u₂, hu₂, e₂⟩ := h₂
      refine ⟨m₁ + m₂, s ^ m₂ • u₁ + s ^ m₁ • u₂,
        add_mem (Submodule.smul_mem _ _ hu₁) (Submodule.smul_mem _ _ hu₂), ?_⟩
      rw [map_add, f5rep_bcVec_smul, f5rep_bcVec_smul, ← e₁, ← e₂]
      simp only [smul_add, smul_smul, pow_add, map_pow]
      rw [mul_comm (algebraMap A (f5rep_Loc s) s ^ m₂)]
    | smul b w _ h =>
      obtain ⟨m, u, hu, e⟩ := h
      obtain ⟨j, a, hb⟩ := IsLocalization.Away.surj s b
      refine ⟨m + j, a • u, Submodule.smul_mem _ _ hu, ?_⟩
      rw [f5rep_bcVec_smul, ← e, smul_smul, smul_smul, ← hb, pow_add]
      congr 1
      ring
  obtain ⟨m, u, hu, e⟩ := key _ hv
  have h0 : f5rep_bcVec (algebraMap A (f5rep_Loc s)) (s ^ m • v - u) = 0 := by
    rw [map_sub, f5rep_bcVec_smul, ← e, map_pow, sub_self]
  obtain ⟨m', hm'⟩ := f5rep_bcVec_loc_eq_zero h0
  refine ⟨m' + m, ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm'
  rw [hm']
  exact Submodule.smul_mem _ _ hu

theorem f5rep_bcVec_mem_map (f : A →ₐ[ℤ] B) (N : f5rep_Gr k n A) {v : A ⊗[ℤ] (Fin n → ℤ)}
    (hv : v ∈ N.toSubmodule) :
    f5rep_bcVec f.toRingHom v ∈ (Module.Grassmannian.map f N).toSubmodule := by
  rw [f5rep_map_toSubmodule_eq_span]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- Two points of the Grassmannian that agree on a Zariski cover agree. -/
theorem f5rep_Gr_ext_local {N N' : f5rep_Gr k n A}
    (h : ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal,
      Module.Grassmannian.map (f5rep_loc s) N = Module.Grassmannian.map (f5rep_loc s) N') :
    N = N' := by
  have hle : ∀ {N N' : f5rep_Gr k n A}, (∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal,
      Module.Grassmannian.map (f5rep_loc s) N = Module.Grassmannian.map (f5rep_loc s) N') →
      N.toSubmodule ≤ N'.toSubmodule := by
    intro N N' h v hv
    let J : Ideal A := N'.toSubmodule.comap (LinearMap.toSpanSingleton A _ v)
    suffices hJ : J = ⊤ by
      have : (1 : A) ∈ J := hJ ▸ Submodule.mem_top
      simpa [J] using this
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨s, hs, hsN⟩ := h ⟨m, hm.isPrime⟩
    have h1 := f5rep_bcVec_mem_map (f5rep_loc s) N hv
    rw [hsN, f5rep_loc_toRingHom] at h1
    obtain ⟨j, hj⟩ := f5rep_mem_of_bcVec_mem_map N' v h1
    exact hs (hm.isPrime.mem_of_pow_mem j (hJm (by simpa [J] using hj)))
  exact Module.Grassmannian.ext (le_antisymm (hle h) (hle fun p => by
    obtain ⟨s, hs, e⟩ := h p; exact ⟨s, hs, e.symm⟩))

end HodgeLean.Foundations.Algebraic
