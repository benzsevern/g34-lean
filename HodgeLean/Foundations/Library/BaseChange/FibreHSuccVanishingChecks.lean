module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Module.Projective
public import HodgeLean.Foundations.Library.BaseChange.ChartKernel

/-! # Independent checks for `FibreHSuccVanishing`

This module imports no statement (its only HodgeLean import is the closed
supplier `ChartKernel`, for `TwoChartCech.kerBaseChangeHom`). It builds the two-term complex
`M →f N → 0 → 0 → ⋯` of a linear map and records:

* the bookkeeping hypotheses of the unit-3 statement for it (differentials compose
  to zero, finite projective terms, bounded);
* fibre `H^{q+1} = 0` at every prime and every `q` when `f` is surjective;
* the falsification check over `ℤ`: for `f = 2 : ℤ → ℤ` the fibre `H¹` is zero at
  every prime not containing `2`, nonzero at a prime containing `2` (one exists),
  and the conclusion `H¹ = 0` fails, since `H¹ = ℤ/2`. So the fibre hypothesis
  cannot be weakened to all primes but one;
* the comparison checks: for the two-term complex, the cycle module `ker (twoTermDiff f 1)`
  is finite projective with bijective comparison after every scalar extension (the inputs
  `hZ`, `hZκ` of the step, discharged), while for `f = 2 : ℤ → ℤ` the comparison
  `κ(𝔭) ⊗ ker 2 → ker (2 ⊗ κ(𝔭))` is not bijective at a prime containing `2`;
* the base-change check: for surjective `f`, positive-degree cohomology of the two-term
  complex vanishes after every scalar extension `A`, computed directly.
-/

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange.FibreHSuccVanishingChecks
universe u

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The terms of the two-term complex `M → N → 0 → ⋯`, with `0` modelled by `Fin 0 → R`.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III §12 (bounded
complexes of finite projective modules). -/
def twoTerm (_f : M →ₗ[R] N) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R M
  | 1 => ModuleCat.of R N
  | _ + 2 => ModuleCat.of R (Fin 0 → R)

/-- The differentials of the two-term complex: `f` in degree `0`, zero afterwards.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III §12. -/
def twoTermDiff (f : M →ₗ[R] N) : ∀ i, twoTerm f i →ₗ[R] twoTerm f (i + 1)
  | 0 => f
  | _ + 1 => 0

example (f : M →ₗ[R] N) : twoTermDiff f 0 = f := rfl

/-- Tensoring with a trivial module gives a trivial module. -/
theorem tensor_subsingleton_right {A K : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup K] [Module R K] [Subsingleton K] : Subsingleton (A ⊗[R] K) := by
  have h : ∀ z : A ⊗[R] K, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a k => rw [Subsingleton.elim k 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => by rw [h x, h y]⟩

theorem twoTerm_subsingleton (f : M →ₗ[R] N) (k : ℕ) : Subsingleton (twoTerm f (k + 2)) :=
  inferInstanceAs (Subsingleton (Fin 0 → R))

theorem twoTerm_comp (f : M →ₗ[R] N) :
    ∀ i, (twoTermDiff f (i + 1)).comp (twoTermDiff f i) = 0 :=
  fun _ => LinearMap.zero_comp _

theorem twoTerm_bounded (f : M →ₗ[R] N) :
    ∃ n, ∀ i, n ≤ i → Subsingleton (twoTerm f i) := by
  refine ⟨2, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact twoTerm_subsingleton f k

theorem twoTerm_finite_projective [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) :
    ∀ i, Module.Finite R (twoTerm f i) ∧ Module.Projective R (twoTerm f i)
  | 0 => ⟨inferInstanceAs (Module.Finite R M), inferInstanceAs (Module.Projective R M)⟩
  | 1 => ⟨inferInstanceAs (Module.Finite R N), inferInstanceAs (Module.Projective R N)⟩
  | _ + 2 => ⟨inferInstanceAs (Module.Finite R (Fin 0 → R)),
      inferInstanceAs (Module.Projective R (Fin 0 → R))⟩

/-- Fibre cohomology of the two-term complex in degrees `≥ 2` vanishes at every prime. -/
theorem twoTerm_fibre_high (f : M →ₗ[R] N) (𝔭 : PrimeSpectrum R) (k : ℕ) :
    Subsingleton
      (LinearMap.ker ((twoTermDiff f (k + 2)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff f (k + 1)).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff f (k + 2)).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
  haveI := twoTerm_subsingleton f k
  haveI : Subsingleton (𝔭.asIdeal.ResidueField ⊗[R] twoTerm f (k + 2)) :=
    tensor_subsingleton_right
  apply Submodule.Quotient.subsingleton_iff |>.mpr
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = 0 := Subtype.ext (Subsingleton.elim _ _)
  rw [hx]
  exact Submodule.zero_mem _

/-- Base change of a surjective map is surjective. -/
theorem baseChange_surjective_of_surjective {A : Type*} [CommRing A] [Algebra R A]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (f.baseChange A) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a n =>
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨a ⊗ₜ m, LinearMap.baseChange_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv]⟩

/-- Fibre `H¹` of the two-term complex at a prime vanishes when `f ⊗ κ(𝔭)` is onto. -/
theorem twoTerm_fibre_one_of_surjective (f : M →ₗ[R] N) (𝔭 : PrimeSpectrum R)
    (hf : Function.Surjective (f.baseChange 𝔭.asIdeal.ResidueField)) :
    Subsingleton
      (LinearMap.ker ((twoTermDiff f 1).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff f 0).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff f 1).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
  apply Submodule.Quotient.subsingleton_iff |>.mpr
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, hy⟩ := hf x.val
  exact Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨y, hy⟩)

/-- Positive check: for surjective `f`, every positive-degree fibre cohomology of the
two-term complex vanishes at every prime.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III §12; right
exactness of the tensor product. -/
theorem twoTerm_fibre_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((twoTermDiff f (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff f q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff f (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)
  | 𝔭, 0 => twoTerm_fibre_one_of_surjective f 𝔭 (baseChange_surjective_of_surjective f hf)
  | 𝔭, k + 1 => twoTerm_fibre_high f 𝔭 k

/-- The projection `ℤ² → ℤ` is onto; its two-term complex has nonzero `H⁰`.
Source: direct computation. -/
theorem fst_surjective : Function.Surjective (LinearMap.fst ℤ ℤ ℤ) :=
  fun n => ⟨(n, 0), rfl⟩

/-- `H⁰` of the projection complex `ℤ² → ℤ` is nonzero, so the positive example below is not
the zero complex in cohomology. Source: `(0, 1)` lies in the kernel of the projection. -/
theorem fst_H0_nontrivial : Nontrivial (LinearMap.ker (twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 0)) := by
  refine ⟨⟨⟨((0 : ℤ), (1 : ℤ)), rfl⟩, 0, fun h => ?_⟩⟩
  have h2 := congrArg
    (fun x : LinearMap.ker (twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 0) => (x.val : ℤ × ℤ).2) h
  exact one_ne_zero h2

/-! ## Multiplication by a scalar, and the falsification over `ℤ` -/

/-- Multiplication by `a` on `R`, the differential of the scalar complex `R →a R → 0 → ⋯`.
Source: direct construction (the example `R →t R`). -/
abbrev scal (a : R) : R →ₗ[R] R := a • LinearMap.id

/-- If `H¹` of `R →a R` vanishes, then `a` has a right inverse. -/
theorem scal_inverse_of_H1_subsingleton (a : R)
    (h : Subsingleton (LinearMap.ker (twoTermDiff (scal a) 1) ⧸
      (LinearMap.range (twoTermDiff (scal a) 0)).comap
        (LinearMap.ker (twoTermDiff (scal a) 1)).subtype)) :
    ∃ y : R, a * y = 1 := by
  have htop := Submodule.Quotient.subsingleton_iff.mp h
  have hmem : (⟨(1 : R), rfl⟩ : LinearMap.ker (twoTermDiff (scal a) 1)) ∈
      (LinearMap.range (twoTermDiff (scal a) 0)).comap
        (LinearMap.ker (twoTermDiff (scal a) 1)).subtype := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hmem)
  exact ⟨y, hy⟩

/-- The base change of `R →a R` to a residue field is multiplication by the image of `a`. -/
theorem scal_baseChange_apply (a : R) (𝔭 : PrimeSpectrum R)
    (y : 𝔭.asIdeal.ResidueField ⊗[R] R) :
    (scal a).baseChange 𝔭.asIdeal.ResidueField y =
      algebraMap R 𝔭.asIdeal.ResidueField a • y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul k r =>
    rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.tmul_smul, algebraMap_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- Where `a` is a unit in the residue field, the fibre `H¹` of `R →a R` vanishes. -/
theorem scal_fibre_one_of_isUnit (a : R) (𝔭 : PrimeSpectrum R)
    (ha : IsUnit (algebraMap R 𝔭.asIdeal.ResidueField a)) :
    Subsingleton
      (LinearMap.ker ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff (scal a) 0).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
  apply twoTerm_fibre_one_of_surjective
  intro y
  refine ⟨(algebraMap R 𝔭.asIdeal.ResidueField a)⁻¹ • y, ?_⟩
  rw [scal_baseChange_apply, smul_smul, mul_inv_cancel₀ ha.ne_zero, one_smul]

/-- Where `a` vanishes in the residue field, the fibre `H¹` of `R →a R` is nonzero. -/
theorem scal_fibre_one_nontrivial_of_eq_zero (a : R) (𝔭 : PrimeSpectrum R)
    (ha : algebraMap R 𝔭.asIdeal.ResidueField a = 0) :
    ¬ Subsingleton
      (LinearMap.ker ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff (scal a) 0).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
  intro h
  have htop := Submodule.Quotient.subsingleton_iff.mp h
  have hsub : ∀ x : 𝔭.asIdeal.ResidueField ⊗[R] twoTerm (scal a) 1, x = 0 := by
    intro x
    have hx : x ∈ LinearMap.ker ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField) :=
      LinearMap.mem_ker.mpr (by
        change ((0 : twoTerm (scal a) 1 →ₗ[R] twoTerm (scal a) 2).baseChange _) x = 0
        rw [LinearMap.baseChange_zero]
        rfl)
    have hmem : (⟨x, hx⟩ : LinearMap.ker
        ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField)) ∈
        (LinearMap.range ((twoTermDiff (scal a) 0).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff (scal a) 1).baseChange 𝔭.asIdeal.ResidueField)).subtype := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hmem)
    have hy' : (twoTermDiff (scal a) 0).baseChange 𝔭.asIdeal.ResidueField y = x := hy
    rw [← hy']
    exact (scal_baseChange_apply a 𝔭 y).trans (by rw [ha]; exact zero_smul _ y)
  have hsub' : ∀ x : 𝔭.asIdeal.ResidueField ⊗[R] R, x = 0 := fun x => hsub x
  have h1 := congrArg (TensorProduct.rid R 𝔭.asIdeal.ResidueField)
    (hsub' ((1 : 𝔭.asIdeal.ResidueField) ⊗ₜ[R] (1 : R)))
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h1
  exact one_ne_zero h1

/-- Multiplication by `2` on `ℤ`, the scalar complex of the falsification check.
Source: direct construction (`scal 2` over `ℤ`). -/
abbrev double : ℤ →ₗ[ℤ] ℤ := scal 2

/-- The conclusion of the unit-3 statement fails for `ℤ →2 ℤ`: its `H¹ = ℤ/2` is nonzero.
Source: direct computation (`1` is not even). -/
theorem double_H1_nontrivial :
    ¬ Subsingleton (LinearMap.ker (twoTermDiff double 1) ⧸
      (LinearMap.range (twoTermDiff double 0)).comap
        (LinearMap.ker (twoTermDiff double 1)).subtype) := by
  intro h
  obtain ⟨y, hy⟩ := scal_inverse_of_H1_subsingleton (2 : ℤ) h
  omega

/-- At a prime not containing `2`, the fibre `H¹` of `ℤ →2 ℤ` vanishes.
Source: `2` is a unit in the residue field. -/
theorem double_fibre_one_of_two_notMem (𝔭 : PrimeSpectrum ℤ) (h2 : (2 : ℤ) ∉ 𝔭.asIdeal) :
    Subsingleton
      (LinearMap.ker ((twoTermDiff double 1).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff double 0).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff double 1).baseChange 𝔭.asIdeal.ResidueField)).subtype) :=
  scal_fibre_one_of_isUnit (2 : ℤ) 𝔭
    (isUnit_iff_ne_zero.mpr (Ideal.algebraMap_residueField_eq_zero.not.mpr h2))

/-- At a prime containing `2`, the fibre `H¹` of `ℤ →2 ℤ` is nonzero.
Source: `2 = 0` in the residue field, so the fibre complex is `κ →0 κ`. -/
theorem double_fibre_one_nontrivial_of_two_mem (𝔭 : PrimeSpectrum ℤ)
    (h2 : (2 : ℤ) ∈ 𝔭.asIdeal) :
    ¬ Subsingleton
      (LinearMap.ker ((twoTermDiff double 1).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((twoTermDiff double 0).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((twoTermDiff double 1).baseChange 𝔭.asIdeal.ResidueField)).subtype) :=
  scal_fibre_one_nontrivial_of_eq_zero (2 : ℤ) 𝔭 (Ideal.algebraMap_residueField_eq_zero.mpr h2)

/-- A prime of `ℤ` containing `2` exists, so the previous check is not vacuous.
Source: `2` is not a unit of `ℤ`. -/
theorem exists_prime_two_mem : ∃ 𝔭 : PrimeSpectrum ℤ, (2 : ℤ) ∈ 𝔭.asIdeal := by
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨⟨m, hm.isPrime⟩, hle (Ideal.subset_span rfl)⟩

example : double 3 = 6 := by
  simp only [scal, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-! ## Comparison checks: the step's inputs, discharged, and a failing comparison -/

/-- The kernel of the degree-one differential of the two-term complex is all of `N`.
Source: the kernel of the zero map is the whole module (`LinearMap.ker_zero`). -/
def twoTermKerOneEquiv (f : M →ₗ[R] N) :
    LinearMap.ker (twoTermDiff f 1) ≃ₗ[R] N :=
  (LinearEquiv.ofEq _ ⊤ (by
    rw [show twoTermDiff f 1 = 0 from rfl]
    exact LinearMap.ker_zero)).trans Submodule.topEquiv

/-- The equivalence forgets the kernel membership: it sends a cycle to its underlying vector. -/
example (f : M →ₗ[R] N) (x : LinearMap.ker (twoTermDiff f 1)) :
    twoTermKerOneEquiv f x = x.val := rfl

/-- Over `ℤ`, the cycle `(3 : ℤ)` of `ℤ →2 ℤ` in degree one is sent to `3`. -/
example : twoTermKerOneEquiv double ⟨(3 : ℤ), by
    rw [show twoTermDiff double 1 = 0 from rfl]
    exact LinearMap.mem_ker.mpr rfl⟩ = 3 := rfl

/-- The cycle module `ker (twoTermDiff f 1)` is finite projective when `N` is. This is the
step's input `hZ` for the two-term complex. -/
theorem twoTerm_ker_one_finite_projective [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) :
    Module.Finite R (LinearMap.ker (twoTermDiff f 1)) ∧
      Module.Projective R (LinearMap.ker (twoTermDiff f 1)) :=
  ⟨Module.Finite.equiv (twoTermKerOneEquiv f).symm,
    Module.Projective.of_equiv (twoTermKerOneEquiv f).symm⟩

/-- The comparison `A ⊗ ker (twoTermDiff f 1) → ker (twoTermDiff f 1 ⊗ A)` is bijective for
every scalar extension `A`: the differential maps onto the flat zero module. This is the
step's input `hZκ` for the two-term complex. -/
theorem twoTerm_kerBaseChange_one_bijective (f : M →ₗ[R] N)
    (A : Type*) [CommRing A] [Algebra R A] :
    Function.Bijective (TwoChartCech.kerBaseChangeHom (twoTermDiff f 1) A) := by
  haveI : Subsingleton (twoTerm f 2) := twoTerm_subsingleton f 0
  haveI : Module.Flat R (twoTerm f 2) := inferInstanceAs (Module.Flat R (Fin 0 → R))
  exact TwoChartCech.kerBaseChangeHom_bijective_of_surjective (twoTermDiff f 1) A
    (fun y => ⟨0, Subsingleton.elim _ _⟩)

/-- The kernel of multiplication by `2` on `ℤ` is zero. -/
theorem double_ker_subsingleton : Subsingleton (LinearMap.ker double) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  have hx := LinearMap.mem_ker.mp x.property
  have hy := LinearMap.mem_ker.mp y.property
  simp only [double, scal, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hx hy
  omega

/-- Where `a` vanishes in the residue field and multiplication by `a` is injective, the
comparison `κ(𝔭) ⊗ ker a → ker (a ⊗ κ(𝔭))` is not onto: its source is zero, while
`1 ⊗ 1` lies in the target and is nonzero. -/
theorem scal_kerBaseChange_not_surjective (a : R) (𝔭 : PrimeSpectrum R)
    (ha : algebraMap R 𝔭.asIdeal.ResidueField a = 0)
    [Subsingleton (LinearMap.ker (scal a))] :
    ¬ Function.Surjective (TwoChartCech.kerBaseChangeHom (scal a) 𝔭.asIdeal.ResidueField) := by
  intro hs
  have hmem : ((1 : 𝔭.asIdeal.ResidueField) ⊗ₜ[R] (1 : R)) ∈
      LinearMap.ker ((scal a).baseChange 𝔭.asIdeal.ResidueField) := by
    rw [LinearMap.mem_ker, scal_baseChange_apply, ha]
    exact zero_smul _ _
  haveI : Subsingleton (𝔭.asIdeal.ResidueField ⊗[R] LinearMap.ker (scal a)) :=
    tensor_subsingleton_right
  obtain ⟨z, hz⟩ := hs ⟨_, hmem⟩
  rw [Subsingleton.elim z 0, map_zero] at hz
  have h0 : ((1 : 𝔭.asIdeal.ResidueField) ⊗ₜ[R] (1 : R)) = 0 :=
    (congrArg Subtype.val hz).symm
  have h1 := congrArg (TensorProduct.rid R 𝔭.asIdeal.ResidueField) h0
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h1
  exact one_ne_zero h1

/-- At a prime containing `2`, the comparison `κ(𝔭) ⊗ ker 2 → ker (2 ⊗ κ(𝔭))` is not onto. -/
theorem double_kerBaseChange_not_surjective (𝔭 : PrimeSpectrum ℤ)
    (h2 : (2 : ℤ) ∈ 𝔭.asIdeal) :
    ¬ Function.Surjective
      (TwoChartCech.kerBaseChangeHom double 𝔭.asIdeal.ResidueField) :=
  haveI := double_ker_subsingleton
  scal_kerBaseChange_not_surjective (2 : ℤ) 𝔭 (Ideal.algebraMap_residueField_eq_zero.mpr h2)

/-- The comparison conclusion of the cycle statement and the step fails for `ℤ →2 ℤ`. -/
theorem double_kerBaseChange_not_bijective :
    ∃ 𝔭 : PrimeSpectrum ℤ, ¬ Function.Bijective
      (TwoChartCech.kerBaseChangeHom double 𝔭.asIdeal.ResidueField) := by
  obtain ⟨𝔭, h2⟩ := exists_prime_two_mem
  exact ⟨𝔭, fun hb => double_kerBaseChange_not_surjective 𝔭 h2 hb.2⟩

/-! ## Base-change check: vanishing after every scalar extension, computed directly -/

/-- Positive-degree cohomology of the two-term complex of a surjection vanishes after every
scalar extension `A`, by right exactness of `A ⊗ -` in degree one and trivial terms above.
Source: right exactness of the tensor product. -/
theorem twoTerm_baseChange_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (A : Type*) [CommRing A] [Algebra R A] :
    ∀ q : ℕ, Subsingleton
      (LinearMap.ker ((twoTermDiff f (q + 1)).baseChange A) ⧸
        (LinearMap.range ((twoTermDiff f q).baseChange A)).comap
          (LinearMap.ker ((twoTermDiff f (q + 1)).baseChange A)).subtype)
  | 0 => by
    apply Submodule.Quotient.subsingleton_iff |>.mpr
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y, hy⟩ := baseChange_surjective_of_surjective (A := A) f hf x.val
    exact Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨y, hy⟩)
  | k + 1 => by
    haveI := twoTerm_subsingleton f k
    haveI : Subsingleton (A ⊗[R] twoTerm f (k + 2)) := tensor_subsingleton_right
    apply Submodule.Quotient.subsingleton_iff |>.mpr
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [hx]
    exact Submodule.zero_mem _

end HodgeLean.Foundations.Library.BaseChange.FibreHSuccVanishingChecks
