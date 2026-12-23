module

public import HodgeLean.Foundations.Library.BaseChange.FibreHSuccVanishingProofs
public import HodgeLean.Foundations.Library.BaseChange.FibreHSuccVanishingChecks

/-! # Positive-degree vanishing from fibre vanishing

Scope. Pure commutative algebra over an arbitrary commutative ring `R`, with no
geometry imported. For a complex `P 0 → P 1 → ⋯` of finite projective `R`-modules
that is zero from some degree on, fibre cohomology `H^{q+1}(P ⊗ κ(𝔭)) = 0` for every
prime `𝔭` and every `q` implies `H^{q+1}(P) = 0` for every `q`
(`finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero`), and the same vanishing
after every scalar extension `A` (`finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero`,
the form unit 4 reads at `A = R` through `projective_flat_finite_model_on_pullback_cover`,
`PullbackCoverFiniteModel.lean:22`). The descending induction
behind it is split into one step (`fibre_HSucc_zero_step`) and the cycle statement
(`finite_projective_complex_cycles_of_fibre_HSucc_zero`): every cycle module is finite
projective and commutes with passage to every residue field.

No `[IsNoetherianRing R]` is assumed: the cokernels in the induction are
quotients of finite modules, and Nakayama needs no Noetherian hypothesis. A Noetherian
consumer applies the statement unchanged (see the Noetherian example after
`finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero`).

Degree `0` is not claimed here: `H⁰ = ker (e 0)` is in general nonzero; its
finite projectivity and base change are proved in this library
(`finite_projective_complex_H0_of_fibre_H1_zero`,
`finite_projective_complex_H0_baseChange_of_fibre_H1_zero`). No sheaf, scheme or
cohomology-and-base-change statement is made; that is unit 4, and its application of
the base-change form is checked in `FibreHSuccVanishingConsumer`. -/

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange
universe u v w

/-- One descending step: fibre vanishing at `Q` and a finite projective cycle module
`ker e` whose fibre comparison is bijective give `H(Q) = 0`, a finite projective cycle
module `ker d`, and bijective fibre comparison for `d`.
Source: Mumford, Abelian Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press,
2nd ed. 1974, §5, Corollary 3 and its proof (Nakayama step);
Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a),(b). -/
theorem fibre_HSucc_zero_step
    {R : Type u} [CommRing R]
    {P Q T : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
    [Module.Finite R P] [Module.Projective R P]
    (d : P →ₗ[R] Q) (e : Q →ₗ[R] T) (hde : e.comp d = 0)
    (hZ : Module.Finite R (LinearMap.ker e) ∧ Module.Projective R (LinearMap.ker e))
    (hZκ : ∀ 𝔭 : PrimeSpectrum R,
      Function.Bijective (TwoChartCech.kerBaseChangeHom e 𝔭.asIdeal.ResidueField))
    (hfib : ∀ 𝔭 : PrimeSpectrum R, Subsingleton
      (LinearMap.ker (e.baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range (d.baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker (e.baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    Subsingleton (LinearMap.ker e ⧸ (LinearMap.range d).comap (LinearMap.ker e).subtype) ∧
      Module.Finite R (LinearMap.ker d) ∧ Module.Projective R (LinearMap.ker d) ∧
      ∀ 𝔭 : PrimeSpectrum R,
        Function.Bijective (TwoChartCech.kerBaseChangeHom d 𝔭.asIdeal.ResidueField) :=
  fibre_HSucc_zero_step_aux d e hde hZ hZκ hfib

/-- The step in the last degree of the two-term complex of a linear map `f : M → N`
(with `T = 0`), the shape used by the cycle statement at `j = 0`. Every binder of the step
is filled by a compiled check: `hZ` by `twoTerm_ker_one_finite_projective` and `hZκ` by
`twoTerm_kerBaseChange_one_bijective` (zero map onto the flat zero module). -/
example {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) :
    Module.Finite R (LinearMap.ker f) ∧ Module.Projective R (LinearMap.ker f) := by
  haveI := (FibreHSuccVanishingChecks.twoTerm_finite_projective f 0).1
  haveI := (FibreHSuccVanishingChecks.twoTerm_finite_projective f 0).2
  have h := fibre_HSucc_zero_step (FibreHSuccVanishingChecks.twoTermDiff f 0)
    (FibreHSuccVanishingChecks.twoTermDiff f 1)
    (FibreHSuccVanishingChecks.twoTerm_comp f 0)
    (FibreHSuccVanishingChecks.twoTerm_ker_one_finite_projective f)
    (fun 𝔭 => FibreHSuccVanishingChecks.twoTerm_kerBaseChange_one_bijective f
      𝔭.asIdeal.ResidueField)
    (fun 𝔭 => FibreHSuccVanishingChecks.twoTerm_fibre_of_surjective f hf 𝔭 0)
  exact ⟨h.2.1, h.2.2.1⟩

/-- The step's input `hZκ` is inhabited on the two-term complex. -/
example {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (𝔭 : PrimeSpectrum R) :
    Function.Bijective (TwoChartCech.kerBaseChangeHom
      (FibreHSuccVanishingChecks.twoTermDiff f 1) 𝔭.asIdeal.ResidueField) :=
  FibreHSuccVanishingChecks.twoTerm_kerBaseChange_one_bijective f _

/-- The step's input `hZ` is inhabited on the two-term complex. -/
example {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) :
    Module.Finite R (LinearMap.ker (FibreHSuccVanishingChecks.twoTermDiff f 1)) ∧
      Module.Projective R (LinearMap.ker (FibreHSuccVanishingChecks.twoTermDiff f 1)) :=
  FibreHSuccVanishingChecks.twoTerm_ker_one_finite_projective f

/-- Every cycle module of a bounded finite projective complex with vanishing positive
fibre cohomology is finite projective and commutes with passage to residue fields.
Source: Mumford, Abelian Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press,
2nd ed. 1974, §5, Corollary 3 (descending induction from the top
degree); Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a),(b). -/
theorem finite_projective_complex_cycles_of_fibre_HSucc_zero
    {R : Type u} [CommRing R]
    (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hP : ∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hfib : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    ∀ j, Module.Finite R (LinearMap.ker (e j)) ∧ Module.Projective R (LinearMap.ker (e j)) ∧
      ∀ 𝔭 : PrimeSpectrum R,
        Function.Bijective (TwoChartCech.kerBaseChangeHom (e j) 𝔭.asIdeal.ResidueField) :=
  finite_projective_complex_cycles_of_fibre_HSucc_zero_aux P e he hP hbd hfib

/-- The kernel of a surjection between finite projective modules, read off the cycle
statement for its two-term complex. -/
example {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) :
    Module.Finite R (LinearMap.ker f) ∧ Module.Projective R (LinearMap.ker f) :=
  let h := finite_projective_complex_cycles_of_fibre_HSucc_zero
    (FibreHSuccVanishingChecks.twoTerm f) (FibreHSuccVanishingChecks.twoTermDiff f)
    (FibreHSuccVanishingChecks.twoTerm_comp f)
    (FibreHSuccVanishingChecks.twoTerm_finite_projective f)
    (FibreHSuccVanishingChecks.twoTerm_bounded f)
    (FibreHSuccVanishingChecks.twoTerm_fibre_of_surjective f hf) 0
  ⟨h.1, h.2.1⟩

/-- The comparison conclusion of the cycle statement (and of the step) is not automatic:
for `ℤ →2 ℤ` it fails at a prime containing `2`, where `κ ⊗ ker 2 = 0` but
`ker (2 ⊗ κ) = κ`; there the fibre hypothesis fails too
(`FibreHSuccVanishingChecks.double_fibre_one_nontrivial_of_two_mem`). -/
example : ∃ 𝔭 : PrimeSpectrum ℤ, ¬ Function.Bijective
    (TwoChartCech.kerBaseChangeHom FibreHSuccVanishingChecks.double 𝔭.asIdeal.ResidueField) :=
  FibreHSuccVanishingChecks.double_kerBaseChange_not_bijective

/-- Positive-degree cohomology of a bounded complex of finite projective modules
vanishes when every positive-degree fibre cohomology vanishes at every prime.
Source: Mumford, Abelian Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press,
2nd ed. 1974, §5, Corollary 3 (fibre `H^i = 0` for all `y`
gives `R^{i-1}f_* ⊗ k(y) ≅ H^{i-1}`), with Nakayama; Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a),(b). -/
theorem finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero
    {R : Type u} [CommRing R]
    (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hP : ∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hfib : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    ∀ q, Subsingleton (LinearMap.ker (e (q + 1)) ⧸
      (LinearMap.range (e q)).comap (LinearMap.ker (e (q + 1))).subtype) :=
  finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero_aux P e he hP hbd hfib

/-- Consumer shape (unit 4): a Noetherian base and a two-term complex of finite
projective modules whose differential is onto; the statement applies unchanged. -/
example {R : Type u} [CommRing R] [IsNoetherianRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (q : ℕ) :
    Subsingleton (LinearMap.ker (FibreHSuccVanishingChecks.twoTermDiff f (q + 1)) ⧸
      (LinearMap.range (FibreHSuccVanishingChecks.twoTermDiff f q)).comap
        (LinearMap.ker (FibreHSuccVanishingChecks.twoTermDiff f (q + 1))).subtype) :=
  finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero
    (FibreHSuccVanishingChecks.twoTerm f) (FibreHSuccVanishingChecks.twoTermDiff f)
    (FibreHSuccVanishingChecks.twoTerm_comp f)
    (FibreHSuccVanishingChecks.twoTerm_finite_projective f)
    (FibreHSuccVanishingChecks.twoTerm_bounded f)
    (FibreHSuccVanishingChecks.twoTerm_fibre_of_surjective f hf) q

/-- Non-vacuity over `ℤ`: the projection complex `ℤ² → ℤ` meets every hypothesis (fibre
`H^{q+1} = 0` at every prime) while its `H⁰` is nonzero
(`FibreHSuccVanishingChecks.fst_H0_nontrivial`); the conclusion gives `H¹ = 0`. -/
example : Subsingleton
    (LinearMap.ker (FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 1) ⧸
      (LinearMap.range (FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 0)).comap
        (LinearMap.ker (FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 1)).subtype) :=
  finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero
    (FibreHSuccVanishingChecks.twoTerm (LinearMap.fst ℤ ℤ ℤ))
    (FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ))
    (FibreHSuccVanishingChecks.twoTerm_comp _)
    (FibreHSuccVanishingChecks.twoTerm_finite_projective _)
    (FibreHSuccVanishingChecks.twoTerm_bounded _)
    (FibreHSuccVanishingChecks.twoTerm_fibre_of_surjective _
      FibreHSuccVanishingChecks.fst_surjective) 0

/-- Positive-degree cohomology of a bounded complex of finite projective modules vanishes
after every scalar extension `A` when every positive-degree fibre cohomology vanishes at
every prime. Unit 4 reads it at `A = R` on the model of
`AlgebraicGeometry.Scheme.Modules.projective_flat_finite_model_on_pullback_cover`
(`PullbackCoverFiniteModel.lean:22`); see `FibreHSuccVanishingConsumer`.
Source: Mumford, Abelian Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press,
2nd ed. 1974, §5, Corollary 3 and its proof (the cycle modules are
direct summands, so their formation commutes with every base change); Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a),(b). -/
theorem finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero
    {R : Type u} [CommRing R]
    (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hP : ∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hfib : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    ∀ (A : Type w) [CommRing A] [Algebra R A] (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange A) ⧸
        (LinearMap.range ((e q).baseChange A)).comap
          (LinearMap.ker ((e (q + 1)).baseChange A)).subtype) :=
  finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero_aux P e he hP hbd hfib

/-- The base-change form on the two-term complex of a surjection between finite projective
modules, at an arbitrary scalar extension `A`. -/
example {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (A : Type u) [CommRing A] [Algebra R A]
    (q : ℕ) :
    Subsingleton (LinearMap.ker ((FibreHSuccVanishingChecks.twoTermDiff f (q + 1)).baseChange A) ⧸
      (LinearMap.range ((FibreHSuccVanishingChecks.twoTermDiff f q).baseChange A)).comap
        (LinearMap.ker ((FibreHSuccVanishingChecks.twoTermDiff f (q + 1)).baseChange A)).subtype) :=
  finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero
    (FibreHSuccVanishingChecks.twoTerm f) (FibreHSuccVanishingChecks.twoTermDiff f)
    (FibreHSuccVanishingChecks.twoTerm_comp f)
    (FibreHSuccVanishingChecks.twoTerm_finite_projective f)
    (FibreHSuccVanishingChecks.twoTerm_bounded f)
    (FibreHSuccVanishingChecks.twoTerm_fibre_of_surjective f hf) A q

/-- Evidence over `ℤ` at `A = ℚ`, statement side: the base-change form applied to the
projection complex `ℤ² → ℤ` gives `H¹(P ⊗ ℚ) = 0` at `q = 0`. -/
example : Subsingleton
    (LinearMap.ker ((FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 1).baseChange ℚ) ⧸
      (LinearMap.range
        ((FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 0).baseChange ℚ)).comap
        (LinearMap.ker
          ((FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 1).baseChange ℚ)).subtype) :=
  finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero
    (FibreHSuccVanishingChecks.twoTerm (LinearMap.fst ℤ ℤ ℤ))
    (FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ))
    (FibreHSuccVanishingChecks.twoTerm_comp _)
    (FibreHSuccVanishingChecks.twoTerm_finite_projective _)
    (FibreHSuccVanishingChecks.twoTerm_bounded _)
    (FibreHSuccVanishingChecks.twoTerm_fibre_of_surjective _
      FibreHSuccVanishingChecks.fst_surjective) ℚ 0

/-- Evidence over `ℤ` at `A = ℚ`, direct side: the same vanishing `H¹(P ⊗ ℚ) = 0` for the
projection complex, computed by right exactness (`twoTerm_baseChange_of_surjective`) without
the statement; it agrees with the statement side above. -/
example : Subsingleton
    (LinearMap.ker ((FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 1).baseChange ℚ) ⧸
      (LinearMap.range
        ((FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 0).baseChange ℚ)).comap
        (LinearMap.ker
          ((FibreHSuccVanishingChecks.twoTermDiff (LinearMap.fst ℤ ℤ ℤ) 1).baseChange ℚ)).subtype) :=
  FibreHSuccVanishingChecks.twoTerm_baseChange_of_surjective _
    FibreHSuccVanishingChecks.fst_surjective ℚ 0

/-- Non-vacuity of the base-change conclusion: for `ℤ →2 ℤ` it fails at `A = κ(𝔭)` with
`2 ∈ 𝔭`, so it is not a triviality of the terms; the dropped hypothesis is `hfib` at that
prime. -/
example : ∃ (𝔭 : PrimeSpectrum ℤ), ¬ Subsingleton
    (LinearMap.ker ((FibreHSuccVanishingChecks.twoTermDiff FibreHSuccVanishingChecks.double 1).baseChange
        𝔭.asIdeal.ResidueField) ⧸
      (LinearMap.range ((FibreHSuccVanishingChecks.twoTermDiff FibreHSuccVanishingChecks.double
          0).baseChange 𝔭.asIdeal.ResidueField)).comap
        (LinearMap.ker ((FibreHSuccVanishingChecks.twoTermDiff FibreHSuccVanishingChecks.double
          1).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
  obtain ⟨𝔭, h2⟩ := FibreHSuccVanishingChecks.exists_prime_two_mem
  exact ⟨𝔭, FibreHSuccVanishingChecks.double_fibre_one_nontrivial_of_two_mem 𝔭 h2⟩

end HodgeLean.Foundations.Library.BaseChange
