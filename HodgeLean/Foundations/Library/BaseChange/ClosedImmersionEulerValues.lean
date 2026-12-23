module

public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs
public import HodgeLean.Foundations.Library.BaseChange.FiniteProjectiveSpaceCohomology
public import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
public import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
public import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishingProofs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Euler values of twists on a closed subscheme of projective space over a field

The closed-immersion Euler polynomial statement from the Euler recurrence. On a closed
subscheme of standard projective space over a field, every twist of a coherent module has
finite Čech cohomology on the pulled-back standard cover, vanishing above the ambient
dimension, so it has one Euler value on every ordered affine cover (cover independence).
The recurrence makes the forward difference of order `n + 1` vanish, so the Euler values
are the values of a rational polynomial of degree at most `n` (Gregory-Newton formula), and
Serre vanishing on the subscheme identifies them with the section dimensions for large twists.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
  (HasOrderedCechEulerValue ClosedImmersionEulerDifference ClosedImmersionEulerPolynomial)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionEulerValues

universe u

/-- An Euler value on one ordered affine cover is an Euler value on every ordered affine cover,
for a quasicoherent module over a separated scheme over a field.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, Theorem 4.5 (Čech cohomology of an
affine cover computes sheaf cohomology), citation not checked against the text. -/
theorem hasOrderedCechEulerValue_of_cover {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsSeparated f] (M : X.Modules) [M.IsQuasicoherent]
    {K L : X.OrderedAffineCover} {χ : ℤ} (h : HasOrderedCechEulerValue f M K χ) :
    HasOrderedCechEulerValue f M L χ := by
  obtain ⟨h0, hs, N, ht, hχ⟩ := h
  let e0 : (toOModulePresheaf f M).H0 K ≃ₗ[k] (toOModulePresheaf f M).H0 L :=
    orderedH0CoverEquiv f M K L
  let E (q : ℕ) : (toOModulePresheaf f M).HSucc K q ≃ₗ[k] (toOModulePresheaf f M).HSucc L q :=
    Classical.choice (orderedAffineCover_positive_cohomology_equiv f M K L q)
  refine ⟨Module.Finite.equiv e0, fun q => Module.Finite.equiv (E q), N, fun q hq => ?_, ?_⟩
  · have := ht q hq
    exact (E q).symm.toEquiv.subsingleton
  · refine hχ.trans ?_
    exact congrArg₂ (· + ·) (congrArg (fun m : ℕ => (m : ℤ)) e0.finrank_eq)
      (Finset.sum_congr rfl fun q _ => congrArg (fun m : ℕ => (-1 : ℤ) ^ (q + 1) * (m : ℤ))
        (E q).finrank_eq)

/-- On the standard cover pulled back along a closed immersion into `ℙⁿ`, positive Čech
cohomology vanishes from degree `n + 1` on: there are no strictly increasing chains of
`q + 2 > n + 1` chart indices.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, §4 (alternating Čech complex of a
cover by `n + 1` opens), citation not checked against the text. -/
theorem stdCoverPullback_HSucc_subsingleton {R : Type u} [CommRing R] {n : ℕ} {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion j]
    (M : X.Modules) (q : ℕ) (hq : n ≤ q) :
    Subsingleton ((toOModulePresheaf (j ≫ ProjSpace.π R n) M).HSucc
      (ProjSpace.stdCoverPullback j) q) := by
  have hcoh : Subsingleton ((toOModulePresheaf (j ≫ ProjSpace.π R n) M).cochain
      (ProjSpace.stdCoverPullback j) (q + 1)) := by
    have hempty := ProjSpaceCech.Idx.isEmpty_of_lt n (Nat.lt_succ_of_le hq)
    exact ⟨fun x y => funext fun s =>
      (hempty.false (AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.idxEquiv
        j (q + 1) s)).elim⟩
  exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
    congrArg _ (Subtype.ext (hcoh.elim a.val b.val))⟩

/-- A coherent module on a closed subscheme of standard projective space over a field has one
Čech Euler value on every ordered affine cover.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, Theorem 5.2(a) (finite cohomology of
coherent sheaves on projective space) and Theorem 4.5, citation not checked against the text. -/
theorem exists_eulerValue {k : Type u} [Field k] (n : ℕ) {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion j]
    (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType] :
    ∃ χ : ℤ, ∀ K : X.OrderedAffineCover,
      HasOrderedCechEulerValue (j ≫ ProjSpace.π k n) N K χ := by
  obtain ⟨h0, hs⟩ := ProjSpace.finite_cohomology_of_finite_map k n j N
  have : IsSeparated (j ≫ ProjSpace.π k n) := inferInstance
  refine ⟨(Module.finrank k ((toOModulePresheaf (j ≫ ProjSpace.π k n) N).H0
      (ProjSpace.stdCoverPullback j)) : ℤ) +
    ∑ q ∈ Finset.range n, (-1 : ℤ) ^ (q + 1) *
      (Module.finrank k ((toOModulePresheaf (j ≫ ProjSpace.π k n) N).HSucc
        (ProjSpace.stdCoverPullback j) q) : ℤ), fun K => ?_⟩
  exact hasOrderedCechEulerValue_of_cover (j ≫ ProjSpace.π k n) N
    (K := ProjSpace.stdCoverPullback j) ⟨h0, hs, n, fun q hq => stdCoverPullback_HSucc_subsingleton j N q hq, rfl⟩

/-- The `n + 1`-st forward difference of a sequence satisfying the binomial recurrence of order
`n + 1` vanishes.
Source: Mathlib, `fwdDiff_iter_eq_sum_shift` (forward differences as alternating binomial sums). -/
theorem fwdDiff_iter_succ_eq_zero (n : ℕ) (χ : ℕ → ℤ)
    (h : ∀ d : ℕ, ∑ i ∈ Finset.range (n + 2),
      (-1 : ℤ) ^ i * (Nat.choose (n + 1) i : ℤ) * χ (d + i) = 0) (d : ℕ) :
    (fwdDiff 1)^[n + 1] χ d = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hterm : ∀ i ∈ Finset.range (n + 2),
      ((-1 : ℤ) ^ (n + 1 - i) * ((n + 1).choose i : ℤ)) • χ (d + i • 1) =
        (-1 : ℤ) ^ (n + 1) * ((-1 : ℤ) ^ i * (Nat.choose (n + 1) i : ℤ) * χ (d + i)) := by
    intro i hi
    have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsign : (-1 : ℤ) ^ (n + 1 - i) = (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ i := by
      have hsplit : (-1 : ℤ) ^ (n + 1) = (-1 : ℤ) ^ (n + 1 - i) * (-1 : ℤ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi']
      rw [hsplit, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [smul_eq_mul, smul_eq_mul, mul_one, hsign]
    ring
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [← Finset.mul_sum, h d, mul_zero]

/-- A sequence satisfying the binomial recurrence of order `n + 1` is given by a rational
polynomial of degree at most `n`.
Source: Mathlib, `shift_eq_sum_fwdDiff_iter` (Gregory-Newton formula) and
`descPochhammer_eval_eq_descFactorial`. -/
theorem eulerPolynomial_of_difference (n : ℕ) (χ : ℕ → ℤ)
    (h : ∀ d : ℕ, ∑ i ∈ Finset.range (n + 2),
      (-1 : ℤ) ^ i * (Nat.choose (n + 1) i : ℤ) * χ (d + i) = 0) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧ ∀ d : ℕ, (χ d : ℚ) = P.eval (d : ℚ) := by
  have hzero : ∀ m : ℕ, (fwdDiff (1 : ℕ))^[m] (0 : ℕ → ℤ) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have h0 : fwdDiff (1 : ℕ) (0 : ℕ → ℤ) = 0 := funext fun x => sub_self (0 : ℤ)
      rw [h0, ih]
  have hvan : ∀ m : ℕ, n + 1 ≤ m → (fwdDiff (1 : ℕ))^[m] χ = 0 := by
    intro m hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_add_apply,
      show (fwdDiff (1 : ℕ))^[n + 1] χ = 0 from funext (fwdDiff_iter_succ_eq_zero n χ h), hzero]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ, ∀ m, c m = (fwdDiff (1 : ℕ))^[m] χ 0 := ⟨_, fun _ => rfl⟩
  have hnewton : ∀ d : ℕ, χ d = ∑ m ∈ Finset.range (n + 1), (d.choose m : ℤ) * c m := by
    intro d
    have hs := shift_eq_sum_fwdDiff_iter (1 : ℕ) χ d 0
    rw [zero_add, smul_eq_mul, mul_one] at hs
    simp only [← hc, nsmul_eq_mul] at hs
    rw [hs]
    have hT : ∀ m ∈ Finset.range (d + 1 + (n + 1)),
        m ∉ Finset.range (d + 1) ∨ m ∉ Finset.range (n + 1) → (d.choose m : ℤ) * c m = 0 := by
      intro m _ hm
      rcases hm with hm | hm
      · have hdm : d < m := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        rw [Nat.choose_eq_zero_of_lt hdm, Nat.cast_zero, zero_mul]
      · have hnm : n + 1 ≤ m := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        rw [hc, congrFun (hvan m hnm) 0, Pi.zero_apply, mul_zero]
    rw [Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_right (d + 1) (n + 1)))
        (fun m hm hm' => hT m hm (Or.inl hm')),
      ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left (n + 1) (d + 1)))
        (fun m hm hm' => hT m hm (Or.inr hm'))]
  refine ⟨∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((c m : ℚ) / (m.factorial : ℚ)) * descPochhammer ℚ m, ?_, fun d => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  · rw [hnewton d, Polynomial.eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hf]
    ring

/-- The closed-immersion Euler polynomial statement from the closed-immersion Euler recurrence:
the twists of a coherent module on a closed subscheme of standard projective space over a field
have Euler values given by one rational polynomial of degree at most `n`, which also gives the
section dimensions of large twists.
Source: Stacks Project (2026), Lemmas 33.35.14 and 33.35.16; Hartshorne, Algebraic Geometry
(1977), Chapter III, Theorem 5.2(b) (Serre vanishing), citation not checked against the text. -/
theorem closedImmersionEulerPolynomial_of_difference
    (hD : ClosedImmersionEulerDifference.{u}) : ClosedImmersionEulerPolynomial.{u} := by
  intro k _ n X j _ M _ _
  dsimp only
  have hqc (d : ℕ) : (M ⊗ (Scheme.Modules.pullback j).obj
      ((ProjSpace.twistingSheaf k n).tensorPow d)).IsQuasicoherent :=
    HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishingProofs.twist_isQuasicoherent
      j M d
  have hft (d : ℕ) : (M ⊗ (Scheme.Modules.pullback j).obj
      ((ProjSpace.twistingSheaf k n).tensorPow d)).IsFiniteType :=
    HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishingProofs.twist_isFiniteType
      j M d
  have hex (d : ℕ) : ∃ χ : ℤ, ∀ K : X.OrderedAffineCover,
      HasOrderedCechEulerValue (j ≫ ProjSpace.π k n) (M ⊗ (Scheme.Modules.pullback j).obj
        ((ProjSpace.twistingSheaf k n).tensorPow d)) K χ := by
    have := hqc d
    have := hft d
    exact exists_eulerValue n j _
  choose χ hχ using hex
  obtain ⟨P, hP, hPχ⟩ := eulerPolynomial_of_difference n χ (hD n j M χ hχ)
  obtain ⟨c, hc⟩ :=
    HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishingProofs.finite_twist_HSucc_subsingleton_aux
      j M
  refine ⟨P, hP, fun d => ⟨χ d, hPχ d, hχ d⟩, c, fun d hd => ?_⟩
  let e := globalSectionsEquivOrderedH0 (j ≫ ProjSpace.π k n)
    (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow d))
    (ProjSpace.stdCoverPullback j)
  obtain ⟨h0, -, N, -, hval⟩ := hχ d (ProjSpace.stdCoverPullback j)
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  have hsum : ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) *
      (Module.finrank k ((toOModulePresheaf (j ≫ ProjSpace.π k n)
        (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow d))).HSucc
          (ProjSpace.stdCoverPullback j) q) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    have := hc d hd q
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have hrank : χ d = (Module.finrank k (sectionModuleOverBase (j ≫ ProjSpace.π k n)
      (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow d))
      ⊤) : ℤ) := by
    rw [hval, hsum, add_zero, e.finrank_eq]
  rw [← hPχ d, hrank, Int.cast_natCast]

#print axioms hasOrderedCechEulerValue_of_cover
#print axioms stdCoverPullback_HSucc_subsingleton
#print axioms exists_eulerValue
#print axioms fwdDiff_iter_succ_eq_zero
#print axioms eulerPolynomial_of_difference
#print axioms closedImmersionEulerPolynomial_of_difference

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionEulerValues
