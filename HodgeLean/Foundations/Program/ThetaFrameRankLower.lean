module

public import HodgeLean.Foundations.Program.TorusAlgebraization
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52ThetaRank
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52Nonzero
public import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # The lower bound for theta sections from a symplectic frame

For a lattice `Λ` with a weight-one filtration `F` and a Riemann form `Q`, suppose `Q` has a
symplectic frame: a basis `b (j, 0), b (j, 1)` of `Λ` and integers `D j` with
`Q l (b (j, 0)) = -D j · l_{(j,1)}` and `Q l (b (j, 1)) = D j · l_{(j,0)}`. Then the `k`-th power
theta sections `b5_sections Λ F hF Q k` have dimension at least `k ^ |ι| · ∏ |D j|` for `k > 0`.

The argument is the Schrödinger representation of the theta group, in the form of main's
`b52_theta_commutator_card_le_finrank` but with a commuting family of translations:
the translations by `x j = (k D j)⁻¹ b (j, 0)` commute on the section space (the span of the
`b (j, 0)` is isotropic), so they have a common eigenvector `s`; the translations of `s` by
`y m = Σ m_j (k D j)⁻¹ b (j, 1)`, for `m j < k |D j|`, are joint eigenvectors with pairwise
distinct joint eigenvalues, hence linearly independent. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program

namespace ThetaFrameRankLower

/-- A commuting finite family of endomorphisms of a nonzero finite-dimensional complex vector
space has a common eigenvector.
Source: Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §4.1,
Lemma (common eigenvector of commuting operators), citation not checked against the text. -/
theorem exists_common_eigenvector {J : Type*} [Fintype J] [DecidableEq J]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Nontrivial M]
    (f : J → Module.End ℂ M) (hf : ∀ i j, Commute (f i) (f j)) :
    ∃ v : M, v ≠ 0 ∧ ∀ j, ∃ a : ℂ, f j v = a • v := by
  suffices h : ∀ s : Finset J, ∀ W : Submodule ℂ M, W ≠ ⊥ → (∀ j, ∀ w ∈ W, f j w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ j ∈ s, ∃ a : ℂ, f j v = a • v by
    obtain ⟨v, -, hv, hj⟩ := h Finset.univ ⊤ top_ne_bot (fun _ _ _ ↦ Submodule.mem_top)
    exact ⟨v, hv, fun j ↦ hj j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro W hW _
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, hv0, fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
  | insert j₀ s _ ih =>
    intro W hW hinv
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((f j₀).restrict (hinv j₀))
    obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
    have hwE : f j₀ (w : M) = a • (w : M) := congrArg Subtype.val hw.apply_eq_smul
    let W' : Submodule ℂ M := W ⊓ (f j₀).eigenspace a
    have hw' : (w : M) ∈ W' :=
      Submodule.mem_inf.mpr ⟨w.2, Module.End.mem_eigenspace_iff.mpr hwE⟩
    have hW' : W' ≠ ⊥ := by
      intro h
      have h0 : (w : M) ∈ (⊥ : Submodule ℂ M) := h ▸ hw'
      exact hw.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 h0))
    have hinv' : ∀ j, ∀ x ∈ W', f j x ∈ W' := by
      intro j x hx
      obtain ⟨hxW, hxE⟩ := Submodule.mem_inf.1 hx
      rw [Module.End.mem_eigenspace_iff] at hxE
      refine Submodule.mem_inf.mpr ⟨hinv j x hxW, Module.End.mem_eigenspace_iff.mpr ?_⟩
      have hc : f j₀ (f j x) = f j (f j₀ x) := LinearMap.congr_fun (hf j₀ j).eq x
      rw [hc, hxE, map_smul]
    obtain ⟨v, hv, hv0, hs⟩ := ih W' hW' hinv'
    refine ⟨v, (Submodule.mem_inf.1 hv).1, hv0, ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨a, Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hv).2⟩
    · exact hs j hj

/-- The Hermitian pairing is additive over finite sums in its second argument.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1; `b5_H_add_right`. -/
theorem H_sum_right (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) {α : Type*} (s : Finset α) (z : b5_V Λ F)
    (v : α → b5_V Λ F) :
    b5_H Λ F hF Q z (∑ a ∈ s, v a) = ∑ a ∈ s, b5_H Λ F hF Q z (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [b5_H]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, b5_H_add_right, ih]

/-- Real scalars pull out of the imaginary part of the Hermitian pairing, left argument.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1; `b52_H_smul_left`. -/
theorem im_H_ofReal_smul_left (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (r : ℝ) (u w : b5_V Λ F) :
    (b5_H Λ F hF Q ((r : ℂ) • u) w).im = r * (b5_H Λ F hF Q u w).im := by
  rw [b52_H_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.im_ofReal_mul]

/-- Real scalars pull out of the imaginary part of the Hermitian pairing, right argument.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1;
`b52_H_smul_right`. -/
theorem im_H_ofReal_smul_right (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (r : ℝ) (u w : b5_V Λ F) :
    (b5_H Λ F hF Q u ((r : ℂ) • w)).im = r * (b5_H Λ F hF Q u w).im := by
  rw [b52_H_smul_right, Complex.im_ofReal_mul]

/-- The imaginary part of the pairing of a lattice vector with a real combination of lattice
vectors is the same combination of values of `Q`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 and §4.2;
`b5_imaginary_lattice`. -/
theorem im_H_lattice_sum (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) {α : Type*} (s : Finset α)
    (a : Λ) (c : α → ℝ) (e : α → Λ) :
    (b5_H Λ F hF Q (b5_lattice Λ F a) (∑ i ∈ s, (c i : ℂ) • b5_lattice Λ F (e i))).im =
      ∑ i ∈ s, c i * (Q a (e i) : ℝ) := by
  rw [H_sum_right, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [im_H_ofReal_smul_right, b5_imaginary_lattice Λ F hF Q hQ]

/-- The commutator exponent of two translations, in terms of the imaginary part.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §6.1 (the commutator
pairing `e^L`), citation not checked against the text. -/
theorem commutator_exponent (k : ℕ) (h : ℂ) :
    (k : ℂ) * Real.pi * (h - star h) =
      ((2 * Real.pi * ((k : ℝ) * h.im) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.star_def, Complex.sub_conj]
  push_cast
  ring

/-- A `k`-th power of a first-power theta section is a `k`-th power theta section.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1. -/
theorem pow_mem_sections (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (s : b5_sections Λ F hF Q 1) (k : ℕ) :
    s.val ^ k ∈ b5_sections Λ F hF Q k := by
  have hpow : s.val ^ k = fun z ↦ s.val z ^ k := rfl
  refine ⟨?_, ?_⟩
  · rw [hpow]
    exact s.property.1.pow k
  · intro l z
    rw [hpow]
    change s.val (z + b5_lattice Λ F l) ^ k = b5_factor Λ F hF Q l z ^ k * s.val z ^ k
    rw [s.property.2 l z, pow_one, mul_pow]

/-- The lattice vectors of a `ℤ`-basis of `Λ` form a real basis of the cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1;
`b2_latticeMap_basis`. -/
theorem lattice_basis_real (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℤ Λ) :
    ∃ c : Module.Basis κ ℝ (b5_V Λ F), ∀ p, c p = b5_lattice Λ F (b p) := by
  obtain ⟨c, hc⟩ := b2_latticeMap_basis b F hF
  let e : ((ℂ ⊗[ℤ] Λ) ⧸ F) ≃ₗ[ℝ] b5_V Λ F :=
    (b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ F)).restrictScalars ℝ
  refine ⟨c.map e, fun p ↦ ?_⟩
  simp only [Module.Basis.map_apply, e, LinearEquiv.restrictScalars_apply, hc]
  rfl

end ThetaFrameRankLower

/-- Simultaneous-eigenvector form of `b52_theta_commutator_card_le_finrank`: for a commuting
family of section translations `x j` and a family `y i` whose joint commutator characters are
pairwise distinct, a nonzero section gives `card ι ≤ finrank`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §6.4 (the Schrödinger
representation of the theta group) and §3.2, Thm. 3.2.7; Mumford, *Tata Lectures on Theta III*
(1991), §1, citation not checked against the text. -/
theorem b52_theta_isotropic_card_le_finrank {J ι : Type*} [Fintype J] [DecidableEq J]
    [Fintype ι] (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ)
    (hherm : ∀ z w, star (b5_H Λ F hF Q w z) = b5_H Λ F hF Q z w)
    (k : ℕ) [Module.Finite ℂ (b5_sections Λ F hF Q k)]
    (x : J → b5_V Λ F) (y : ι → b5_V Λ F)
    (hx : ∀ j l, ∃ n : ℤ, (k : ℝ) * (b5_H Λ F hF Q (b5_lattice Λ F l) (x j)).im = n)
    (hy : ∀ i l, ∃ n : ℤ, (k : ℝ) * (b5_H Λ F hF Q (b5_lattice Λ F l) (y i)).im = n)
    (hcomm : ∀ j j', b5_H Λ F hF Q (x j) (x j') = b5_H Λ F hF Q (x j') (x j))
    (hchar : Function.Injective (fun i j ↦ Complex.exp ((k : ℂ) * Real.pi *
      (b5_H Λ F hF Q (x j) (y i) - b5_H Λ F hF Q (y i) (x j)))))
    (s₀ : b5_sections Λ F hF Q k) (hs₀ : s₀ ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℂ (b5_sections Λ F hF Q k) := by
  classical
  have : Nontrivial (b5_sections Λ F hF Q k) := ⟨⟨s₀, 0, hs₀⟩⟩
  let A : J → Module.End ℂ (b5_V Λ F → ℂ) := fun j ↦ b52_thetaTranslate Λ F hF Q k (x j)
  have hA : ∀ j j', Commute (A j) (A j') := by
    intro j j'
    have hc := b52_thetaTranslate_commutator Λ F hF Q k (x j) (x j')
    rw [hcomm j j', sub_self, mul_zero, Complex.exp_zero, one_smul] at hc
    exact hc
  let T : J → Module.End ℂ (b5_sections Λ F hF Q k) := fun j ↦
    b52_sectionTranslation Λ F hF Q hherm k (x j) (hx j)
  have hT : ∀ j j', Commute (T j) (T j') := by
    intro j j'
    refine LinearMap.ext fun s ↦ Subtype.ext ?_
    exact LinearMap.congr_fun (hA j j').eq s.val
  obtain ⟨s, hs0, hseig⟩ := ThetaFrameRankLower.exists_common_eigenvector T hT
  choose a ha using hseig
  have hsval : s.val ≠ 0 := fun h ↦ hs0 (Subtype.ext h)
  have heig : ∀ j, A j s.val = a j • s.val := fun j ↦ congrArg Subtype.val (ha j)
  have ha0 : ∀ j, a j ≠ 0 := by
    intro j h
    apply hsval
    apply b52_thetaTranslate_injective Λ F hF Q k (x j)
    change A j s.val = A j 0
    rw [heig j, h, zero_smul, map_zero]
  let χ : ι → J → ℂ := fun i j ↦ Complex.exp ((k : ℂ) * Real.pi *
    (b5_H Λ F hF Q (x j) (y i) - b5_H Λ F hF Q (y i) (x j)))
  let v : ι → (b5_V Λ F → ℂ) := fun i ↦ b52_thetaTranslate Λ F hF Q k (y i) s.val
  have hv : ∀ i, v i ∈ ⨅ j, (A j).maxGenEigenspace (χ i j * a j) := by
    intro i
    rw [Submodule.mem_iInf]
    intro j
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff]
    have h := LinearMap.congr_fun (b52_thetaTranslate_commutator Λ F hF Q k (x j) (y i)) s.val
    change A j (v i) = χ i j • b52_thetaTranslate Λ F hF Q k (y i) (A j s.val) at h
    rw [heig j, map_smul, smul_smul] at h
    exact h
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
    (fun i j φ ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hA j i) φ)
  have hinj : Function.Injective (fun i j ↦ χ i j * a j) := by
    intro i i' h
    apply hchar
    funext j
    exact mul_right_cancel₀ (ha0 j) (congrFun h j)
  have hv0 : ∀ i, v i ≠ 0 := by
    intro i h
    apply hsval
    apply b52_thetaTranslate_injective Λ F hF Q k (y i)
    change v i = _
    rw [h, map_zero]
  have hli : LinearIndependent ℂ v :=
    (hind.comp hinj).linearIndependent _ (fun i ↦ hv i) hv0
  have hw : LinearIndependent ℂ (fun i ↦
      b52_sectionTranslation Λ F hF Q hherm k (y i) (hy i) s) :=
    LinearIndependent.of_comp (b5_sections Λ F hF Q k).subtype hli
  exact hw.fintype_card_le_finrank

/-- **Lower bound for theta sections from a symplectic frame.** If the Riemann form `Q` has the
standard symplectic shape of type `D` in a basis `b` of `Λ`
(`Q l (b (j, 0)) = -D j · l_{(j,1)}`, `Q l (b (j, 1)) = D j · l_{(j,0)}`), then the `k`-th power
theta sections have dimension at least `k ^ |ι| · ∏ |D j|` for `k > 0`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, Thm. 3.2.7 and
§6.4 (Schrödinger representation), citation not checked against the text. -/
theorem b5_sections_finrank_ge_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0))
    (k : ℕ) (hk : 0 < k) :
    k ^ Fintype.card ι * ∏ i, (D i).natAbs ≤
      Module.finrank ℂ (b5_sections Λ F hF Q k) := by
  classical
  by_cases hD : ∀ i, D i ≠ 0
  swap
  · obtain ⟨i, hi⟩ := not_forall.mp hD
    rw [not_not] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, Int.natAbs_zero]), mul_zero]
    exact Nat.zero_le _
  have := b5_sections_finite Λ F hF Q hQ k
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hkD : ∀ j, (k : ℝ) * (D j : ℝ) ≠ 0 := fun j ↦
    mul_ne_zero hk0 (Int.cast_ne_zero.mpr (hD j))
  have hDr : ∀ j, (D j : ℝ) ≠ 0 := fun j ↦ Int.cast_ne_zero.mpr (hD j)
  -- a nonzero `k`-th power section
  obtain ⟨s₁, hs₁⟩ := b52_exists_nonzero_section Λ F hF Q (b5_hermitian Λ F hF Q hQ)
    (b5_imaginary_lattice Λ F hF Q hQ) (b5_positive Λ F hF Q hQ)
    (b5_factor_cocycle Λ F hF Q hQ)
  let s₀ : b5_sections Λ F hF Q k :=
    ⟨s₁.val ^ k, ThetaFrameRankLower.pow_mem_sections Λ F hF Q s₁ k⟩
  have hs₀ : s₀ ≠ 0 := by
    intro h
    apply hs₁
    funext z
    have hz := congrFun (congrArg Subtype.val h) z
    change s₁.val z ^ k = 0 at hz
    exact pow_eq_zero_iff hk.ne' |>.mp hz
  -- the frame translations
  let r : ι → ℝ := fun j ↦ ((k : ℝ) * D j)⁻¹
  let x : ι → b5_V Λ F := fun j ↦ ((r j : ℝ) : ℂ) • b5_lattice Λ F (b (j, 0))
  let c : ((i : ι) → Fin (k * (D i).natAbs)) → ι → ℝ := fun m i ↦ ((m i : ℕ) : ℝ) * r i
  let y : ((i : ι) → Fin (k * (D i).natAbs)) → b5_V Λ F := fun m ↦
    ∑ i, ((c m i : ℝ) : ℂ) • b5_lattice Λ F (b (i, 1))
  have hrepr : ∀ (p q : ι × Fin 2), (b.repr (b p) q : ℤ) = if p = q then 1 else 0 := by
    intro p q
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  have hQx : ∀ l j, (k : ℝ) * (b5_H Λ F hF Q (b5_lattice Λ F l) (x j)).im =
      ((-(b.repr l (j, 1)) : ℤ) : ℝ) := by
    intro l j
    rw [ThetaFrameRankLower.im_H_ofReal_smul_right, b5_imaginary_lattice Λ F hF Q hQ, hb₀]
    simp only [r, Int.cast_neg, Int.cast_mul]
    field_simp [hkD j, hDr j]
  have hQy : ∀ m l, (k : ℝ) * (b5_H Λ F hF Q (b5_lattice Λ F l) (y m)).im =
      ((∑ i, ((m i : ℕ) : ℤ) * b.repr l (i, 0) : ℤ) : ℝ) := by
    intro m l
    rw [ThetaFrameRankLower.im_H_lattice_sum Λ F hF Q hQ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb₁]
    simp only [c, r, Int.cast_mul]
    field_simp [hkD i, hDr i]
  have hcomm : ∀ j j', b5_H Λ F hF Q (x j) (x j') = b5_H Λ F hF Q (x j') (x j) := by
    intro j j'
    have him : (b5_H Λ F hF Q (x j) (x j')).im = 0 := by
      rw [ThetaFrameRankLower.im_H_ofReal_smul_left, ThetaFrameRankLower.im_H_ofReal_smul_right,
        b5_imaginary_lattice Λ F hF Q hQ,
        hb₀, hrepr]
      simp
    rw [← b5_hermitian Λ F hF Q hQ (x j') (x j), Complex.star_def,
      Complex.conj_eq_iff_im.mpr him]
  have hchar_val : ∀ m j, (k : ℝ) * (b5_H Λ F hF Q (x j) (y m)).im =
      ((m j : ℕ) : ℝ) / ((k : ℝ) * D j) := by
    intro m j
    rw [ThetaFrameRankLower.im_H_ofReal_smul_left, ThetaFrameRankLower.im_H_lattice_sum Λ F hF Q hQ]
    have hsum : ∑ i, c m i * (Q (b (j, 0)) (b (i, 1)) : ℝ) = c m j * (D j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · rw [hb₁, hrepr]
        simp
      · intro i _ hij
        rw [hb₁, hrepr]
        simp [Ne.symm hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    simp only [c, r]
    field_simp [hkD j, hDr j]
  have hinj : Function.Injective (fun m j ↦ Complex.exp ((k : ℂ) * Real.pi *
      (b5_H Λ F hF Q (x j) (y m) - b5_H Λ F hF Q (y m) (x j)))) := by
    intro m m' h
    funext j
    have hj := congrFun h j
    simp only at hj
    rw [← b5_hermitian Λ F hF Q hQ (y m) (x j), ← b5_hermitian Λ F hF Q hQ (y m') (x j),
      ThetaFrameRankLower.commutator_exponent, ThetaFrameRankLower.commutator_exponent,
      Complex.exp_eq_exp_iff_exists_int] at hj
    obtain ⟨n, hn⟩ := hj
    have hre0 : (((2 * Real.pi * ((k : ℝ) * (b5_H Λ F hF Q (x j) (y m)).im) -
        2 * Real.pi * ((k : ℝ) * (b5_H Λ F hF Q (x j) (y m')).im) - 2 * Real.pi * n : ℝ)) : ℂ) *
        Complex.I = 0 := by
      push_cast at hn ⊢
      linear_combination hn
    have hre := (mul_eq_zero.mp hre0).resolve_right Complex.I_ne_zero
    rw [Complex.ofReal_eq_zero, hchar_val, hchar_val] at hre
    have h1 : ((m j : ℕ) : ℝ) / ((k : ℝ) * D j) - ((m' j : ℕ) : ℝ) / ((k : ℝ) * D j) - n = 0 := by
      have h2 : 2 * Real.pi * (((m j : ℕ) : ℝ) / ((k : ℝ) * D j) -
          ((m' j : ℕ) : ℝ) / ((k : ℝ) * D j) - n) = 0 := by
        linear_combination hre
      exact (mul_eq_zero.mp h2).resolve_left (by positivity)
    rw [div_sub_div_same, sub_eq_zero, div_eq_iff (hkD j)] at h1
    have hreal : ((m j : ℕ) : ℝ) = ((m' j : ℕ) : ℝ) + n * ((k : ℝ) * D j) := by
      linear_combination h1
    have hint : ((m j : ℕ) : ℤ) = ((m' j : ℕ) : ℤ) + n * ((k : ℤ) * D j) := by
      exact_mod_cast hreal
    have hlt : ((m j : ℕ) : ℤ) < (k : ℤ) * |D j| := by
      have := (m j).isLt
      have hcast : ((k * (D j).natAbs : ℕ) : ℤ) = (k : ℤ) * |D j| := by
        push_cast [Int.natCast_natAbs]
        ring
      omega
    have hlt' : ((m' j : ℕ) : ℤ) < (k : ℤ) * |D j| := by
      have := (m' j).isLt
      have hcast : ((k * (D j).natAbs : ℕ) : ℤ) = (k : ℤ) * |D j| := by
        push_cast [Int.natCast_natAbs]
        ring
      omega
    have hn0 : n = 0 := by
      have habs : |n| * ((k : ℤ) * |D j|) < 1 * ((k : ℤ) * |D j|) := by
        have h1 : |((m j : ℕ) : ℤ) - ((m' j : ℕ) : ℤ)| = |n| * ((k : ℤ) * |D j|) := by
          rw [hint, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
        rw [← h1, one_mul, abs_sub_lt_iff]
        constructor <;> omega
      have hpos : 0 < (k : ℤ) * |D j| :=
        mul_pos (by exact_mod_cast hk) (abs_pos.mpr (hD j))
      have := lt_of_mul_lt_mul_right habs hpos.le
      have := abs_lt.mp this
      omega
    rw [hn0] at hint
    exact Fin.ext (by omega)
  have hcard := b52_theta_isotropic_card_le_finrank Λ F hF Q (b5_hermitian Λ F hF Q hQ) k x y
    (fun j l ↦ ⟨_, hQx l j⟩) (fun m l ↦ ⟨_, hQy m l⟩) hcomm hinj s₀ hs₀
  calc k ^ Fintype.card ι * ∏ i, (D i).natAbs
      = Fintype.card ((i : ι) → Fin (k * (D i).natAbs)) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ _ := hcard

/-- **No zero divisor in a symplectic frame.** If a Riemann form has
`Q l (b (j, 0)) = -D j · l_{(j,1)}` for a basis `b`, then `D j ≠ 0`: otherwise `b (j, 0)` pairs to
zero with the lattice, hence `Im H(·, b (j, 0)) = 0` on the cover, and then
`Re H(b (j, 0), b (j, 0)) = -Im H(i · b (j, 0), b (j, 0)) = 0` contradicts positivity.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 (a positive definite
`H` has nondegenerate `Im H`), citation not checked against the text. -/
theorem b5_frame_divisor_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1))) (j : ι) : D j ≠ 0 := by
  intro hDj
  obtain ⟨c, hc⟩ := ThetaFrameRankLower.lattice_basis_real Λ F hF b
  have hv : b5_lattice Λ F (b (j, 0)) ≠ 0 := by
    rw [← hc]
    exact c.ne_zero _
  let φ : b5_V Λ F →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (b5_H Λ F hF Q z (b5_lattice Λ F (b (j, 0)))).im
      map_add' := fun z w ↦ by
        change (b5_H Λ F hF Q (z + w) _).im = (b5_H Λ F hF Q z _).im + (b5_H Λ F hF Q w _).im
        rw [(b52_H_real_bilinear Λ F hF Q).add_left, Complex.add_im]
      map_smul' := fun r z ↦ by
        have hrz : r • z = (r : ℂ) • z := by
          funext i
          simp [Complex.real_smul]
        change (b5_H Λ F hF Q (r • z) _).im = r • (b5_H Λ F hF Q z _).im
        rw [hrz, ThetaFrameRankLower.im_H_ofReal_smul_left, smul_eq_mul] }
  have hφ : φ = 0 := c.ext fun p ↦ by
    change (b5_H Λ F hF Q (c p) (b5_lattice Λ F (b (j, 0)))).im = 0
    rw [hc, b5_imaginary_lattice Λ F hF Q hQ, hb₀, hDj, zero_mul, neg_zero, Int.cast_zero]
  have h1 : φ (Complex.I • b5_lattice Λ F (b (j, 0))) = 0 := by
    rw [hφ]
    rfl
  change (b5_H Λ F hF Q (Complex.I • b5_lattice Λ F (b (j, 0)))
    (b5_lattice Λ F (b (j, 0)))).im = 0 at h1
  rw [b52_H_smul_left, Complex.star_def, Complex.conj_I, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im] at h1
  have hpos := b5_positive Λ F hF Q hQ _ hv
  linarith

end HodgeLean.Foundations.Program

#print axioms HodgeLean.Foundations.Program.ThetaFrameRankLower.exists_common_eigenvector
#print axioms HodgeLean.Foundations.Program.b52_theta_isotropic_card_le_finrank
#print axioms HodgeLean.Foundations.Program.b5_sections_finrank_ge_of_frame
#print axioms HodgeLean.Foundations.Program.b5_frame_divisor_ne_zero
