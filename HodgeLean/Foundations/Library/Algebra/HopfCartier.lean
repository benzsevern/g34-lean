module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Cartier's theorem for finite commutative Hopf algebras

Over a field of characteristic zero, a finite-dimensional commutative Hopf algebra is
formally unramified, hence reduced and étale.

The route has two steps. A point derivation `d` at the counit has convolution powers
obeying the binomial Leibniz rule; in a finite-dimensional dual this forces `d = 0` in
characteristic zero. The antipode moves any derivation `D` to the point derivation
`b ↦ ∑ S b₍₁₎ • D b₍₂₎` at the counit, and `D` is recovered from it by coassociativity,
so every derivation vanishes and the module of Kähler differentials is zero.
-/

public section

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HodgeLean.Foundations.Library.Algebra.HopfCartier

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-! ### Convolution powers of a point derivation -/

/-- The external product `a ⊗ b ↦ f a * g b` of two functionals on `H`, as an element of
the convolution algebra of `H ⊗ H`. -/
private def boxProd (f g : WithConv (H →ₗ[k] k)) : WithConv (H ⊗[k] H →ₗ[k] k) :=
  (Algebra.TensorProduct.lmul' k : k ⊗[k] k →ₐ[k] k).convPostcomp
    (toConv (TensorProduct.map f.ofConv g.ofConv))

private theorem boxProd_apply (f g : WithConv (H →ₗ[k] k)) (a b : H) :
    (boxProd f g).ofConv (a ⊗ₜ b) = f.ofConv a * g.ofConv b := by
  simp [boxProd]

private theorem boxProd_mul (f g f' g' : WithConv (H →ₗ[k] k)) :
    boxProd f g * boxProd f' g' = boxProd (f * f') (g * g') := by
  simp only [boxProd, ← map_mul, TensorProduct.map_convMul_map]

private theorem boxProd_one_one : boxProd (1 : WithConv (H →ₗ[k] k)) 1 = 1 := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro a b
  rw [boxProd_apply]
  simp [TensorProduct.counit_tmul, mul_comm]

/-- Precomposing a point derivation at the counit with the multiplication splits it into
the two external products with the counit. -/
private theorem convPrecomp_mul_toConv (d : H →ₗ[k] k)
    (hd : ∀ a b : H, d (a * b) = counit (R := k) a * d b + d a * counit (R := k) b) :
    (Bialgebra.mulCoalgHom k H).convPrecomp (toConv d) =
      boxProd (toConv d) 1 + boxProd 1 (toConv d) := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro a b
  rw [ofConv_add, LinearMap.add_apply, boxProd_apply, boxProd_apply]
  simp [hd]
  ring

/-- The binomial Leibniz rule for the convolution powers of a point derivation at the
counit. -/
private theorem convPow_apply_mul (d : H →ₗ[k] k)
    (hd : ∀ a b : H, d (a * b) = counit (R := k) a * d b + d a * counit (R := k) b)
    (n : ℕ) (a b : H) :
    ((toConv d) ^ n).ofConv (a * b) = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : k) * (((toConv d) ^ j).ofConv a * ((toConv d) ^ (n - j)).ofConv b) := by
  set X := boxProd (toConv d) (1 : WithConv (H →ₗ[k] k)) with hX
  set Y := boxProd (1 : WithConv (H →ₗ[k] k)) (toConv d) with hY
  have hXY : Commute X Y := by
    change X * Y = Y * X
    rw [hX, hY, boxProd_mul, boxProd_mul, mul_one, one_mul]
  have hXi : ∀ i : ℕ, X ^ i = boxProd ((toConv d) ^ i) 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, boxProd_one_one]
    | succ i ih => rw [pow_succ, ih, hX, boxProd_mul, mul_one, ← pow_succ]
  have hYj : ∀ j : ℕ, Y ^ j = boxProd 1 ((toConv d) ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, boxProd_one_one]
    | succ j ih => rw [pow_succ, ih, hY, boxProd_mul, mul_one, ← pow_succ]
  have hterm : ∀ m : ℕ,
      (X ^ m * Y ^ (n - m) * (n.choose m : WithConv (H ⊗[k] H →ₗ[k] k))).ofConv (a ⊗ₜ b) =
        (n.choose m : k) * (((toConv d) ^ m).ofConv a * ((toConv d) ^ (n - m)).ofConv b) := by
    intro m
    rw [← nsmul_eq_mul', hXi, hYj, boxProd_mul, mul_one, one_mul, ofConv_smul,
      LinearMap.smul_apply, boxProd_apply, nsmul_eq_mul]
  calc ((toConv d) ^ n).ofConv (a * b)
      = ((Bialgebra.mulCoalgHom k H).convPrecomp ((toConv d) ^ n)).ofConv (a ⊗ₜ b) := by
        simp [-map_pow]
    _ = ((X + Y) ^ n).ofConv (a ⊗ₜ b) := by
        rw [map_pow, convPrecomp_mul_toConv d hd]
    _ = _ := by
        rw [hXY.add_pow, ofConv_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun m _ => hterm m

/-- Linearly independent functionals on a vector space have a dual family of vectors. -/
private theorem exists_dual_family {V : Type*} [AddCommGroup V] [Module k V] {N : ℕ}
    (f : Fin N → Module.Dual k V) (hf : LinearIndependent k f) :
    ∃ v : Fin N → V, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  classical
  let e : V →ₗ[k] (Fin N → k) := LinearMap.pi f
  have he : Function.Surjective e := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨g, hg0, hg⟩ :=
      (LinearMap.range e).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    apply hg0
    have hsum : ∑ i, g (fun j => if i = j then 1 else 0) • f i = 0 := by
      ext v
      have hv := hg (LinearMap.mem_range_self e v)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hv
      simpa [e, mul_comm] using hv
    have hzero := (Fintype.linearIndependent_iff.1 hf) _ hsum
    apply LinearMap.ext
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [hzero]
  refine ⟨fun j => (he (fun i => if i = j then 1 else 0)).choose, fun i j => ?_⟩
  have := congrFun (he (fun i => if i = j then 1 else 0)).choose_spec i
  simpa [e] using this

/-- In characteristic zero, a finite-dimensional commutative Hopf algebra has no nonzero
point derivation at the counit.

Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier), checked against source. -/
private theorem pointDerivation_eq_zero [CharZero k] [Module.Finite k H] (d : H →ₗ[k] k)
    (hd : ∀ a b : H, d (a * b) = counit (R := k) a * d b + d a * counit (R := k) b) :
    d = 0 := by
  classical
  by_contra hne
  set φ : ℕ → Module.Dual k H := fun n => ((toConv d) ^ n).ofConv with hφ
  have hφ0 : ∀ a, φ 0 a = counit (R := k) a := fun a => by simp [hφ]
  have hφ1 : φ 1 = d := by simp [hφ]
  have hL : ∀ n a b, φ n (a * b) = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : k) * (φ j a * φ (n - j) b) := convPow_apply_mul d hd
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [mul_one, Bialgebra.counit_one, one_mul] at h
    have h2 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  have hex : ∃ n, ¬ LinearIndependent k (fun i : Fin (n + 1) => φ i) := by
    refine ⟨Module.finrank k (Module.Dual k H), fun h => ?_⟩
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨N, hNdep, hNmin⟩ : ∃ N, ¬ LinearIndependent k (fun i : Fin (N + 1) => φ i) ∧
      ∀ m < N, LinearIndependent k (fun i : Fin (m + 1) => φ i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm)⟩
  have hli : LinearIndependent k (fun i : Fin N => φ i) := by
    cases N with
    | zero => exact linearIndependent_empty_type
    | succ M => exact hNmin M (Nat.lt_succ_self M)
  have hsnoc : (fun i : Fin (N + 1) => φ i) = Fin.snoc (fun i : Fin N => φ i) (φ N) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [hsnoc, linearIndependent_finSnoc] at hNdep
  have hspan : φ N ∈ Submodule.span k (Set.range (fun i : Fin N => φ i)) := by
    by_contra h
    exact hNdep ⟨hli, h⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hspan
  obtain ⟨v, hv⟩ := exists_dual_family _ hli
  have hval : ∀ (j : ℕ) (hj : j < N) (i : Fin N),
      φ j (v i) = if j = (i : ℕ) then 1 else 0 := by
    intro j hj i
    have := hv ⟨j, hj⟩ i
    simp only at this
    rw [this]
    simp [Fin.ext_iff]
  cases N with
  | zero =>
    have h1 := LinearMap.congr_fun hc 1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply] at h1
    rw [hφ0, Bialgebra.counit_one] at h1
    exact zero_ne_one h1
  | succ M =>
    cases M with
    | zero =>
      apply hne
      have hc1 : φ 1 = c 0 • φ 0 := by
        rw [← hc]
        simp
      have hc0 : c 0 = 0 := by
        have h1 := LinearMap.congr_fun hc1 1
        rw [hφ1, hd1, LinearMap.smul_apply, hφ0, Bialgebra.counit_one, smul_eq_mul,
          mul_one] at h1
        exact h1.symm
      rw [← hφ1, hc1, hc0, zero_smul]
    | succ L =>
      -- `x` is dual to the first power and `y` to the top power `L + 1`.
      set x := v 1 with hx
      set y := v (Fin.last (L + 1)) with hy
      have hxv : ∀ j < L + 2, φ j x = if j = 1 then 1 else 0 := by
        intro j hj
        rw [hx, hval j hj]
        simp [Fin.val_one]
      have hyv : ∀ j < L + 2, φ j y = if j = L + 1 then 1 else 0 := by
        intro j hj
        rw [hy, hval j hj]
        simp
      -- First evaluation, through the Leibniz rule.
      have hA : φ (L + 2) (x * y) = ((L + 2 : ℕ) : k) := by
        rw [hL, Finset.sum_eq_single 1]
        · rw [hxv 1 (by omega), hyv (L + 2 - 1) (by omega), Nat.choose_one_right]
          simp only [if_true, show L + 2 - 1 = L + 1 by omega, mul_one]
        · intro j hj hj1
          rw [Finset.mem_range] at hj
          rcases Nat.lt_or_ge j (L + 2) with hjl | hjl
          · rw [hxv j hjl, if_neg hj1, zero_mul, mul_zero]
          · rw [show j = L + 2 by omega, Nat.sub_self, hyv 0 (by omega)]
            simp
        · intro h1
          exact absurd (Finset.mem_range.2 (by omega)) h1
      -- Second evaluation, through the linear dependence.
      have hB : φ (L + 2) (x * y) = 0 := by
        rw [← hc, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [LinearMap.smul_apply, hL]
        refine (smul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun j hj => ?_)))
        have hi := i.isLt
        rw [Finset.mem_range] at hj
        by_cases hj1 : j = 1
        · subst hj1
          rw [hyv ((i : ℕ) - 1) (by omega), if_neg (by omega), mul_zero, mul_zero]
        · rw [hxv j (by omega), if_neg hj1, zero_mul, mul_zero]
      have hcast : ((L + 2 : ℕ) : k) = 0 := hA.symm.trans hB
      exact (Nat.cast_ne_zero.2 (by omega : L + 2 ≠ 0)) hcast

/-! ### Untwisting a derivation by the antipode -/

variable {M : Type*} [AddCommGroup M] [Module H M] [Module k M] [IsScalarTower k H M]

/-- The bilinear map `x ⊗ y ↦ S x • D y`. -/
private def untwistBilin (D : Derivation k H M) : H →ₗ[k] H →ₗ[k] M :=
  LinearMap.mk₂ k (fun x y => HopfAlgebra.antipode k x • D y)
    (fun x x' y => by rw [map_add, add_smul])
    (fun c x y => by rw [map_smul, smul_assoc])
    (fun x y y' => by rw [map_add, smul_add])
    (fun c x y => by rw [D.map_smul, smul_comm])

/-- The untwist `b ↦ ∑ S b₍₁₎ • D b₍₂₎` of a derivation, a point derivation at the
counit. -/
private def untwist (D : Derivation k H M) : H →ₗ[k] M :=
  TensorProduct.lift (untwistBilin D) ∘ₗ comul

private theorem untwist_apply_repr (D : Derivation k H M) {a : H} {ι : Type*}
    (𝓡 : Coalgebra.Repr k a ι) :
    untwist D a = ∑ i ∈ 𝓡.index, HopfAlgebra.antipode k (𝓡.left i) • D (𝓡.right i) := by
  simp [untwist, ← 𝓡.eq, untwistBilin]

/-- The untwist of a derivation satisfies the Leibniz rule of a point derivation at the
counit. -/
private theorem untwist_mul (D : Derivation k H M) (a b : H) :
    untwist D (a * b) =
      counit (R := k) a • untwist D b + counit (R := k) b • untwist D a := by
  classical
  rw [untwist_apply_repr D ((ℛ k a).mul (ℛ k b))]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product, HopfAlgebra.antipode_mul_distrib, Derivation.leibniz, smul_add,
    Finset.sum_add_distrib]
  have ha : counit (R := k) a • untwist D b = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      (HopfAlgebra.antipode k ((ℛ k a).left i) * HopfAlgebra.antipode k ((ℛ k b).left j)) •
        ((ℛ k a).right i • D ((ℛ k b).right j)) := by
    rw [← algebraMap_smul H (counit (R := k) a) (untwist D b),
      ← HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ k a),
      Finset.sum_smul, untwist_apply_repr D (ℛ k b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hb : counit (R := k) b • untwist D a = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      (HopfAlgebra.antipode k ((ℛ k a).left i) * HopfAlgebra.antipode k ((ℛ k b).left j)) •
        ((ℛ k b).right j • D ((ℛ k a).right i)) := by
    rw [← algebraMap_smul H (counit (R := k) b) (untwist D a),
      ← HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ k b),
      untwist_apply_repr D (ℛ k a), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [ha, hb]

/-- Coassociativity recovers a derivation from its untwist. -/
private theorem sum_smul_untwist (D : Derivation k H M) (a : H) :
    ∑ i ∈ (ℛ k a).index, (ℛ k a).left i • untwist D ((ℛ k a).right i) = D a := by
  let T : H ⊗[k] (H ⊗[k] H) →ₗ[k] M :=
    TensorProduct.lift (Algebra.lsmul k k M).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.mul' k H ∘ₗ LinearMap.lTensor H (HopfAlgebra.antipode k))
        D.toLinearMap ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
  have hT : ∀ x y z : H, T (x ⊗ₜ (y ⊗ₜ z)) = (x * HopfAlgebra.antipode k y) • D z := by
    intro x y z
    simp [T, Algebra.lsmul_coe, mul_smul]
  have hc := congrArg T (Coalgebra.sum_tmul_tmul_eq (ℛ k a)
    (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))
  simp only [map_sum, hT] at hc
  have hD := congrArg D.toLinearMap (Coalgebra.sum_counit_smul (ℛ k a))
  rw [map_sum] at hD
  simp only [map_smul, Derivation.coeFn_coe] at hD
  calc ∑ i ∈ (ℛ k a).index, (ℛ k a).left i • untwist D ((ℛ k a).right i)
      = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
          ((ℛ k a).left i * HopfAlgebra.antipode k ((ℛ k ((ℛ k a).right i)).left j)) •
            D ((ℛ k ((ℛ k a).right i)).right j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [untwist_apply_repr D (ℛ k _), Finset.smul_sum]
        simp only [smul_smul]
    _ = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
          ((ℛ k ((ℛ k a).left i)).left j *
            HopfAlgebra.antipode k ((ℛ k ((ℛ k a).left i)).right j)) • D ((ℛ k a).right i) :=
        hc.symm
    _ = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) • D ((ℛ k a).right i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit,
          algebraMap_smul]
    _ = D a := hD

/-- **Cartier.** In characteristic zero, a finite-dimensional commutative Hopf algebra is
formally unramified.

Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier), checked against source. -/
private theorem formallyUnramified_of_finite_of_charZero [CharZero k] [Module.Finite k H] :
    Algebra.FormallyUnramified k H := by
  constructor
  have hu : untwist (KaehlerDifferential.D k H) = 0 := by
    ext b
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
    have h0 := pointDerivation_eq_zero (f ∘ₗ untwist (KaehlerDifferential.D k H))
      (fun a b => by
        simp only [LinearMap.comp_apply, untwist_mul, map_add, map_smul, smul_eq_mul]
        ring)
    simpa using LinearMap.congr_fun h0 b
  have hD : ∀ a, KaehlerDifferential.D k H a = 0 := fun a => by
    rw [← sum_smul_untwist (KaehlerDifferential.D k H) a]
    simp [hu]
  have htop := KaehlerDifferential.span_range_derivation k H
  have hbot : Submodule.span H (Set.range (KaehlerDifferential.D k H)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, rfl⟩
    exact hD a
  refine subsingleton_of_forall_eq 0 fun ω => ?_
  have hω : ω ∈ (⊤ : Submodule H Ω[H⁄k]) := trivial
  rw [← htop, hbot] at hω
  exact (Submodule.mem_bot H).1 hω

/-- **Cartier.** In characteristic zero, a finite-dimensional commutative Hopf algebra is
reduced.

Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier), checked against source. -/
theorem isReduced_of_finite_of_charZero [CharZero k] [Module.Finite k H] : IsReduced H := by
  haveI := formallyUnramified_of_finite_of_charZero (k := k) (H := H)
  exact Algebra.FormallyUnramified.isReduced_of_field (K := k) (A := H)

/-- In characteristic zero, a finite-dimensional commutative Hopf algebra is étale.

Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier), checked against source. -/
theorem etale_of_finite_of_charZero [CharZero k] [Module.Finite k H] : Algebra.Etale k H := by
  haveI := formallyUnramified_of_finite_of_charZero (k := k) (H := H)
  haveI : Algebra.FormallyEtale k H :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field (K := k) (A := H)
  haveI : Algebra.FinitePresentation k H :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact {}

end HodgeLean.Foundations.Library.Algebra.HopfCartier

#print axioms HodgeLean.Foundations.Library.Algebra.HopfCartier.pointDerivation_eq_zero
#print axioms HodgeLean.Foundations.Library.Algebra.HopfCartier.formallyUnramified_of_finite_of_charZero
#print axioms HodgeLean.Foundations.Library.Algebra.HopfCartier.isReduced_of_finite_of_charZero
#print axioms HodgeLean.Foundations.Library.Algebra.HopfCartier.etale_of_finite_of_charZero
