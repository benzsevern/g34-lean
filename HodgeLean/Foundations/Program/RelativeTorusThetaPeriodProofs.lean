module

public import HodgeLean.Foundations.Program.RelativeTorusThetaDefs
import HodgeLean.Foundations.Program.RelativeTorusThetaMarkingCoordinates

@[expose] public section

noncomputable section

open Manifold Filter
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

namespace RelativeTorusThetaPeriod

private theorem alternating_skew {M : Type*} [AddCommGroup M]
    (Q : LinearMap.BilinForm ℤ M) (hAlt : ∀ x, Q x x = 0) (x y : M) :
    Q y x = -Q x y := by
  have h := hAlt (x + y)
  simp only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] at h
  omega

private theorem least_pairing_divides {M : Type*} [AddCommGroup M]
    (Q : LinearMap.BilinForm ℤ M) {e f : M} {a : ℕ}
    (ha : 0 < a) (hef : Q e f = a)
    (hmin : ∀ x y : M, 0 < Q x y → (a : ℤ) ≤ Q x y) (x : M) :
    (a : ℤ) ∣ Q e x ∧ (a : ℤ) ∣ Q x f := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have zero_remainder (z : ℤ) (hz : ∃ u v, Q u v = z % (a : ℤ)) :
      (a : ℤ) ∣ z := by
    obtain ⟨u, v, huv⟩ := hz
    have h0 := Int.emod_nonneg z (ne_of_gt ha')
    have hlt := Int.emod_lt_of_pos z ha'
    have h : z % (a : ℤ) = 0 := by
      by_contra hn
      have h := hmin u v (by omega)
      omega
    exact Int.dvd_of_emod_eq_zero h
  constructor
  · apply zero_remainder
    refine ⟨e, x - (Q e x / (a : ℤ)) • f, ?_⟩
    simp only [map_sub, map_smul, smul_eq_mul, hef]
    rw [Int.emod_def]
    ring
  · apply zero_remainder
    refine ⟨x - (Q x f / (a : ℤ)) • e, f, ?_⟩
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hef]
    rw [Int.emod_def]
    ring

private def pairSum {M : Type*} [AddCommGroup M] (e f : M) (K : Submodule ℤ M) :
    (ℤ × ℤ) × K →ₗ[ℤ] M where
  toFun p := p.1.1 • e + p.1.2 • f + p.2.val
  map_add' p q := by
    change (p.1.1 + q.1.1) • e + (p.1.2 + q.1.2) • f + (p.2.val + q.2.val) = _
    simp only [add_smul]
    abel
  map_smul' c p := by
    change (c * p.1.1) • e + (c * p.1.2) • f + c • p.2.val = _
    simp only [mul_smul, smul_add, RingHom.id_apply]

set_option maxHeartbeats 400000 in
theorem integral_polarization_marking_aux
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (Q : LinearMap.BilinForm ℤ Λ)
    (hAlt : ∀ x, Q x x = 0)
    (hNondeg : ∀ x, (∀ y, Q x y = 0) → x = 0)
    (g : ℕ) (hg : Module.finrank ℤ Λ = 2 * g) :
    ∃ (d : Fin g → ℕ) (marking : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] Λ),
      (∀ i, 0 < d i) ∧ ∀ m n m' n',
        Q (marking (m, n)) (marking (m', n')) =
          ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i) := by
  classical
  induction g generalizing Λ with
  | zero =>
    haveI : Subsingleton Λ := (Module.finrank_eq_zero_iff_of_free ℤ Λ).mp (by simpa using hg)
    let zeroMap : ((Fin 0 → ℤ) × (Fin 0 → ℤ)) →ₗ[ℤ] Λ := 0
    refine ⟨Fin.elim0, LinearEquiv.ofBijective zeroMap
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩,
      (fun i ↦ Fin.elim0 i), ?_⟩
    intro m n m' n'
    have hzero : ∀ x y : Λ, Q x y = 0 := by
      intro x y
      rw [show x = y from Subsingleton.elim _ _, hAlt]
    simp only [hzero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ g ih =>
    let b := Module.finBasis ℤ Λ
    let j : Fin (Module.finrank ℤ Λ) := ⟨0, by omega⟩
    have hb : b j ≠ 0 := b.ne_zero j
    have hpair : ∃ x y, 0 < Q x y := by
      by_contra hn
      apply hb
      apply hNondeg
      intro y
      have h₁ : Q (b j) y ≤ 0 := le_of_not_gt fun h ↦ hn ⟨_, _, h⟩
      have h₂ : Q y (b j) ≤ 0 := le_of_not_gt fun h ↦ hn ⟨_, _, h⟩
      rw [alternating_skew Q hAlt (b j) y] at h₂
      omega
    let Attained (a : ℕ) := 0 < a ∧ ∃ e f, Q e f = (a : ℤ)
    have hex : ∃ a, Attained a := by
      obtain ⟨x, y, hxy⟩ := hpair
      refine ⟨(Q x y).toNat, ?_, x, y, (Int.toNat_of_nonneg hxy.le).symm⟩
      omega
    let a := Nat.find hex
    obtain ⟨ha, e, f, hef⟩ : Attained a := Nat.find_spec hex
    have hmin (x y : Λ) (hxy : 0 < Q x y) : (a : ℤ) ≤ Q x y := by
      have h : a ≤ (Q x y).toNat := Nat.find_min' hex
        ⟨by omega, x, y, (Int.toNat_of_nonneg hxy.le).symm⟩
      omega
    have hza : (a : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
    let K : Submodule ℤ Λ := LinearMap.ker (Q e) ⊓ LinearMap.ker (Q f)
    have hk₁ (z : K) : Q e z.val = 0 := z.property.1
    have hk₂ (z : K) : Q z.val f = 0 :=
      neg_eq_zero.mp ((alternating_skew Q hAlt z.val f).symm.trans z.property.2)
    have hfe : Q f e = -(a : ℤ) := by rw [alternating_skew Q hAlt e f, hef]
    let S := pairSum e f K
    have eval₁ (p : (ℤ × ℤ) × K) : Q (S p) f = p.1.1 * a := by
      change Q (p.1.1 • e + p.1.2 • f + p.2.val) f = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hAlt, hef, hk₂, mul_zero, add_zero]
    have eval₂ (p : (ℤ × ℤ) × K) : Q e (S p) = p.1.2 * a := by
      change Q e (p.1.1 • e + p.1.2 • f + p.2.val) = _
      simp only [map_add, map_smul, smul_eq_mul, hAlt, hef, hk₁, mul_zero, zero_add, add_zero]
    have hsurj : Function.Surjective S := by
      intro x
      obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := least_pairing_divides Q ha hef hmin x
      let z := x - (m • e + n • f)
      have h₁ : Q e z = 0 := by
        simp only [z, map_sub, map_add, map_smul, smul_eq_mul, hAlt, hef, hm, hn,
          mul_zero, zero_add]
        ring
      have h₂ : Q f z = 0 := by
        rw [alternating_skew Q hAlt z f]
        simp only [z, map_sub, map_add, map_smul, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hAlt, hef, hm,
          mul_zero, add_zero]
        ring
      refine ⟨((m, n), ⟨z, h₁, h₂⟩), ?_⟩
      change m • e + n • f + (x - (m • e + n • f)) = x
      abel
    have hinj : Function.Injective S := by
      intro p q hpq
      have hm : p.1.1 = q.1.1 := mul_right_cancel₀ hza
        ((eval₁ p).symm.trans ((congrArg (fun x ↦ Q x f) hpq).trans (eval₁ q)))
      have hn : p.1.2 = q.1.2 := mul_right_cancel₀ hza
        ((eval₂ p).symm.trans ((congrArg (Q e) hpq).trans (eval₂ q)))
      apply Prod.ext (Prod.ext hm hn)
      apply Subtype.ext
      change p.1.1 • e + p.1.2 • f + p.2.val = q.1.1 • e + q.1.2 • f + q.2.val at hpq
      rw [hm, hn] at hpq
      exact add_left_cancel hpq
    let split := LinearEquiv.ofBijective S ⟨hinj, hsurj⟩
    have hdim := split.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hdim
    have hK : Module.finrank ℤ K = 2 * g := by omega
    have hRad (z : K) (hz : ∀ w : K, (Q.restrict K) z w = 0) : z = 0 := by
      apply Subtype.ext
      apply hNondeg
      intro x
      obtain ⟨p, rfl⟩ := hsurj x
      change Q z.val (p.1.1 • e + p.1.2 • f + p.2.val) = 0
      have hez : Q z.val e = 0 := by rw [alternating_skew Q hAlt e z.val, hk₁, neg_zero]
      have hzp : Q z.val p.2.val = 0 := hz p.2
      simp only [map_add, map_smul, smul_eq_mul, hez, hk₂, hzp, mul_zero, add_zero]
    obtain ⟨d, r, hd, hr⟩ := ih K (Q.restrict K) (fun z ↦ hAlt z.val) hRad hK
    let headTail : (Fin (g + 1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin g → ℤ) :=
      { toFun := fun v ↦ (v 0, Fin.tail v)
        invFun := fun v ↦ Fin.cons v.1 v.2
        left_inv := Fin.cons_self_tail
        right_inv := fun v ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let regroup : ((ℤ × (Fin g → ℤ)) × (ℤ × (Fin g → ℤ))) ≃ₗ[ℤ]
        ((ℤ × ℤ) × ((Fin g → ℤ) × (Fin g → ℤ))) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let marking := (headTail.prodCongr headTail).trans
      (regroup.trans (((LinearEquiv.refl ℤ (ℤ × ℤ)).prodCongr r).trans split))
    refine ⟨Fin.cons a d, marking, Fin.cases ha hd, ?_⟩
    intro m n m' n'
    let z := r (Fin.tail m, Fin.tail n)
    let w := r (Fin.tail m', Fin.tail n')
    change Q (m 0 • e + n 0 • f + z.val) (m' 0 • e + n' 0 • f + w.val) = _
    have hez : Q z.val e = 0 := by rw [alternating_skew Q hAlt e z.val, hk₁, neg_zero]
    have hfw : Q f w.val = 0 := w.property.2
    have hzw : Q z.val w.val =
        ∑ i, (d i : ℤ) * (Fin.tail m i * Fin.tail n' i - Fin.tail n i * Fin.tail m' i) :=
      hr _ _ _ _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hAlt, hef, hfe, hk₁, hk₂, hez, hfw, hzw,
      mul_zero, zero_add, add_zero]
    congr 1
    ring

set_option maxHeartbeats 400000 in
private theorem normalize_marked_fibre {g : ℕ} {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (Q : LinearMap.BilinForm ℤ Λ)
    (hw : b2_IsWeightOne Λ F) (hq : b2_IsRiemannForm Λ F Q)
    (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (mark : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] Λ)
    (hpair : ∀ m n m' n', Q (mark (m, n)) (mark (m', n')) =
      ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i)) :
    ∃ (coord : ((ℂ ⊗[ℤ] Λ) ⧸ F) ≃ₗ[ℂ] (Fin g → ℂ))
      (Ω : Matrix (Fin g) (Fin g) ℂ),
      (∀ i j, Ω i j = Ω j i) ∧
      (∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j) ∧
      ∀ m n i, coord (b2_latticeMap Λ F (mark (m, n))) i =
        (d i : ℂ) * (m i : ℂ) + ∑ j, Ω i j * (n j : ℂ) := by
  classical
  obtain ⟨S, hS, hconj, hQ⟩ :=
    RelativeTorusThetaMarkingCoordinates.theta_marking_coordinates d Q mark hpair
  let p := F.mkQ
  let W := Fin g → ℂ
  let D : W ≃ₗ[ℂ] W :=
    { toFun := fun x i ↦ (d i : ℂ) * x i
      invFun := fun x i ↦ x i / (d i : ℂ)
      left_inv := fun x ↦ funext fun i ↦ by
        have h : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
        field_simp [h]
      right_inv := fun x ↦ funext fun i ↦ by
        have h : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
        exact mul_div_cancel₀ _ h
      map_add' := fun x y ↦ funext fun i ↦ mul_add _ _ _
      map_smul' := fun z x ↦ funext fun i ↦ by
        change (d i : ℂ) * (z * x i) = z * ((d i : ℂ) * x i)
        ring }
  let A := p ∘ₗ S.toLinearMap ∘ₗ LinearMap.inl ℂ W W
  let B := p ∘ₗ S.toLinearMap ∘ₗ LinearMap.inr ℂ W W
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change p (S (x, 0)) = 0 at hx
    have hxF : S (x, 0) ∈ F := (Submodule.Quotient.mk_eq_zero F).mp hx
    by_contra hn
    have hSx : S (x, 0) ≠ 0 := fun h ↦
      hn (congrArg Prod.fst (S.injective (h.trans (map_zero S).symm)))
    have hh := hq.positive _ hxF hSx
    rw [hconj, hQ] at hh
    simp only [Pi.zero_apply, map_zero, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero,
      Complex.zero_re] at hh
    exact (lt_irrefl 0 hh)
  have hdim : Module.finrank ℂ W = Module.finrank ℂ ((ℂ ⊗[ℤ] Λ) ⧸ F) := by
    have hn := b2_two_mul_finrank F hw
    simp only [← mark.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun] at hn
    rw [show Module.finrank ℂ W = g from Module.finrank_fin_fun ℂ]
    omega
  let coord := (LinearMap.linearEquivOfInjective A hA hdim).symm.trans D
  let M := coord.toLinearMap ∘ₗ B
  let Ω : Matrix (Fin g) (Fin g) ℂ := fun i j ↦ M (Pi.single j 1) i
  have hAcoord (x : W) : coord (A x) = D x := by
    change D ((LinearMap.linearEquivOfInjective A hA hdim).symm
      ((LinearMap.linearEquivOfInjective A hA hdim) x)) = D x
    rw [LinearEquiv.symm_apply_apply]
  have hM (y : W) (i : Fin g) : M y i = ∑ j, Ω i j * y j := by
    have hy : (∑ j, y j • Pi.single j (1 : ℂ)) = y := by
      funext j
      simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite, smul_eq_mul]
    calc
      M y i = M (∑ j, y j • Pi.single j (1 : ℂ)) i :=
        congrArg (fun v : W ↦ M v i) hy.symm
      _ = _ := by
        rw [map_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul]
        exact mul_comm (y j) (Ω i j)
  have hsplit (x y : W) : coord (p (S (x, y))) = D x + M y := by
    have hxy : (x, y) = (x, 0) + (0, y) := by simp
    rw [hxy, map_add, map_add, map_add]
    exact congrArg (· + M y) (hAcoord x)
  let graph (y : W) := S (D.symm (-(M y)), y)
  have hgF (y : W) : graph y ∈ F := by
    apply (Submodule.Quotient.mk_eq_zero F).mp
    apply coord.injective
    change coord (p (S (D.symm (-(M y)), y))) = coord 0
    rw [map_zero, hsplit, LinearEquiv.apply_symm_apply, neg_add_cancel]
  have hgD (y : W) (i : Fin g) : (d i : ℂ) * D.symm (-(M y)) i = -(M y i) :=
    congrFun (D.apply_symm_apply (-(M y))) i
  have hsym : ∀ i j, Ω i j = Ω j i := by
    intro i j
    let u : W := Pi.single i 1
    let v : W := Pi.single j 1
    have hh := hq.isotropic _ (hgF u) _ (hgF v)
    change Q.baseChange ℂ (S (D.symm (-(M u)), u)) (S (D.symm (-(M v)), v)) = 0 at hh
    rw [hQ, Finset.sum_sub_distrib] at hh
    have hu : (∑ k, (d k : ℂ) * D.symm (-(M u)) k * v k) = -Ω j i := by
      simp only [hgD, v, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rfl
    have hv : (∑ k, u k * ((d k : ℂ) * D.symm (-(M v)) k)) = -Ω i j := by
      simp only [hgD, u, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rfl
    rw [hu, hv] at hh
    linear_combination hh
  have hpos (x : Fin g → ℝ) (hx : x ≠ 0) :
      0 < ∑ i, ∑ j, x i * (Ω i j).im * x j := by
    let y : W := fun i ↦ (x i : ℂ)
    have hy : graph y ≠ 0 := by
      intro hz
      have he := congrArg Prod.snd (S.injective (hz.trans (map_zero S).symm))
      apply hx
      funext i
      exact congrArg Complex.re (congrFun he i)
    have hp := hq.positive _ (hgF y) hy
    have hd' (i : Fin g) : (d i : ℂ) * starRingEnd ℂ (D.symm (-(M y)) i) =
        -starRingEnd ℂ (M y i) := by
      simpa only [map_mul, map_neg, map_natCast] using congrArg (starRingEnd ℂ) (hgD y i)
    rw [hconj, hQ] at hp
    simp only [hgD, hd', Finset.mul_sum, Complex.re_sum] at hp
    have hi (i : Fin g) :
        (Complex.I * (-(M y i) * starRingEnd ℂ (y i) -
          y i * -starRingEnd ℂ (M y i))).re =
          2 * ∑ j, x i * (Ω i j).im * x j := by
      have hm : (M y i).im = ∑ j, (Ω i j).im * x j := by
        rw [hM, Complex.im_sum]
        simp only [y, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      have he : (Complex.I * (-(M y i) * starRingEnd ℂ (y i) -
          y i * -starRingEnd ℂ (M y i))).re = 2 * (x i * (M y i).im) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
          y, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [he, hm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    simp only [hi, ← Finset.mul_sum] at hp
    linarith
  refine ⟨coord, Ω, hsym, hpos, fun m n i ↦ ?_⟩
  have hmark : b2_incl Λ (mark (m, n)) = S (fun j ↦ (m j : ℂ), fun j ↦ (n j : ℂ)) := by
    rw [hS]
    let J := (b2_incl Λ) ∘ₗ mark.toLinearMap
    let Aℤ := J ∘ₗ LinearMap.inl ℤ (Fin g → ℤ) (Fin g → ℤ)
    let Cℤ := J ∘ₗ LinearMap.inr ℤ (Fin g → ℤ) (Fin g → ℤ)
    have expand (K : (Fin g → ℤ) →ₗ[ℤ] (ℂ ⊗[ℤ] Λ)) (v : Fin g → ℤ) :
        K v = ∑ j, (v j : ℂ) • K (Pi.single j 1) := by
      have hv : v = ∑ j, v j • Pi.single j (1 : ℤ) := by
        funext j
        simp [Pi.single_apply, Finset.sum_ite_eq, mul_ite]
      calc
        K v = K (∑ j, v j • Pi.single j (1 : ℤ)) := congrArg K hv
        _ = _ := by simp only [map_sum, map_smul, Int.cast_smul_eq_zsmul]
    change J (m, n) = _
    rw [show (m, n) = (m, 0) + (0, n) by simp, map_add J]
    change Aℤ m + Cℤ n = _
    rw [expand Aℤ m, expand Cℤ n]
    rfl
  change coord (p (b2_incl Λ (mark (m, n)))) i = _
  rw [hmark, hsplit, Pi.add_apply, hM]
  rfl

set_option maxHeartbeats 400000 in
private theorem marked_period_holomorphic
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) (hT : b2_IsPolarizedTorusFamily E L F Q)
    (U : TopologicalSpace.Opens B) (hU : IsSimplyConnected (U : Set B))
    (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (mark : ∀ b : U, ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L.fiber b)
    (hflat : ∀ (b₁ b₂ : U) v,
      L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (mark b₁ v) = mark b₂ v)
    (coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ))
    (Ω : U → Matrix (Fin g) (Fin g) ℂ)
    (hper : ∀ b : U, ∀ m n i, coord b (b2_latticeMap (L.fiber b) (F b) (mark b (m, n))) i =
      (d i : ℂ) * (m i : ℂ) + ∑ j, Ω b i j * (n j : ℂ)) :
    ∀ i j, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ Ω b i j) := by
  classical
  intro i j b
  obtain ⟨V, hV, hbV, hVo, r, s, hs, hspan⟩ := hT.holomorphic b
  let b₀ : V := ⟨b, hbV⟩
  let T₀ := L.flatTransport V hV b₀ b₀
  let U₀ := pathComponentIn ((U : Set B) ∩ V) (b : B)
  have hbU₀ : (b : B) ∈ U₀ := mem_pathComponentIn_self ⟨b.2, hbV⟩
  letI := ChartedSpace.locallyPathConnectedSpace E B
  have hU₀o : IsOpen U₀ := (U.isOpen.inter hVo).pathComponentIn _
  have hsub : U₀ ⊆ (U : Set B) ∩ V := fun _ h ↦ (show JoinedIn _ _ _ from h).mem.2
  let chart := chartAt E (b : B)
  let D := chart.target ∩ chart.symm ⁻¹' U₀
  have hDo : IsOpen D := chart.isOpen_inter_preimage_symm hU₀o
  let t := chart b
  have hbchart := mem_chart_source E (b : B)
  have ht : t ∈ D := ⟨chart.map_source hbchart, by
    change chart.symm (chart b) ∈ U₀
    rw [chart.left_inv hbchart]
    exact hbU₀⟩
  let κ := b2_coord (L.cFiber b)
  let n := Module.finrank ℂ (L.cFiber b)
  have hΛ : ∀ b' : U, Module.finrank ℤ (L.fiber b') = 2 * g := by
    intro b'
    simp only [← (mark b').finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]
    omega
  have hn : n = 2 * g := by
    change Module.finrank ℂ (ℂ ⊗[ℤ] L.fiber b) = 2 * g
    rw [Module.finrank_baseChange]
    exact hΛ b
  have hFdim : Module.finrank ℂ (F b) = g := by
    have h := Submodule.finrank_quotient_add_finrank (F b)
    rw [(coord b).finrank_eq, Module.finrank_fin_fun] at h
    exact by omega
  let G := (F b).map T₀.toLinearMap
  have hG : Module.finrank ℂ G = g := by
    rw [LinearEquiv.finrank_map_eq]
    exact hFdim
  let basis := Module.finBasisOfFinrankEq ℂ G hG
  have hcoef (k : Fin g) : ∃ u : Fin r → ℂ,
      ∑ a, u a • L.flatCoord V hV b₀ (s a) b = (basis k : L.cFiber b) := by
    have hGspan : Submodule.span ℂ (Set.range (fun a ↦ L.flatCoord V hV b₀ (s a) b)) = G := by
      have he : (fun a ↦ L.flatCoord V hV b₀ (s a) b) =
          T₀ ∘ (fun a ↦ s a b) := by
        funext a
        simp only [b2_LatticeLocalSystem.flatCoord, dite_eq_left hbV, Function.comp_apply, T₀, b₀]
      rw [he, Set.range_comp]
      change Submodule.span ℂ (T₀.toLinearMap '' Set.range (fun a ↦ s a b)) = G
      rw [← Submodule.map_span, hspan b hbV]
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [hGspan]
    exact (basis k).2
  choose u hu using hcoef
  let σ (k : Fin g) (x : E) : Fin n → ℂ :=
    ∑ a, u k a • κ (L.flatCoord V hV b₀ (s a) (chart.symm x))
  have hσ (k : Fin g) : ContDiffOn ℂ ω (σ k) D := by
    apply ContDiffOn.sum
    intro a _
    have hsubD : D ⊆ chart.target ∩ chart.symm ⁻¹' V := by
      intro x hx
      exact ⟨hx.1, (hsub hx.2).2⟩
    exact ((b2f_sigma_contDiffOn _ V (hs a) b).mono hsubD).const_smul _
  have hσt (k : Fin g) : σ k t = κ (basis k : L.cFiber b) := by
    rw [← hu k, map_sum]
    simp only [σ, t, chart.left_inv hbchart, map_smul]
  let W := Fin g → ℂ
  let a (b' : U) (k : Fin g) := mark b' (Pi.single k 1, 0)
  let c (b' : U) (k : Fin g) := mark b' (0, Pi.single k 1)
  let α (k : Fin g) := κ (T₀ (b2_incl _ (a b k)))
  let β (k : Fin g) := κ (T₀ (b2_incl _ (c b k)))
  let A : E → (W × W) →L[ℂ] (Fin n → ℂ) := fun x ↦
    (∑ k, ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ W W)).smulRight (σ k x)) +
      ∑ k, ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ W W)).smulRight (α k)
  have hA : ContDiffOn ℂ ω A D := by
    refine (ContDiffOn.sum fun k _ ↦ ?_).add contDiffOn_const
    exact ((ContinuousLinearMap.smulRightL ℂ (W × W) (Fin n → ℂ)
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ W W))).contDiff.comp_contDiffOn
      (hσ k))
  have hApp (x : E) (p : W × W) : A x p = (∑ k, p.1 k • σ k x) + ∑ k, p.2 k • α k := by
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hmarkV (b' : U) (hb' : (b' : B) ∈ U₀) (m n' : Fin g → ℤ) :
      (L.flatTransport V hV ⟨b', (hsub hb').2⟩ b₀).symm (T₀ (b2_incl _ (mark b (m, n')))) =
        b2_incl _ (mark b' (m, n')) := by
    have he (b'' : U) :
        (L.flatTransport U hU b'' b).symm (b2_incl _ (mark b (m, n'))) =
          b2_incl _ (mark b'' (m, n')) := by
      apply (L.flatTransport U hU b'' b).injective
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (b2_incl _) (hflat b'' b (m, n')).symm
    have path : JoinedIn ((U : Set B) ∩ V) (b : B) b' := hb'
    have hh := L.b2f_transfer_path U V hU hV b b₀ b.2 hbV b'.2 (hsub hb').2
      path.somePath path.somePath_mem (b2_incl _ (mark b (m, n')))
    change
      T₀ ((L.flatTransport U hU b b).symm (b2_incl _ (mark b (m, n')))) =
        L.flatTransport V hV ⟨b', (hsub hb').2⟩ b₀
          ((L.flatTransport U hU b' b).symm (b2_incl _ (mark b (m, n')))) at hh
    rw [he b, he b'] at hh
    apply (L.flatTransport V hV ⟨b', (hsub hb').2⟩ b₀).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hh
  have halpha (b' : U) (k l : Fin g) :
      coord b' (b2_latticeMap (L.fiber b') (F b') (a b' k)) l =
        if l = k then (d k : ℂ) else 0 := by
    rw [hper b' (Pi.single k 1) 0 l]
    by_cases h : l = k <;> simp [h, Pi.single_apply]
  let Φ (b' : U) (hb' : (b' : B) ∈ U₀) : (Fin n → ℂ) →ₗ[ℂ] W :=
    (coord b').toLinearMap ∘ₗ (F b').mkQ ∘ₗ
      (L.flatTransport V hV ⟨b', (hsub hb').2⟩ b₀).symm.toLinearMap ∘ₗ κ.symm.toLinearMap
  have hΦα (b' : U) (hb' : (b' : B) ∈ U₀) (k l : Fin g) :
      Φ b' hb' (α k) l = if l = k then (d k : ℂ) else 0 := by
    let T := L.flatTransport V hV ⟨b', (hsub hb').2⟩ b₀
    change coord b' ((F b').mkQ (T.symm (κ.symm (κ (T₀ (b2_incl _ (a b k))))))) l = _
    rw [LinearEquiv.symm_apply_apply, hmarkV b' hb' (Pi.single k 1) 0]
    exact halpha b' k l
  have hΦσ (b' : U) (hb' : (b' : B) ∈ U₀) (x : E)
      (hx : chart.symm x = b') (k : Fin g) : Φ b' hb' (σ k x) = 0 := by
    unfold σ
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [map_smul]
    have hm : s l b' ∈ F b' := by
      rw [← hspan b' (hsub hb').2]
      exact Submodule.subset_span ⟨l, rfl⟩
    have he : Φ b' hb' (κ (L.flatCoord V hV b₀ (s l) (chart.symm x))) = 0 := by
      rw [hx]
      have hzero : (F b').mkQ (s l b') = 0 :=
        (Submodule.Quotient.mk_eq_zero (F b')).mpr hm
      simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        b2_LatticeLocalSystem.flatCoord, dite_eq_left (hsub hb').2, hzero, map_zero]
    rw [he, smul_zero]
  have hΦA (b' : U) (hb' : (b' : B) ∈ U₀) (x : E)
      (hx : chart.symm x = b') (p : W × W) (l : Fin g) :
      Φ b' hb' (A x p) l = (d l : ℂ) * p.2 l := by
    let ev := (LinearMap.proj l).comp (Φ b' hb')
    change ev (A x p) = _
    rw [hApp, map_add, map_sum, map_sum]
    have hzero (k : Fin g) : ev (p.1 k • σ k x) = 0 := by
      rw [map_smul]
      change p.1 k * Φ b' hb' (σ k x) l = 0
      rw [hΦσ b' hb' x hx, Pi.zero_apply, mul_zero]
    have heval (k : Fin g) : ev (p.2 k • α k) = if l = k then p.2 k * (d k : ℂ) else 0 := by
      rw [map_smul]
      change p.2 k * Φ b' hb' (α k) l = _
      exact (congrArg (fun v : ℂ ↦ p.2 k * v) (hΦα b' hb' k l)).trans (by
        split_ifs <;> simp only [mul_zero])
    simp only [hzero, heval, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (p.2 l)]
  have hAt : (A t).IsInvertible := by
    have hI : Function.Injective (A t).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ h
      have hy : y = 0 := by
        funext l
        have h' := hΦA b hbU₀ t (chart.left_inv hbchart) (x, y) l
        change A t (x, y) = 0 at h
        rw [h, map_zero, Pi.zero_apply] at h'
        have hd' : (d l : ℂ) ≠ 0 := by exact_mod_cast (hd l).ne'
        exact (mul_eq_zero.mp h'.symm).resolve_left hd'
      have hx : x = 0 := by
        change A t (x, y) = 0 at h
        rw [hy, hApp] at h
        change (∑ k, x k • σ k t) + ∑ k, (0 : W) k • α k = 0 at h
        have hz' : (∑ k, (0 : W) k • α k) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          change (0 : ℂ) • α k = 0
          exact zero_smul ℂ (α k)
        rw [hz', add_zero] at h
        have h₁ := basis.linearIndependent.map' (κ.toLinearMap ∘ₗ Submodule.subtype _) (by
          exact LinearMap.ker_eq_bot.mpr (κ.injective.comp Subtype.val_injective))
        have hz : (∑ k, x k • (κ.toLinearMap ∘ₗ Submodule.subtype G) (basis k)) = 0 := by
          simpa only [hσt, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] using h
        exact funext (Fintype.linearIndependent_iff.mp h₁ x hz)
      rw [hx, hy]
      rfl
    have hd' : Module.finrank ℂ (W × W) = Module.finrank ℂ (Fin n → ℂ) := by
      simp only [W, Module.finrank_prod, Module.finrank_fin_fun]
      omega
    exact ⟨(LinearMap.linearEquivOfInjective (A t).toLinearMap hI hd').toContinuousLinearEquiv, rfl⟩
  let R (x : E) := (d i : ℂ) * ((A x).inverse (β j)).2 i
  have hAat := hA.contDiffAt (hDo.mem_nhds ht)
  have hR : ContDiffAt ℂ ω R t := by
    have hI := hAt.contDiffAt_map_inverse.comp t hAat
    have hv := hI.clm_apply contDiffAt_const (g := fun _ : E ↦ β j)
    exact contDiffAt_const.mul ((contDiff_apply ℂ (fun _ : Fin g ↦ ℂ) i).contDiffAt.comp t
      (contDiffAt_snd.comp t hv))
  have hchart : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun b' : U ↦ chart b') b :=
    ((contMDiffOn_chart (x := (b : B)) (I := 𝓘(ℂ, E))).contMDiffAt
      (chart.open_source.mem_nhds hbchart)).comp b contMDiff_subtype_val.contMDiffAt
  refine (hR.contMDiffAt.comp b hchart).congr_of_eventuallyEq ?_
  filter_upwards [hchart.continuousAt.eventually
      (hAat.continuousAt.eventually hAt.eventually_nhds),
    continuous_subtype_val.continuousAt.eventually (hU₀o.mem_nhds hbU₀),
    continuous_subtype_val.continuousAt.eventually (chart.open_source.mem_nhds hbchart)] with
    b' hInv hb' hsrc
  let x := chart b'
  let p := (A x).inverse (β j)
  have hΩ := hΦA b' hb' x (chart.left_inv hsrc) p i
  rw [hInv.self_apply_inverse] at hΩ
  have hβ : Φ b' hb' (β j) i = Ω b' i j := by
    let T := L.flatTransport V hV ⟨b', (hsub hb').2⟩ b₀
    change coord b' ((F b').mkQ (T.symm (κ.symm (κ (T₀ (b2_incl _ (c b j))))))) i = _
    rw [LinearEquiv.symm_apply_apply, hmarkV b' hb' 0 (Pi.single j 1)]
    exact (hper b' 0 (Pi.single j 1) i).trans (by
      simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite])
  exact hβ.symm.trans hΩ

theorem normalize_flat_polarization_marking_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    {g : ℕ} (U : TopologicalSpace.Opens B) (hU : IsSimplyConnected (U : Set B))
    (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (marking : ∀ b : U, ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L.fiber b)
    (hFlat : ∀ (b₁ b₂ : U) v,
      L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (marking b₁ v) =
        marking b₂ v)
    (hPair : ∀ (b : U) m n m' n',
      Q b (marking b (m, n)) (marking b (m', n')) =
        ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i)) :
    ∃ P : b2_NormalizedThetaPeriods (E := E) L F Q g U, P.marking = marking := by
  classical
  have hp (b : U) := normalize_marked_fibre (F b) (Q b) (hT.hodge b) (hT.polarized b)
    d hd (marking b) (hPair b)
  choose coord Ω hsym hpos hper using hp
  refine ⟨{
    degree := d
    degree_pos := hd
    omega := Ω
    omega_holomorphic := marked_period_holomorphic L F Q hT U hU d hd marking hFlat coord Ω hper
    symmetric := hsym
    positive := hpos
    coord := coord
    marking := marking
    periods := hper
    pairing := hPair }, rfl⟩

#print axioms integral_polarization_marking_aux
#print axioms normalize_flat_polarization_marking_aux

end RelativeTorusThetaPeriod

end HodgeLean.Foundations.Program
