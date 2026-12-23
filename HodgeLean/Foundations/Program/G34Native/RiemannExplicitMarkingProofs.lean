module

public import HodgeLean.Foundations.Program.G34Native.RiemannExplicitMarkingDefs
import HodgeLean.Foundations.Program.RiemannRochProofs.Part05Part2
public import HodgeLean.Foundations.Program.G34Native.RiemannPresentationReorderProofs

@[expose] public section

noncomputable section
open Manifold Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

private theorem slitBasisWithGaps
    (A : Set ℂ) (hA : A.Finite) (hne : A.Nonempty) (hi : Set.InjOn Complex.re A)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} o,
      (∀ a : A, ∃ ρ : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ρ ∧
        (∀ b ∈ A, b ≠ a → ‖w‖ < |b.re - (a : ℂ).re|) ∧
        (∀ z : ℂ, ‖z‖ < ρ → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path o y) (c : Path y y),
          (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
          (∀ t, (c t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ = γ a) ∧
      (∃ n : ℕ, ∃ e : Fin (n + 1) ≃ A, ∃ R L : ℝ,
        0 < R ∧ 2 * R < L ∧ (∀ z ∈ A, ‖z‖ ≤ R) ∧
        StrictMono (fun i ↦ (e i : ℂ).re) ∧
        ∃ x : {z : ℂ // z ∉ A}, ∃ k : Path o x, ∃ c : Path x x,
          (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
          (∀ t, (c t : ℂ) =
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)) ∧
          FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
            (List.ofFn (fun i ↦ γ (e i))).prod⁻¹) ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} o →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨ε, hε, hiso, γ₀, hgeom, _, hu⟩ :=
    RiemannRochTop_cut_loops_universal_property A hA hi o ho
  let γ := fun a ↦ (γ₀ a)⁻¹
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨p, q, α, δ, β, hα, hδ, hβ, hp, hq, heq⟩ := hgeom a
    obtain ⟨w, hw, hnorm, hdisk, y, k, c, hk, hc, hclass⟩ :=
      RiemannRochTop_cut_inverse_positive_circle A hA a a.property (ε a) (hε a)
        (hiso a) α δ β hα hδ hβ hp hq
    have hgap : ∀ b ∈ A, b ≠ a → ‖w‖ < |b.re - (a : ℂ).re| := by
      intro b hb hne
      exact hnorm.trans_le (le_of_not_gt fun h ↦ hne (hiso a b hb h))
    exact ⟨ε a, w, hw, hnorm, hgap, hdisk, y, k, c, hk, hc, hclass.trans (congrArg Inv.inv heq)⟩
  · obtain ⟨n, e, R, L, hR, hRL, hbound, he, x, k, c, hk, hc, hclass⟩ :=
      RiemannRochTop_cut_family_outer_relation A hA hne hi ε hε hiso o ho γ₀ hgeom
    refine ⟨n, e, R, L, hR, hRL, hbound, he, x, k, c, hk, hc, ?_⟩
    rw [List.prod_inv_reverse, List.map_ofFn]
    simpa only [γ, Function.comp_def, inv_inv] using hclass
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G (fun a ↦ (v a)⁻¹)
    refine ⟨φ, ?_, ?_⟩
    · intro a
      simp only [γ, map_inv, hφ, inv_inv]
    · intro ψ hψ
      apply huniq ψ
      intro a
      have h := congrArg Inv.inv (hψ a)
      simpa only [γ, map_inv, inv_inv] using h

private theorem presentationPullback {r : ℕ} {Γ Δ : Type} [Group Γ] [Group Δ]
    (g : Γ ≃* Δ) (δ : Fin r → Δ) (hp : (List.ofFn δ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : Δ →* H, ∀ i, φ (δ i) = v i) :
    (List.ofFn (fun i ↦ g.symm (δ i))).prod = 1 ∧
    ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : Γ →* H, ∀ i, φ (g.symm (δ i)) = v i := by
  constructor
  · simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one] using
      congrArg g.symm hp
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H v hv
    refine ⟨φ.comp g.toMonoidHom, ?_, ?_⟩
    · intro i
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.apply_symm_apply] using hφ i
    · intro ψ hψ
      have heq : ψ.comp g.symm.toMonoidHom = φ := huniq _ hψ
      ext x
      have hx := congrArg (fun f : Δ →* H ↦ f (g x)) heq
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply] using hx

private theorem standardSlitPresentation {n : ℕ} (a : Fin (n + 1) → ℂ)
    (ha : StrictMono (fun i ↦ (a i).re)) (b' : Fin (n + 2) → OnePoint ℂ)
    (hb' : b' = Fin.cases OnePoint.infty (fun i ↦ (a i : OnePoint ℂ)))
    (o : ↥(Set.range b')ᶜ) (ho : (o : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) :
    ∃ (δ : Fin (n + 2) → FundamentalGroup ↥(Set.range b')ᶜ o)
      (W : ∀ i, PeripheralLasso (Set.range b') o (b' i)),
      (List.ofFn δ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin (n + 2) → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range b')ᶜ o →* H, ∀ i, φ (δ i) = v i) ∧
      (∀ i, FundamentalGroup.fromPath ⟦(W i).loop⟧ = δ i ∧
        ∀ t, ((W i).stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) ∧
      (∀ i : Fin (n + 1), ∃ u : ℂ, u ≠ 0 ∧
        (∀ j, j ≠ i → ‖u‖ < |(a j).re - (a i).re|) ∧
        ∀ t, ((W i.succ).circle t : OnePoint ℂ) =
          ((a i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * u :
            ℂ) : OnePoint ℂ)) ∧
      ∃ R : ℝ, 0 < R ∧ (∀ j, ‖a j‖ < R) ∧
        ∀ t, ((W 0).circle t : OnePoint ℂ) =
          ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) * (R : ℂ) :
            ℂ) : OnePoint ℂ) := by
  classical
  subst b'
  let B := Set.range (Fin.cases OnePoint.infty (fun i ↦ (a i : OnePoint ℂ)))
  let A := ((↑) : ℂ → OnePoint ℂ) ⁻¹' B
  have hA : A = Set.range a := by
    ext z
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact False.elim (OnePoint.coe_ne_infty z hi.symm)
      | succ i => exact ⟨i, OnePoint.coe_injective hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
  have hm : ∀ i, a i ∈ A := fun i ↦ hA.symm ▸ Set.mem_range_self i
  have ha' : Function.Injective a := fun _ _ h ↦ ha.injective (congrArg Complex.re h)
  let J : Fin (n + 1) ≃ A := Equiv.ofBijective (fun i ↦ ⟨a i, hm i⟩) ⟨
    (fun _ _ h ↦ ha' (congrArg Subtype.val h)), by
      intro z
      have hz : (z : ℂ) ∈ Set.range a := hA ▸ z.property
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, Subtype.ext hi⟩⟩
  have hJ : ∀ i, (J i : ℂ) = a i := fun _ ↦ rfl
  have hi : Set.InjOn Complex.re A := by
    rw [hA]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg a (ha.injective h)
  obtain ⟨E, hE⟩ := RiemannRochTop_affine_complement_homeomorph B ⟨0, rfl⟩
  let x : ↥Aᶜ := E.symm o
  have hEx : (o : OnePoint ℂ) = ((x : ℂ) : OnePoint ℂ) := by
    rw [← hE x]
    exact congrArg Subtype.val (E.apply_symm_apply o).symm
  obtain ⟨z, hz, hslit⟩ := ho
  have hxz : (x : ℂ) = z := OnePoint.coe_injective (hEx.symm.trans hz)
  have hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im := by
    rw [hxz, hA]
    exact hslit
  obtain ⟨γ, hfinite, ⟨m, K, ρ, R, hρ, hρR, hbound, hK, y, k, d, hk, hd, hout⟩, hu⟩ :=
    slitBasisWithGaps A (hA.symm ▸ Set.finite_range a) ⟨a 0, hm 0⟩ hi x hx
  have hmn : m = n := by
    have hcard := Fintype.card_congr (K.trans J.symm)
    simp only [Fintype.card_fin] at hcard
    omega
  subst m
  have horder : StrictMono (K.trans J.symm) := by
    intro i j hij
    apply ha.lt_iff_lt.mp
    change (a (J.symm (K i))).re < (a (J.symm (K j))).re
    rw [← hJ (J.symm (K i)), ← hJ (J.symm (K j)), J.apply_symm_apply, J.apply_symm_apply]
    exact hK hij
  have hKJ : K = J := by
    apply Equiv.ext
    intro i
    have hp := congrFun horder.eq_id i
    exact (J.apply_symm_apply (K i)).symm.trans (congrArg J hp)
  subst K
  let f : Fin (n + 1) → FundamentalGroup ↥Aᶜ x := fun i ↦ γ (J i)
  have hfree (H : Type) [Group H] (v : Fin (n + 1) → H) :
      ∃! φ : FundamentalGroup ↥Aᶜ x →* H, ∀ i, φ (f i) = v i := by
    obtain ⟨φ, hφ, huniq⟩ := hu H (v ∘ J.symm)
    refine ⟨φ, ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, J.symm_apply_apply] using hφ (J i)
    · intro ψ hψ
      apply huniq
      intro z
      simpa only [f, Function.comp_apply, J.apply_symm_apply] using hψ (J.symm z)
  let δ₀ : Fin (n + 2) → FundamentalGroup ↥Aᶜ x :=
    Fin.cases (List.ofFn f).prod⁻¹ f
  obtain ⟨hp, huni⟩ := RiemannRochTop_adjoin_inverse_product f hfree
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map E x
  -- Use the basepoint in the image of the affine inclusion for the mapped paths.
  rw [← E.apply_symm_apply o]
  have stem_mem {w : ↥Aᶜ} (p : Path x w)
      (hs : ∀ t b, b ∈ A → (p t : ℂ).re = b.re → (p t : ℂ).im < b.im) :
      ∀ t, ((p.map E.continuous) t : OnePoint ℂ) ∈ upperSlitComplement (Set.range a) :=
    fun t ↦ ⟨p t, hE (p t), fun b hb ↦ hs t b (hA.symm ▸ hb)⟩
  have mapped_class {w : ↥Aᶜ} (p : Path x w) (c : Path w w) :
      FundamentalGroup.fromPath
        ⟦(p.map E.continuous).trans ((c.map E.continuous).trans (p.map E.continuous).symm)⟧ =
        g (FundamentalGroup.fromPath ⟦(p.trans c).trans p.symm⟧) := by
    rw [hg, Path.map_trans, Path.map_trans, Path.map_symm]
    exact congrArg FundamentalGroup.fromPath (Quotient.sound
      (Path.Homotopic.trans_assoc (p.map E.continuous) (c.map E.continuous)
        (p.map E.continuous).symm).symm)
  have hfin (i : Fin (n + 1)) :
      ∃ W : PeripheralLasso B (E x) (a i),
        FundamentalGroup.fromPath ⟦W.loop⟧ = g (f i) ∧
        (∀ t, (W.stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) ∧
        ∃ u : ℂ, u ≠ 0 ∧ (∀ j, j ≠ i → ‖u‖ < |(a j).re - (a i).re|) ∧
          ∀ t, (W.circle t : OnePoint ℂ) =
            ((a i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * u :
              ℂ) : OnePoint ℂ) := by
    obtain ⟨s, u, hu0, hus, hgap, hiso, v, p, c, hs, hc, hclass⟩ := hfinite (J i)
    have hcircle : ∀ t, ((c.map E.continuous) t : OnePoint ℂ) =
        ((a i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * u :
          ℂ) : OnePoint ℂ) := by
      intro t
      change (E (c t) : OnePoint ℂ) = _
      rw [hE, hc, hJ]
    obtain ⟨chart, hcenter, hzero, ht, hinv, hhol⟩ := RiemannRochTop_affine_centered_chart (a i)
    let W : PeripheralLasso B (E x) (a i) := {
      chart := chart
      center_mem := hcenter
      center_zero := hzero
      holomorphic := hhol
      radius := s
      ball_target := by rw [ht]; exact Set.subset_univ _
      isolated := fun z hz hz0 ↦ by rw [hinv, ← hJ i]; exact hiso z hz hz0
      offset := u
      offset_ne := hu0
      offset_lt := hus
      circleBase := E v
      stem := p.map E.continuous
      circle := c.map E.continuous
      circle_eq := fun t ↦ by rw [hinv]; exact hcircle t }
    refine ⟨W, (mapped_class p c).trans (congrArg g hclass), stem_mem p hs, u, hu0, ?_,
      hcircle⟩
    intro j hj
    simpa only [hJ] using hgap (a j) (hm j) (fun h ↦ hj (ha' (h.trans (hJ i))))
  have htwice : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hR : 0 < R := htwice.trans hρR
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnorm : ‖(R : ℂ)⁻¹‖ < (2 * ρ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact inv_strictAnti₀ htwice hρR
  have hsmall : ∀ b : ℂ, (b : OnePoint ℂ) ∈ B → ‖b - 0‖ < 2 * ρ := by
    intro b hb
    rw [sub_zero]
    exact (hbound b hb).trans_lt (by linarith)
  have havoid := RiemannRochTop_infinity_disk_avoids B 0 (2 * ρ) htwice hsmall
  obtain ⟨chart, hcenter, hzero, ht, _, hinv, hhol⟩ := RiemannRochTop_inverse_affine_chart 0
  let W₀ : PeripheralLasso B (E x) OnePoint.infty := {
    chart := chart
    center_mem := hcenter
    center_zero := hzero
    holomorphic := hhol
    radius := (2 * ρ)⁻¹
    ball_target := by rw [ht]; exact Set.subset_univ _
    isolated := fun z hz hz0 ↦ by rw [hinv z hz0]; exact havoid z hz hz0
    offset := (R : ℂ)⁻¹
    offset_ne := inv_ne_zero hR0
    offset_lt := hnorm
    circleBase := E y
    stem := k.map E.continuous
    circle := d.symm.map E.continuous
    circle_eq := fun t ↦ by
      rw [hinv _ (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hR0))]
      change (E (d (unitInterval.symm t)) : OnePoint ℂ) = _
      rw [hE, hd, RiemannRochTop_positive_turn_reverse, mul_inv_rev, inv_inv, zero_add]
      congr 1
      ring }
  let W : ∀ i, PeripheralLasso B (E x) (Fin.cases OnePoint.infty
      (fun j ↦ (a j : OnePoint ℂ)) i) :=
    fun i ↦ Fin.cases (motive := fun j ↦ PeripheralLasso B (E x)
      (Fin.cases OnePoint.infty (fun l ↦ (a l : OnePoint ℂ)) j))
      (by
        change PeripheralLasso B (E x) OnePoint.infty
        exact W₀)
      (fun j ↦ by
        change PeripheralLasso B (E x) (a j)
        exact Classical.choose (hfin j)) i
  have hW₀ : FundamentalGroup.fromPath ⟦W₀.loop⟧ = g (δ₀ 0) := by
    exact (mapped_class k d.symm).trans (congrArg g hout)
  have hp' := presentationPullback g.symm δ₀ hp huni
  refine ⟨fun i ↦ g (δ₀ i), W, hp'.1, hp'.2, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨hW₀, stem_mem k hk⟩
    | succ i =>
      have h := Classical.choose_spec (hfin i)
      exact ⟨h.1, h.2.1⟩
  · intro i
    exact (Classical.choose_spec (hfin i)).2.2
  · refine ⟨R, hR, fun j ↦ (hbound (a j) (hm j)).trans_lt (by linarith), ?_⟩
    intro t
    change (E (d (unitInterval.symm t)) : OnePoint ℂ) = _
    rw [hE, hd, RiemannRochTop_positive_turn_reverse, ← Complex.exp_neg]
    simp only [Complex.ofReal_neg, neg_mul]

theorem peripheral_presentation_in_ordered_coordinate_aux {n : ℕ} (b : Fin (n + 2) → OnePoint ℂ)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e)
    (a : Fin (n + 1) → ℂ) (ha : StrictMono (fun i ↦ (a i).re))
    (hb : e ∘ b = Fin.cases OnePoint.infty (fun i ↦ (a i : OnePoint ℂ)))
    (o : ↥(Set.range b)ᶜ)
    (eB : ↥(Set.range b)ᶜ ≃ₜ ↥(Set.range (e ∘ b))ᶜ)
    (heB : ∀ z, (eB z : OnePoint ℂ) = e z)
    (ho : (eB o : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) :
    ∃ (γ : Fin (n + 2) → FundamentalGroup ↥(Set.range b)ᶜ o)
      (L : ∀ i, PeripheralLasso (Set.range b) o (b i))
      (W : ∀ i, PeripheralLasso (Set.range (e ∘ b)) (eB o) (e (b i))),
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin (n + 2) → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ o →* H, ∀ i, φ (γ i) = v i) ∧
      (∀ i, FundamentalGroup.fromPath ⟦(L i).loop⟧ = γ i ∧
        (L i).loop.map eB.continuous = (W i).loop ∧
        ∀ t, ((W i).stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range a)) ∧
      (∀ i : Fin (n + 1), ∃ u : ℂ, u ≠ 0 ∧
        (∀ j, j ≠ i → ‖u‖ < |(a j).re - (a i).re|) ∧
        ∀ t, ((W i.succ).circle t : OnePoint ℂ) =
          ((a i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * u :
            ℂ) : OnePoint ℂ)) ∧
      ∃ R : ℝ, 0 < R ∧ (∀ j, ‖a j‖ < R) ∧
        ∀ t, ((W 0).circle t : OnePoint ℂ) =
          ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) * (R : ℂ) :
            ℂ) : OnePoint ℂ) := by
  classical
  obtain ⟨δ, W, hp, hu, hW, hfinite, houter⟩ :=
    standardSlitPresentation a ha (e ∘ b) hb (eB o) ho
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB o
  have hL (i : Fin (n + 2)) :
      ∃ L : PeripheralLasso (Set.range b) o (b i), L.loop.map eB.continuous = (W i).loop :=
    peripheral_lasso_pullback e he eB heB (W i)
  let L := fun i ↦ Classical.choose (hL i)
  obtain ⟨hp', hu'⟩ := presentationPullback g δ hp hu
  refine ⟨fun i ↦ g.symm (δ i), L, W, hp', hu', ?_, hfinite, houter⟩
  intro i
  have hmap : (L i).loop.map eB.continuous = (W i).loop := Classical.choose_spec (hL i)
  refine ⟨?_, hmap, (hW i).2⟩
  apply g.injective
  rw [hg, hmap, g.apply_symm_apply]
  exact (hW i).1

#print axioms peripheral_presentation_in_ordered_coordinate_aux

end HodgeLean.Foundations.Program.G34Native
