module

public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorNilpotent
public import HodgeLean.Foundations.Program.MonodromyLinear

@[expose] public section

/-!
# The weight-one limit mixed Hodge structure: linear algebra

Track E1, stage LMHS. Let `Q` be a nondegenerate alternating rational form on
`V`, `N` a `Q`-skew rational endomorphism with `N² = 0`, `I = (im N)_ℂ ⊆ K = (ker N)_ℂ`, and `L` a
real Lagrangian with `I ⊆ L ⊆ K`. Let `G` be a complement of `L` with `h(x) = Re(i Q(x, σx)) > 0`
on `(G ∩ K) ∖ 0`. Then the filtration `F⁰ = V_ℂ`, `F¹ = G`, `F² = 0` and the weight filtration
`W(N)` centred at `1` form a mixed Hodge structure (`e1bor2_isMixedHodge`):

* `Gr^W_0 = im N`: `G ∩ I ⊆ G ∩ L = 0`, so `F¹` induces `0` (type `(0, 0)`);
* `Gr^W_2 = V / ker N`: `G + K ⊇ G + L = V_ℂ`, so `F¹` induces everything (type `(1, 1)`);
* `Gr^W_1 = ker N / im N`: with `A = G ∩ K`, the form `h` is unchanged by adding vectors of `I`, so
  `(A + I) ∩ (σA + I) = I` by positivity; and `dim A = dim K - dim L`, `dim K + dim I = dim V`,
  `2 dim L = dim V` give `A + σA + I = K`. So `F¹` induces a Hodge structure of weight one.

The graded pieces are handled by one general statement (`e1bor2_isHodge_gr`): for rational
subspaces `W_{k-1} ⊆ W_k`, a filtration `F` of `V_ℂ` induces a Hodge filtration of weight `k`
on `ℂ ⊗ Gr^W_k` as soon as the expected complement conditions hold inside `(W_k)_ℂ` modulo
`(W_{k-1})_ℂ`; the kernel of `ℂ ⊗ W_k → ℂ ⊗ Gr^W_k` is computed by flatness of `ℂ` over `ℚ`.

The positivity on `G ∩ K` comes from the Siegel functions: for real vectors `a₁`, `a₂` and an
isotropic complement `G` of `L`, `h(π a₁ + i π a₂) = h(π a₁) + h(π a₂)`
(`e1bor2_hq_proj_add`), and `h(π a) = 2 Im Q(a, π a)` for real `a`
(`e1bor2_pos_of_real`).
-/

noncomputable section

open Module
open scoped TensorProduct ComplexConjugate

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Graded

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The complexification `U_ℂ ⊆ ℂ ⊗ V` of a rational subspace `U`. -/
abbrev e1bor2_cx (U : Submodule ℚ V) : Submodule ℂ (ℂ ⊗[ℚ] V) :=
  LinearMap.range (U.subtype.baseChange ℂ)

omit [FiniteDimensional ℚ V] in
theorem e1bor2_baseChange_injective {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] {f : M →ₗ[ℚ] N} (hf : Function.Injective f) :
    Function.Injective (f.baseChange ℂ) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

omit [FiniteDimensional ℚ V] in
theorem e1bor2_cx_mono {U U' : Submodule ℚ V} (h : U ≤ U') : e1bor2_cx U ≤ e1bor2_cx U' := by
  rintro _ ⟨s, rfl⟩
  refine ⟨(Submodule.inclusion h).baseChange ℂ s, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

omit [FiniteDimensional ℚ V] in
/-- The kernel of `ℂ ⊗ W_k → ℂ ⊗ Gr^W_k`, seen in `V_ℂ`: it is `(W_{k-1})_ℂ`. -/
theorem e1bor2_gr_ker {A B : Submodule ℚ V} (hAB : A ≤ B) (t : ℂ ⊗[ℚ] B) :
    (A.comap B.subtype).mkQ.baseChange ℂ t = 0 ↔ B.subtype.baseChange ℂ t ∈ e1bor2_cx A := by
  set U := A.comap B.subtype
  have hex : Function.Exact (U.subtype.baseChange ℂ) (U.mkQ.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_mkQ U)
  have hinj : Function.Injective (B.subtype.baseChange ℂ) :=
    e1bor2_baseChange_injective (Submodule.injective_subtype B)
  rw [hex t]
  constructor
  · rintro ⟨s, rfl⟩
    set j : U →ₗ[ℚ] A := (B.subtype ∘ₗ U.subtype).codRestrict A fun x ↦ x.2
    refine ⟨j.baseChange ℂ s, ?_⟩
    change (A.subtype.baseChange ℂ ∘ₗ j.baseChange ℂ) s =
      (B.subtype.baseChange ℂ ∘ₗ U.subtype.baseChange ℂ) s
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      show A.subtype ∘ₗ j = B.subtype ∘ₗ U.subtype from LinearMap.ext fun _ ↦ rfl]
  · rintro ⟨s, hs⟩
    set j : A →ₗ[ℚ] U := (Submodule.inclusion hAB).codRestrict U fun x ↦ x.2
    refine ⟨j.baseChange ℂ s, hinj ?_⟩
    rw [← hs]
    change ((B.subtype.baseChange ℂ ∘ₗ U.subtype.baseChange ℂ) ∘ₗ j.baseChange ℂ) s = _
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      show (B.subtype ∘ₗ U.subtype) ∘ₗ j = A.subtype from LinearMap.ext fun _ ↦ rfl]

omit [FiniteDimensional ℚ V] in
/-- Complement conditions inside `(W_k)_ℂ` modulo `(W_{k-1})_ℂ` give complements in
`ℂ ⊗ Gr^W_k`. -/
theorem e1bor2_isCompl_gr {A B : Submodule ℚ V} (hAB : A ≤ B) (X Y : Submodule ℂ (ℂ ⊗[ℚ] V))
    (hsup : e1bor2_cx B ≤ (X ⊓ e1bor2_cx B) ⊔ (Y ⊓ e1bor2_cx B) ⊔ e1bor2_cx A)
    (hinf : ∀ x ∈ X, ∀ y ∈ Y, x ∈ e1bor2_cx B → y ∈ e1bor2_cx B → x - y ∈ e1bor2_cx A →
      x ∈ e1bor2_cx A) :
    IsCompl ((X.comap (B.subtype.baseChange ℂ)).map ((A.comap B.subtype).mkQ.baseChange ℂ))
      ((Y.comap (B.subtype.baseChange ℂ)).map ((A.comap B.subtype).mkQ.baseChange ℂ)) := by
  set ι := B.subtype.baseChange ℂ
  set π := (A.comap B.subtype).mkQ.baseChange ℂ
  have hinj : Function.Injective ι :=
    e1bor2_baseChange_injective (Submodule.injective_subtype B)
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hsub : ι a - ι b ∈ e1bor2_cx A := by
      rw [← map_sub, ← e1bor2_gr_ker hAB, map_sub, hab, sub_self]
    exact (e1bor2_gr_ker hAB a).mpr (hinf _ ha _ hb ⟨a, rfl⟩ ⟨b, rfl⟩ hsub)
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    obtain ⟨t, rfl⟩ := LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _) w
    have ht := hsup ⟨t, rfl⟩
    obtain ⟨u, hu, γ, hγ, hsum⟩ := Submodule.mem_sup.mp ht
    obtain ⟨α, hα, β, hβ, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, ha⟩ := hα.2
    obtain ⟨b, hb⟩ := hβ.2
    obtain ⟨c, hc⟩ := e1bor2_cx_mono hAB hγ
    have htabc : t = a + b + c := hinj (by
      rw [map_add, map_add]
      rw [ha, hb, hc]
      exact hsum.symm)
    have hc0 : π c = 0 := (e1bor2_gr_ker hAB c).mpr (hc ▸ hγ)
    rw [htabc, map_add, map_add, hc0, add_zero]
    exact Submodule.add_mem_sup ⟨a, by simpa [ι, ha] using hα.1, rfl⟩
      ⟨b, by simpa [ι, hb] using hβ.1, rfl⟩

omit [FiniteDimensional ℚ V] in
/-- Conjugation commutes with the induced filtration on `ℂ ⊗ Gr^W_k`. -/
theorem e1bor2_gr_sigma {A B : Submodule ℚ V} (X : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    ((X.comap (B.subtype.baseChange ℂ)).map ((A.comap B.subtype).mkQ.baseChange ℂ)).map
        (sigmaQ _) =
      ((X.map (sigmaQ V)).comap (B.subtype.baseChange ℂ)).map
        ((A.comap B.subtype).mkQ.baseChange ℂ) := by
  ext w
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨sigmaQ _ t, ?_, (e1bor_baseChange_sigma _ t)⟩
    change B.subtype.baseChange ℂ (sigmaQ _ t) ∈ X.map (sigmaQ V)
    rw [e1bor_baseChange_sigma, e1bor_mem_map_sigma, sigmaQ_involutive]
    exact ht
  · rintro ⟨t, ht, rfl⟩
    have ht' : B.subtype.baseChange ℂ (sigmaQ _ t) ∈ X := by
      rw [e1bor_baseChange_sigma]
      exact e1bor_mem_map_sigma.mp ht
    refine ⟨_, ⟨sigmaQ _ t, ht', rfl⟩, ?_⟩
    rw [← e1bor_baseChange_sigma, sigmaQ_involutive]

omit [FiniteDimensional ℚ V] in
/-- **Induced Hodge filtrations on graded pieces.** If `F` is antitone, exhaustive and
separated, and for every `p` the complement conditions for `F^p` and `\bar F^{k-p+1}` hold in
`(W_k)_ℂ` modulo `(W_{k-1})_ℂ`, then `F` induces a Hodge filtration of weight `k` on `Gr^W_k`.
Source: Deligne, *Théorie de Hodge II*, Publ. Math. IHES 40 (1971), §1.1 and §2.3. -/
theorem e1bor2_isHodge_gr {W : ℤ → Submodule ℚ V} {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} {k : ℤ}
    (hW : W (k - 1) ≤ W k) (hF : Antitone F) (htop : ∃ a, F a = ⊤) (hbot : ∃ c, F c = ⊥)
    (hsup : ∀ p, e1bor2_cx (W k) ≤ (F p ⊓ e1bor2_cx (W k)) ⊔
      ((F (k - p + 1)).map (sigmaQ V) ⊓ e1bor2_cx (W k)) ⊔ e1bor2_cx (W (k - 1)))
    (hinf : ∀ p, ∀ x ∈ F p, ∀ y ∈ (F (k - p + 1)).map (sigmaQ V), x ∈ e1bor2_cx (W k) →
      y ∈ e1bor2_cx (W k) → x - y ∈ e1bor2_cx (W (k - 1)) → x ∈ e1bor2_cx (W (k - 1))) :
    d1_IsHodgeFiltration k (e1_grFiltration W F k) where
  antitone a b h := Submodule.map_mono (Submodule.comap_mono (hF h))
  exhaustive := by
    obtain ⟨a, ha⟩ := htop
    refine ⟨a, ?_⟩
    rw [e1_grFiltration, ha, Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)
  separated := by
    obtain ⟨c, hc⟩ := hbot
    refine ⟨c, ?_⟩
    have hinj : Function.Injective ((W k).subtype.baseChange ℂ) :=
      e1bor2_baseChange_injective (Submodule.injective_subtype _)
    rw [e1_grFiltration, hc, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr hinj,
      Submodule.map_bot]
  isCompl p := by
    unfold e1_grFiltration
    rw [e1bor2_gr_sigma]
    exact e1bor2_isCompl_gr hW _ _ (hsup p) (hinf p)

end Graded

section WeightOne

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [FiniteDimensional ℚ V] in
theorem e1bor2_cx_bot : e1bor2_cx (⊥ : Submodule ℚ V) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  have : t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul c v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  simp [this]

omit [FiniteDimensional ℚ V] in
theorem e1bor2_cx_top : e1bor2_cx (⊤ : Submodule ℚ V) = ⊤ := by
  rw [LinearMap.range_eq_top]
  exact LinearMap.baseChange_surjective _ fun x ↦ ⟨⟨x, trivial⟩, rfl⟩

omit [FiniteDimensional ℚ V] in
theorem e1bor2_cx_range (N : Module.End ℚ V) :
    e1bor2_cx (LinearMap.range N) = LinearMap.range (N.baseChange ℂ) := by
  have h : (LinearMap.range N).subtype ∘ₗ N.rangeRestrict = N := LinearMap.subtype_comp_codRestrict _ _ _
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := LinearMap.baseChange_surjective _ N.surjective_rangeRestrict t
    exact ⟨s, by rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨N.rangeRestrict.baseChange ℂ s, by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]⟩

omit [FiniteDimensional ℚ V] in
theorem e1bor2_cx_ker (N : Module.End ℚ V) :
    e1bor2_cx (LinearMap.ker N) = LinearMap.ker (N.baseChange ℂ) := by
  have hex : Function.Exact ((LinearMap.ker N).subtype.baseChange ℂ) (N.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_ker_map N)
  ext y
  rw [LinearMap.mem_ker, hex y]
  rfl

omit [FiniteDimensional ℚ V] in
theorem e1bor2_sigma_mem_ker (N : Module.End ℚ V) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ LinearMap.ker (N.baseChange ℂ)) : sigmaQ V x ∈ LinearMap.ker (N.baseChange ℂ) := by
  rw [LinearMap.mem_ker, e1bor_baseChange_sigma, LinearMap.mem_ker.mp hx, map_zero]

omit [FiniteDimensional ℚ V] in
theorem e1bor2_sigma_mem_range (N : Module.End ℚ V) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ LinearMap.range (N.baseChange ℂ)) :
    sigmaQ V x ∈ LinearMap.range (N.baseChange ℂ) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨sigmaQ V y, e1bor_baseChange_sigma N y⟩

variable {Q : LinearMap.BilinForm ℚ V} (hQ : ∀ x y, Q x y = -Q y x)

omit [FiniteDimensional ℚ V] in
include hQ in
/-- For isotropic complements `G`, `L` (with `L` real) and real `a₁`, `a₂`:
`h(π a₁ + i π a₂) = h(π a₁) + h(π a₂)`, `π` the projection onto `G` along `L`. -/
theorem e1bor2_hq_proj_add {G L : Submodule ℂ (ℂ ⊗[ℚ] V)} (hL : e1bor_IsRealLagrangian Q L)
    (hGL : IsCompl G L) (hG : ∀ x ∈ G, ∀ y ∈ G, Q.baseChange ℂ x y = 0) {a₁ a₂ : ℂ ⊗[ℚ] V}
    (h₁ : sigmaQ V a₁ = a₁) (h₂ : sigmaQ V a₂ = a₂) :
    e1bor_hq Q (G.projection L hGL a₁ + Complex.I • G.projection L hGL a₂) =
      e1bor_hq Q (G.projection L hGL a₁) + e1bor_hq Q (G.projection L hGL a₂) := by
  set B := Q.baseChange ℂ
  set p := G.projection L hGL a₁
  set q := G.projection L hGL a₂
  set l₁ := a₁ - p
  set l₂ := a₂ - q
  have hl₁ : l₁ ∈ L := e1bor_sub_proj_mem hGL a₁
  have hl₂ : l₂ ∈ L := e1bor_sub_proj_mem hGL a₂
  have hp : p = a₁ - l₁ := by simp [l₁]
  have hq : q = a₂ - l₂ := by simp [l₂]
  rw [e1bor_hq_add hQ, e1bor_hq_smul, Complex.normSq_I, one_mul, LinearMap.map_smulₛₗ,
    Complex.conj_I, map_smul, smul_eq_mul]
  suffices h : (B p (sigmaQ V q)).re = 0 by
    have : (Complex.I * (-Complex.I * B p (sigmaQ V q))).re = (B p (sigmaQ V q)).re := by
      rw [← mul_assoc, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
        one_mul]
    rw [this, h, mul_zero, add_zero]
  -- the skew identity `B(a₁, π a₂) - B(a₂, π a₁) = B(a₁, a₂)`
  have hskew := e1bor_proj_skew hQ hGL hG hL.isotropic a₁ a₂
  have hreal : ∀ u w : ℂ ⊗[ℚ] V, sigmaQ V u = u → sigmaQ V w = w → (B u w).im = 0 := by
    intro u w hu hw
    have : conj (B u w) = B u w := by rw [← e1bor_qc_sigma, hu, hw]
    exact Complex.conj_eq_iff_im.mp this
  have hσl : ∀ u : ℂ ⊗[ℚ] V, sigmaQ V u = u → ∀ l : ℂ ⊗[ℚ] V,
      (B u (sigmaQ V l)).re = (B u l).re := by
    intro u hu l
    have : B u (sigmaQ V l) = conj (B u l) := by
      rw [← e1bor_qc_sigma, hu]
    rw [this, Complex.conj_re]
  have hll : B l₁ (sigmaQ V l₂) = 0 := hL.isotropic _ hl₁ _ (hL.sigma_mem _ hl₂)
  have hσq : sigmaQ V q = a₂ - sigmaQ V l₂ := by rw [hq, map_sub, h₂]
  have hexp : B p (sigmaQ V q) = B a₁ a₂ - B a₁ (sigmaQ V l₂) - B l₁ a₂ := by
    rw [hσq, hp]
    simp only [map_sub, LinearMap.sub_apply, hll]
    ring
  have hsk : B a₁ q - B a₂ p = B a₁ a₂ := hskew
  rw [hp, hq] at hsk
  simp only [map_sub] at hsk
  have h21 : B a₂ a₁ = -B a₁ a₂ := e1bor_qc_antisymm hQ _ _
  have hl1a : B l₁ a₂ = -B a₂ l₁ := e1bor_qc_antisymm hQ _ _
  rw [hexp, Complex.sub_re, Complex.sub_re, hσl a₁ h₁, hl1a, Complex.neg_re]
  have hre := congrArg Complex.re hsk
  simp only [Complex.sub_re, h21, Complex.neg_re] at hre
  linarith

omit [FiniteDimensional ℚ V] in
include hQ in
/-- **Positivity on `G ∩ K` from the Siegel functions.** If `G` is an isotropic complement of
the real Lagrangian `L`, `K` is conjugation-stable, and `Im Q(v, π v) > 0` for every real
`v ∈ K ∖ L`, then `h > 0` on `(G ∩ K) ∖ 0`. -/
theorem e1bor2_pos_of_real {G L K : Submodule ℂ (ℂ ⊗[ℚ] V)} (hL : e1bor_IsRealLagrangian Q L)
    (hGL : IsCompl G L) (hG : ∀ x ∈ G, ∀ y ∈ G, Q.baseChange ℂ x y = 0)
    (hK : ∀ x ∈ K, sigmaQ V x ∈ K)
    (hpos : ∀ v, sigmaQ V v = v → v ∈ K → v ∉ L →
      0 < (Q.baseChange ℂ v (G.projection L hGL v)).im) :
    ∀ x ∈ G ⊓ K, x ≠ 0 → 0 < e1bor_hq Q x := by
  rintro x ⟨hxG, hxK⟩ hx0
  set π := G.projection L hGL
  -- `h(π a) = 2 Im Q(a, π a) ≥ 0` for real `a ∈ K`, with equality only on `L`
  have hreal : ∀ a, sigmaQ V a = a → a ∈ K → 0 ≤ e1bor_hq Q (π a) ∧
      (a ∉ L → 0 < e1bor_hq Q (π a)) := by
    intro a ha haK
    have him := e1bor_im_siegelFun hQ hL ha (e1bor_sub_proj_mem hGL a) (by abel :
      a = π a + (a - π a))
    by_cases haL : a ∈ L
    · have : π a = 0 := Submodule.projection_apply_of_mem_right _ haL
      simp [this, e1bor_hq, haL]
    · have := hpos a ha haK haL
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  set a₁ := (1 / 2 : ℂ) • (x + sigmaQ V x)
  set a₂ := (-Complex.I / 2) • (x - sigmaQ V x)
  have hσ1 : sigmaQ V a₁ = a₁ := by
    simp only [a₁, LinearMap.map_smulₛₗ, map_add, sigmaQ_involutive]
    rw [show conj (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat], add_comm]
  have hσ2 : sigmaQ V a₂ = a₂ := by
    simp only [a₂, LinearMap.map_smulₛₗ, map_sub, sigmaQ_involutive]
    rw [show conj (-Complex.I / 2) = -(-Complex.I / 2) by
      rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring, neg_smul,
      ← smul_neg, neg_sub]
  have hK1 : a₁ ∈ K := K.smul_mem _ (K.add_mem hxK (hK x hxK))
  have hK2 : a₂ ∈ K := K.smul_mem _ (K.sub_mem hxK (hK x hxK))
  have hx : x = a₁ + Complex.I • a₂ := by
    simp only [a₁, a₂, smul_smul]
    rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
    rw [← smul_add]
    rw [show x + sigmaQ V x + (x - sigmaQ V x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul]
    norm_num
  have hπx : π x = x := Submodule.projection_apply_of_mem_left _ hxG
  have hsplit : e1bor_hq Q x = e1bor_hq Q (π a₁) + e1bor_hq Q (π a₂) := by
    rw [← e1bor2_hq_proj_add hQ hL hGL hG hσ1 hσ2, ← map_smul, ← map_add, ← hx, hπx]
  obtain ⟨h1, h1'⟩ := hreal a₁ hσ1 hK1
  obtain ⟨h2, h2'⟩ := hreal a₂ hσ2 hK2
  rw [hsplit]
  by_cases ha₁ : a₁ ∈ L
  · by_cases ha₂ : a₂ ∈ L
    · exfalso
      have hxL : x ∈ L := hx ▸ L.add_mem ha₁ (L.smul_mem _ ha₂)
      exact hx0 ((Submodule.disjoint_def.mp hGL.disjoint) x hxG hxL)
    · linarith [h2' ha₂]
  · linarith [h1' ha₁]

include hQ in
/-- **The weight-one limit mixed Hodge structure, linear algebra.** With `N² = 0` `Q`-skew,
a real Lagrangian `L` with `(im N)_ℂ ⊆ L ⊆ (ker N)_ℂ`, a complement `G` of `L` on which `h` is
positive on `(G ∩ (ker N)_ℂ) ∖ 0`, the filtration `F⁰ = V_ℂ ⊇ F¹ = G ⊇ F² = 0` and `W(N)`
centred at `1` form a mixed Hodge structure.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16 (here in weight one); Deligne,
*Théorie de Hodge II*, Définition 2.3.1; Carlson--Müller-Stach--Peters, *Period Mappings and
Period Domains*, ch. 13 (the limit mixed Hodge structure of a degenerating curve). -/
theorem e1bor2_isMixedHodge {N : Module.End ℚ V} (hN2 : N ^ 2 = 0)
    (hskew : ∀ x y, Q (N x) y + Q x (N y) = 0)
    {L G : Submodule ℂ (ℂ ⊗[ℚ] V)} (hL : e1bor_IsRealLagrangian Q L)
    (hIL : LinearMap.range (N.baseChange ℂ) ≤ L) (hLK : L ≤ LinearMap.ker (N.baseChange ℂ))
    (hGL : IsCompl G L)
    (hpos : ∀ x ∈ G ⊓ LinearMap.ker (N.baseChange ℂ), x ≠ 0 → 0 < e1bor_hq Q x)
    {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} (hF0 : ∀ p ≤ 0, F p = ⊤) (hF1 : F 1 = G)
    (hF2 : ∀ p, 2 ≤ p → F p = ⊥) :
    e1_IsMixedHodge (e1_weightFiltration N 1) F := by
  set Nc := N.baseChange ℂ
  set I := LinearMap.range Nc
  set K := LinearMap.ker Nc
  set W := e1_weightFiltration N 1
  have hW := e1_weightFiltration_weightOne hN2
  have hRK : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_two, hN2, LinearMap.zero_apply]
  have hIK : I ≤ K := hIL.trans hLK
  have hcx : ∀ k, e1bor2_cx (W k) =
      if k ≤ -1 then ⊥ else if k = 0 then I else if k = 1 then K else ⊤ := by
    intro k
    simp only [W, hW k]
    split_ifs
    · exact e1bor2_cx_bot
    · exact e1bor2_cx_range N
    · exact e1bor2_cx_ker N
    · exact e1bor2_cx_top
  have hmono : Monotone W := by
    intro a b hab
    simp only [W, hW]
    split_ifs <;> first | omega | exact bot_le | exact le_top | exact le_rfl | exact hRK
  have hFanti : Antitone F := by
    intro a b hab
    rcases le_or_gt b 0 with hb | hb
    · rw [hF0 b hb, hF0 a (hab.trans hb)]
    rcases le_or_gt 2 b with hb2 | hb2
    · rw [hF2 b hb2]; exact bot_le
    have hb1 : b = 1 := by omega
    subst hb1
    rcases le_or_gt a 0 with ha | ha
    · rw [hF0 a ha]; exact le_top
    · rw [show a = 1 by omega]
  -- conjugation facts
  have hσK : ∀ x ∈ K, sigmaQ V x ∈ K := fun x hx ↦ e1bor2_sigma_mem_ker N hx
  have hσI : ∀ x ∈ I, sigmaQ V x ∈ I := fun x hx ↦ e1bor2_sigma_mem_range N hx
  have hσtop : (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)).map (sigmaQ V) = ⊤ := d1_map_sigmaQ_top
  have hGL0 : ∀ x ∈ G, x ∈ L → x = 0 := fun x hx hxL ↦
    (Submodule.disjoint_def.mp hGL.disjoint) x hx hxL
  have hmemσ : ∀ {S : Submodule ℂ (ℂ ⊗[ℚ] V)} {x}, x ∈ S.map (sigmaQ V) ↔ sigmaQ V x ∈ S :=
    e1bor_mem_map_sigma
  have hσ0 : ∀ x : ℂ ⊗[ℚ] V, sigmaQ V x = 0 → x = 0 := fun x hx ↦ by
    rw [← sigmaQ_involutive V x, hx, map_zero]
  -- `h` is unchanged by adding vectors of `I` to vectors of `K`
  have hskc := e1bor_skew_baseChange hskew
  have hcross : ∀ b ∈ K, ∀ i ∈ I, e1bor_hq Q (b + i) = e1bor_hq Q b := by
    intro b hb i hi
    rw [e1bor_hq_add hQ]
    have h1 : e1bor_hq Q i = 0 := by
      simp [e1bor_hq, hL.isotropic _ (hIL hi) _ (hL.sigma_mem _ (hIL hi))]
    obtain ⟨w, hw⟩ := hσI i hi
    have h2 : Q.baseChange ℂ b (sigmaQ V i) = 0 := by
      rw [← hw]
      have := hskc b w
      rwa [LinearMap.mem_ker.mp hb, map_zero, LinearMap.zero_apply, zero_add] at this
    rw [h1, h2]
    simp
  have hnonneg : ∀ x ∈ G ⊓ K, 0 ≤ e1bor_hq Q x := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0, e1bor_hq]
    · exact (hpos x hx h0).le
  -- the key step in weight one: `(A + I) ∩ (σA + I) = I`
  have hkey : ∀ a ∈ G, a ∈ K → ∀ b, sigmaQ V b ∈ G → b ∈ K → a - b ∈ I → a = 0 := by
    intro a ha haK b hb hbK hab
    have h1 : e1bor_hq Q a = e1bor_hq Q b := by
      rw [show a = b + (a - b) by abel, hcross b hbK _ hab]
    have h2 : e1bor_hq Q b = -e1bor_hq Q (sigmaQ V b) := by
      rw [e1bor_hq_sigma hQ, neg_neg]
    have h3 := hnonneg _ ⟨hb, hσK b hbK⟩
    have h4 := hnonneg _ ⟨ha, haK⟩
    by_contra hne
    have := hpos a ⟨ha, haK⟩ hne
    linarith
  -- the dimension count in weight one: `A + σA + I = K`
  have hdim : K ≤ (G ⊓ K) ⊔ (G.map (sigmaQ V) ⊓ K) ⊔ I := by
    set A := G ⊓ K
    set Aσ := A.map (sigmaQ V)
    have hAσ : Aσ ≤ G.map (sigmaQ V) ⊓ K := by
      intro x hx
      have hx' : sigmaQ V x ∈ A := hmemσ.mp hx
      exact ⟨hmemσ.mpr hx'.1, by rw [← sigmaQ_involutive V x]; exact hσK _ hx'.2⟩
    have hAL : A ⊔ L = K := by
      rw [sup_comm, show A = G ⊓ K from rfl, ← sup_inf_assoc_of_le G hLK, sup_comm,
        hGL.sup_eq_top, top_inf_eq]
    have hAL0 : A ⊓ L = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr
      (hGL0 x hx.1.1 hx.2)
    have hAI0 : A ⊓ I = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr
      (hGL0 x hx.1.1 (hIL hx.2))
    have hAσI0 : Aσ ⊓ I = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr ?_
      have hx' : sigmaQ V x ∈ A := hmemσ.mp hx.1
      exact hσ0 x (hGL0 _ hx'.1 (hIL (hσI x hx.2)))
    have hint : (A ⊔ I) ⊓ (Aσ ⊔ I) ≤ I := by
      rintro y ⟨hy1, hy2⟩
      obtain ⟨a, ha, i, hi, rfl⟩ := Submodule.mem_sup.mp hy1
      obtain ⟨b, hb, i', hi', hbi⟩ := Submodule.mem_sup.mp hy2
      have hb' : sigmaQ V b ∈ A := hmemσ.mp hb
      have hbK : b ∈ K := by rw [← sigmaQ_involutive V b]; exact hσK _ hb'.2
      have ha0 : a = 0 := hkey a ha.1 ha.2 b hb'.1 hbK (by
        have : a - b = i' - i := by rw [← sub_eq_zero]; linear_combination (norm := abel_nf) -hbi
        rw [this]; exact I.sub_mem hi' hi)
      rw [ha0, zero_add]; exact hi
    have f1 := Submodule.finrank_sup_add_finrank_inf_eq A L
    rw [hAL, hAL0, finrank_bot] at f1
    have f2 : finrank ℂ Aσ = finrank ℂ A := WeilAction.finrank_map_sigmaQ A
    have f3 := Submodule.finrank_sup_add_finrank_inf_eq A I
    rw [hAI0, finrank_bot] at f3
    have f4 := Submodule.finrank_sup_add_finrank_inf_eq Aσ I
    rw [hAσI0, finrank_bot] at f4
    have f5 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ I) (Aσ ⊔ I)
    have f6 := Submodule.finrank_mono hint
    have f7 : finrank ℂ I + finrank ℂ K = finrank ℂ (ℂ ⊗[ℚ] V) :=
      LinearMap.finrank_range_add_finrank_ker Nc
    have f8 := hL.finrank
    have hS : (A ⊔ I) ⊔ (Aσ ⊔ I) ≤ K :=
      sup_le (sup_le inf_le_right hIK) (sup_le (fun x hx ↦ by
        rw [← sigmaQ_involutive V x]; exact hσK _ (hmemσ.mp hx).2) hIK)
    have heq : (A ⊔ I) ⊔ (Aσ ⊔ I) = K :=
      Submodule.eq_of_le_of_finrank_le hS (by
        clear_value A Aσ I K
        omega)
    refine le_trans heq.ge ?_
    exact sup_le (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left (le_sup_of_le_right hAσ)) le_sup_right)
  refine ⟨hmono, ⟨-1, by simp [W, hW]⟩, ⟨2, by simp [W, hW]⟩, hFanti, fun k ↦ ?_⟩
  refine e1bor2_isHodge_gr (hmono (by omega)) hFanti ⟨0, hF0 0 le_rfl⟩ ⟨2, hF2 2 le_rfl⟩ ?_ ?_
  · -- the sum condition
    intro p
    rw [hcx k, hcx (k - 1)]
    rcases lt_trichotomy k 0 with hk | hk | hk
    · rw [ite_eq_left (by omega)]; exact bot_le
    · subst hk
      simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, ite_false, ite_true, show (0 : ℤ) - 1 ≤ -1 by omega]
      rcases le_or_gt p 0 with hp | hp
      · rw [hF0 p hp, top_inf_eq]; exact le_sup_of_le_left le_sup_left
      · rw [hF0 (0 - p + 1) (by omega), hσtop, top_inf_eq]
        exact le_sup_of_le_left le_sup_right
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with hk1 | hk1
    · subst hk1
      simp only [show ¬ ((1 : ℤ) ≤ -1) by omega, show ¬ ((1 : ℤ) = 0) by omega, ite_false, ite_true,
        show ¬ ((1 : ℤ) - 1 ≤ -1) by omega, show (1 : ℤ) - 1 = 0 by omega]
      rcases lt_trichotomy p 1 with hp | hp | hp
      · rw [hF0 p (by omega), top_inf_eq]; exact le_sup_of_le_left le_sup_left
      · subst hp
        rw [show (1 : ℤ) - 1 + 1 = 1 by omega, hF1]; exact hdim
      · rw [hF0 (1 - p + 1) (by omega), hσtop, top_inf_eq]
        exact le_sup_of_le_left le_sup_right
    rcases eq_or_lt_of_le (show 2 ≤ k by omega) with hk2 | hk2
    · subst hk2
      simp only [show ¬ ((2 : ℤ) ≤ -1) by omega, show ¬ ((2 : ℤ) = 0) by omega,
        show ¬ ((2 : ℤ) = 1) by omega, ite_false, show ¬ ((2 : ℤ) - 1 ≤ -1) by omega,
        show ¬ ((2 : ℤ) - 1 = 0) by omega, show (2 : ℤ) - 1 = 1 by omega, ite_true, inf_top_eq]
      intro x _
      rcases lt_trichotomy p 1 with hp | hp | hp
      · rw [hF0 p (by omega)]; exact Submodule.mem_sup_left (Submodule.mem_sup_left trivial)
      · subst hp
        have hx : x ∈ G ⊔ L := hGL.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨g, hg, l, hl, rfl⟩ := Submodule.mem_sup.mp hx
        rw [hF1]
        exact Submodule.add_mem_sup (Submodule.mem_sup_left hg) (hLK hl)
      rcases eq_or_lt_of_le (show 2 ≤ p by omega) with hp2 | hp2
      · subst hp2
        rw [show (2 : ℤ) - 2 + 1 = 1 by omega, hF1]
        have hx : sigmaQ V x ∈ G ⊔ L := hGL.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨g, hg, l, hl, hgl⟩ := Submodule.mem_sup.mp hx
        have : x = sigmaQ V g + sigmaQ V l := by rw [← map_add, hgl, sigmaQ_involutive]
        rw [this]
        refine Submodule.add_mem_sup (Submodule.mem_sup_right ?_) (hLK (hL.sigma_mem _ hl))
        rw [hmemσ, sigmaQ_involutive]; exact hg
      · rw [hF0 (2 - p + 1) (by omega), hσtop]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right trivial)
    · simp only [show ¬ (k ≤ -1) by omega, show ¬ (k = 0) by omega, show ¬ (k = 1) by omega,
        ite_false, show ¬ (k - 1 ≤ -1) by omega, show ¬ (k - 1 = 0) by omega,
        show ¬ (k - 1 = 1) by omega]
      exact le_sup_right
  · -- the intersection condition
    intro p x hx y hy hxk hyk hxy
    rw [hcx k] at hxk hyk
    rw [hcx (k - 1)] at hxy ⊢
    rcases lt_trichotomy k 0 with hk | hk | hk
    · rw [ite_eq_left (by omega)] at hxk ⊢
      exact hxk
    · subst hk
      simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, ite_false, ite_true,
        show (0 : ℤ) - 1 ≤ -1 by omega] at hxk hyk hxy ⊢
      have hxy0 : x = y := sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hxy)
      subst hxy0
      rw [Submodule.mem_bot]
      rcases lt_trichotomy p 0 with hp | hp | hp
      · rw [hF2 (0 - p + 1) (by omega), Submodule.map_bot] at hy
        exact (Submodule.mem_bot ℂ).mp hy
      · subst hp
        rw [show (0 : ℤ) - 0 + 1 = 1 by omega, hF1] at hy
        exact hσ0 x (hGL0 _ (hmemσ.mp hy) (hIL (hσI x hxk)))
      rcases eq_or_lt_of_le (show 1 ≤ p by omega) with hp1 | hp1
      · subst hp1
        rw [hF1] at hx
        exact hGL0 x hx (hIL hxk)
      · rw [hF2 p (by omega)] at hx
        exact (Submodule.mem_bot ℂ).mp hx
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with hk1 | hk1
    · subst hk1
      simp only [show ¬ ((1 : ℤ) ≤ -1) by omega, show ¬ ((1 : ℤ) = 0) by omega, ite_false,
        ite_true, show ¬ ((1 : ℤ) - 1 ≤ -1) by omega,
        show (1 : ℤ) - 1 = 0 by omega] at hxk hyk hxy ⊢
      rcases lt_trichotomy p 1 with hp | hp | hp
      · rw [hF2 (1 - p + 1) (by omega), Submodule.map_bot] at hy
        rw [(Submodule.mem_bot ℂ).mp hy, sub_zero] at hxy
        exact hxy
      · subst hp
        rw [show (1 : ℤ) - 1 + 1 = 1 by omega, hF1] at hy
        rw [hF1] at hx
        rw [hkey x hx hxk y (hmemσ.mp hy) hyk hxy]
        exact I.zero_mem
      · rw [hF2 p (by omega)] at hx
        rw [(Submodule.mem_bot ℂ).mp hx]
        exact I.zero_mem
    rcases eq_or_lt_of_le (show 2 ≤ k by omega) with hk2 | hk2
    · subst hk2
      simp only [show ¬ ((2 : ℤ) - 1 ≤ -1) by omega, show ¬ ((2 : ℤ) - 1 = 0) by omega,
        show (2 : ℤ) - 1 = 1 by omega, ite_false, ite_true] at hxy ⊢
      rcases le_or_gt p 1 with hp | hp
      · rw [hF2 (2 - p + 1) (by omega), Submodule.map_bot] at hy
        rw [(Submodule.mem_bot ℂ).mp hy, sub_zero] at hxy
        exact hxy
      · rw [hF2 p (by omega)] at hx
        rw [(Submodule.mem_bot ℂ).mp hx]
        exact K.zero_mem
    · simp only [show ¬ (k - 1 ≤ -1) by omega, show ¬ (k - 1 = 0) by omega,
        show ¬ (k - 1 = 1) by omega, ite_false]
      trivial

end WeightOne

end HodgeLean.Foundations.Program
