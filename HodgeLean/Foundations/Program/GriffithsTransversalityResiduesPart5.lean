module

public import HodgeLean.Foundations.Program.GriffithsTransversalityDefs
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.LogDeriv
public import HodgeLean.Foundations.Program.GriffithsTransversalityResiduesPart4

@[expose] public section

noncomputable section
open Set Filter Topology Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] Classical.propDecidable
attribute [local instance] rf8_SharedFamily.topC rf8_SharedFamily.chartC
  rf8_SharedFamily.manC rf8_SharedFamily.t2C rf8_SharedFamily.compactC
  rf8_SharedFamily.connectedC rf8_SharedFamily.actionC rf8_SharedFamily.totalChart
  rf8_SharedFamily.totalMan rf8_SharedFamily.fibreChart rf8_SharedFamily.fibreMan
  rf8_SharedFamily.fibreT2 rf8_SharedFamily.fibreCompact rf8_SharedFamily.fibreConnected
  rf8_SharedFamily.fibreFaithful

section B66gSerreInjective

theorem b66g_order_nonneg_of_residues {r : ℂ → ℂ} {ζ : ℂ} (k : ℕ) (hr : MeromorphicAt r ζ)
    (hk : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt r ζ)
    (hres : ∀ i < k, TauCeti.Contour.residue (fun w => (w - ζ) ^ i * r w) ζ = 0) :
    0 ≤ meromorphicOrderAt r ζ := by
  by_contra hneg
  push Not at hneg
  have hne : meromorphicOrderAt r ζ ≠ ⊤ := ne_top_of_lt hneg
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hn] at hneg hk
  have hn0 : n < 0 := by exact_mod_cast hneg
  have hnk : -(k : ℤ) ≤ n := by exact_mod_cast hk
  set i := (-n - 1).toNat
  have hi : (i : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
  have hik : i < k := by omega
  have hpow : MeromorphicAt (fun w => (w - ζ) ^ i) ζ := by fun_prop
  have hord : meromorphicOrderAt (fun w => (w - ζ) ^ i * r w) ζ = -1 := by
    rw [fun_meromorphicOrderAt_mul hpow hr, ← hn]
    have : meromorphicOrderAt (fun w => (w - ζ) ^ i) ζ = (i : WithTop ℤ) :=
      meromorphicOrderAt_pow_id_sub_const (x := ζ) (n := i)
    rw [this]
    have h2 : ((i : ℕ) : WithTop ℤ) + (n : WithTop ℤ) = ((i + n : ℤ) : WithTop ℤ) := by norm_cast
    rw [h2]
    have : (i : ℤ) + n = -1 := by omega
    rw [this]
    rfl
  have h0 := hres i hik
  rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord] at h0
  have hm : MeromorphicAt (fun w => (w - ζ) ^ i * r w) ζ := hpow.mul hr
  exact hm.meromorphicTrailingCoeffAt_ne_zero (by rw [hord]; decide) h0

/-- Jet orders along a finite set containing the zeros of a one-form. -/
def b66g_k (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (q₀ : b66g_Coeff R) (x : R.C) : ℕ :=
  (b66g_ord R t q₀ (b66g_pt R t x)).toNat

/-- Centre of the own chart of a point. -/
def b66g_ζ (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (x : R.C) : ℂ :=
  (R.atlas.A (t, x) (t, x)).2

theorem b66g_ratio_mero (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) (x : R.C) :
    MeromorphicAt (fun w => b66g_coef R t q (t, x) w / b66g_coef R t q₀ (t, x) w) (b66g_ζ R t x) :=
  (b66g_coef_analytic R t hq x).meromorphicAt.div (b66g_coef_analytic R t hq₀ x).meromorphicAt

/-- Residue pairing of jets along `T` with quadratic differentials divided by `q₀`. -/
def b66g_beta (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (T : Finset R.C) :
    ((x : T) → Fin (b66g_k R t q₀ x.1) → ℂ) →ₗ[ℂ] Module.Dual ℂ (b66g_forms R t 2) :=
  LinearMap.mk₂ ℂ (fun j q => ∑ x : T, ∑ i, j x i * TauCeti.Contour.residue (fun w =>
      (w - b66g_ζ R t x.1) ^ (i : ℕ) * (b66g_coef R t q.val (t, x.1) w /
        b66g_coef R t q₀ (t, x.1) w)) (b66g_ζ R t x.1))
    (fun j j' q => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c j q => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun j q r => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : MeromorphicAt (fun w => (w - b66g_ζ R t x.1) ^ (i : ℕ)) (b66g_ζ R t x.1) := by
        fun_prop
      have h1 : MeromorphicAt (fun w => (w - b66g_ζ R t x.1) ^ (i : ℕ) *
          (b66g_coef R t q.val (t, x.1) w / b66g_coef R t q₀ (t, x.1) w)) (b66g_ζ R t x.1) :=
        hp.mul (b66g_ratio_mero R t hq₀ q.property x.1)
      have h2 : MeromorphicAt (fun w => (w - b66g_ζ R t x.1) ^ (i : ℕ) *
          (b66g_coef R t r.val (t, x.1) w / b66g_coef R t q₀ (t, x.1) w)) (b66g_ζ R t x.1) :=
        hp.mul (b66g_ratio_mero R t hq₀ r.property x.1)
      rw [← mul_add, ← TauCeti.Contour.residue_add h1 h2]
      congr 2
      funext w
      simp only [b66g_coef, Submodule.coe_add, Pi.add_apply]
      ring)
    (fun c j q => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf : (fun w => (w - b66g_ζ R t x.1) ^ (i : ℕ) * (b66g_coef R t (c • q).val (t, x.1) w /
          b66g_coef R t q₀ (t, x.1) w)) = fun w => c * ((w - b66g_ζ R t x.1) ^ (i : ℕ) *
          (b66g_coef R t q.val (t, x.1) w / b66g_coef R t q₀ (t, x.1) w)) := by
        funext w
        simp only [b66g_coef, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hf, TauCeti.Contour.residue_const_mul]
      ring)

theorem b66g_beta_single (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (T : Finset R.C) (x : T) (i : Fin (b66g_k R t q₀ x.1))
    (q : b66g_forms R t 2) :
    b66g_beta R t hq₀ T (Pi.single x (Pi.single i 1)) q = TauCeti.Contour.residue (fun w =>
      (w - b66g_ζ R t x.1) ^ (i : ℕ) * (b66g_coef R t q.val (t, x.1) w /
        b66g_coef R t q₀ (t, x.1) w)) (b66g_ζ R t x.1) := by
  classical
  simp only [b66g_beta, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro m _ hm
      rw [Pi.single_eq_of_ne hm, zero_mul]
    · simp
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy]
    simp
  · simp

theorem b66g_coef_at_ζ (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (q : b66g_Coeff R)
    (x : R.C) : b66g_coef R t q (t, x) (b66g_ζ R t x) = q (t, x) x :=
  congrArg (q (t, x)) (b66g_chart_slice R t (t, x) x (R.atlas.hA _).1).2

theorem b66g_betaT_order (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0) (T : Finset R.C)
    (hT : ∀ x, q₀ (t, x) x = 0 → x ∈ T) {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2)
    (hq0 : q ≠ 0) (hker : ∀ j, b66g_beta R t hq₀ T j ⟨q, hq⟩ = 0) (y : rf8_fibre R.C t) :
    b66g_ord R t q₀ y ≤ b66g_ord R t q y := by
  have hy : y = b66g_pt R t y.val.2 := (b66g_fibre_mk R t y).symm
  rw [hy]
  set x := y.val.2
  have h0 := b66g_ord_nonneg R t hq₀ hq₀0 (b66g_pt R t x)
  have h1 := b66g_ord_nonneg R t hq hq0 (b66g_pt R t x)
  by_cases hx : x ∈ T
  · have hres : ∀ i < b66g_k R t q₀ x, TauCeti.Contour.residue (fun w =>
        (w - b66g_ζ R t x) ^ i * (b66g_coef R t q (t, x) w / b66g_coef R t q₀ (t, x) w))
        (b66g_ζ R t x) = 0 := by
      intro i hi
      have := hker (Pi.single ⟨x, hx⟩ (Pi.single ⟨i, hi⟩ 1))
      rwa [b66g_beta_single R t hq₀ T ⟨x, hx⟩ ⟨i, hi⟩ ⟨q, hq⟩] at this
    have hr := b66g_ratio_mero R t hq₀ hq x
    have hordr : meromorphicOrderAt (fun w => b66g_coef R t q (t, x) w /
        b66g_coef R t q₀ (t, x) w) (b66g_ζ R t x) =
        ((b66g_ord R t q (b66g_pt R t x) - b66g_ord R t q₀ (b66g_pt R t x) : ℤ) : WithTop ℤ) := by
      unfold b66g_ζ
      rw [fun_meromorphicOrderAt_div (b66g_coef_analytic R t hq x).meromorphicAt
        (b66g_coef_analytic R t hq₀ x).meromorphicAt]
      have e1 : meromorphicOrderAt (b66g_coef R t q (t, x)) (R.atlas.A (t, x) (t, x)).2 =
          (b66g_ord R t q (b66g_pt R t x) : WithTop ℤ) := b66g_ord_eq R t hq hq0 (b66g_pt R t x)
      have e2 : meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (R.atlas.A (t, x) (t, x)).2 =
          (b66g_ord R t q₀ (b66g_pt R t x) : WithTop ℤ) := b66g_ord_eq R t hq₀ hq₀0 (b66g_pt R t x)
      rw [e1, e2]
      rfl
    have hk : ((b66g_k R t q₀ x : ℕ) : ℤ) = b66g_ord R t q₀ (b66g_pt R t x) :=
      Int.toNat_of_nonneg h0
    have hnn := b66g_order_nonneg_of_residues (b66g_k R t q₀ x) hr (by
      rw [hordr]
      exact_mod_cast (by omega : -((b66g_k R t q₀ x : ℕ) : ℤ) ≤
        b66g_ord R t q (b66g_pt R t x) - b66g_ord R t q₀ (b66g_pt R t x))) hres
    rw [hordr] at hnn
    have : (0 : ℤ) ≤ b66g_ord R t q (b66g_pt R t x) - b66g_ord R t q₀ (b66g_pt R t x) := by
      exact_mod_cast hnn
    omega
  · have hne : b66g_coef R t q₀ (t, x) (b66g_ζ R t x) ≠ 0 := by
      rw [b66g_coef_at_ζ]
      exact fun h => hx (hT x h)
    have hz : meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (b66g_ζ R t x) = 0 := by
      unfold b66g_ζ at hne ⊢
      rw [(b66g_coef_analytic R t hq₀ x).meromorphicOrderAt_eq,
        (b66g_coef_analytic R t hq₀ x).analyticOrderAt_eq_zero.mpr hne]
      rfl
    have := b66g_ord_eq R t hq₀ hq₀0 (b66g_pt R t x)
    change meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (b66g_ζ R t x) = _ at this
    rw [hz] at this
    have h2 : b66g_ord R t q₀ (b66g_pt R t x) = 0 := by exact_mod_cast this.symm
    omega

theorem b66g_ratio_law (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (T : Finset R.C) (hT : ∀ x, q₀ (t, x) x = 0 → x ∈ T)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) :
    ∀ a b x, x ∉ T → (t, x) ∈ (R.atlas.A a).source → (t, x) ∈ (R.atlas.A b).source →
      (fun a z => b66g_coef R t q a z / b66g_coef R t q₀ a z) a (R.atlas.A a (t, x)).2 =
        b66k_vertical R t a b x *
          (fun a z => b66g_coef R t q a z / b66g_coef R t q₀ a z) b (R.atlas.A b (t, x)).2 := by
  intro a b x hx ha hb
  have hnz : q₀ b x ≠ 0 := fun hz =>
    hx (hT x ((b66g_form_zero_iff R t hq₀ b (b66g_pt R t x) hb).mp hz))
  simp only [b66g_coef]
  rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2,
    (b66g_forms_spec R t 2 hq).2.1 a b x ha hb, (b66g_forms_spec R t 1 hq₀).2.1 a b x ha hb, pow_one]
  have h2 := b66g_vertical_ne R t a b x ha hb
  field_simp

theorem b66g_betaT_finrank (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0) (T : Finset R.C)
    (hT : ∀ x, q₀ (t, x) x = 0 → x ∈ T) :
    Module.finrank ℂ (LinearMap.ker (b66g_beta R t hq₀ T).flip) ≤
      Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  set V := LinearMap.ker (b66g_beta R t hq₀ T).flip
  let F : V →ₗ[ℂ] (TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) :=
    ⟨⟨fun v => b66g_cform R t (fun a z => b66g_coef R t v.1.1 a z / b66g_coef R t q₀ a z),
      fun v w => by
        funext p
        simp only [b66g_cform, b66g_coef, Submodule.coe_add, Pi.add_apply]
        ring⟩, fun c v => by
        funext p
        simp only [b66g_cform, b66g_coef, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring⟩
  have hmeroC : ∀ v : V, ∀ a z, z ∈ b66k_domain R t a →
      MeromorphicAt ((fun a z => b66g_coef R t v.1.1 a z / b66g_coef R t q₀ a z) a) z :=
    fun v a z hz => ((b66g_forms_spec R t 2 v.1.2).1 a z hz).meromorphicAt.div
      ((b66g_forms_spec R t 1 hq₀).1 a z hz).meromorphicAt
  have hF : ∀ v, b4c_IsMeroForm hE (F v) := fun v =>
    b66g_cform_mero R t T _ (hmeroC v) (b66g_ratio_law R t hq₀ T hT v.1.2)
  have hord : ∀ (v : V) (p : rf8_fibre R.C t),
      meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0 =
        meromorphicOrderAt (fun z => b66g_coef R t v.1.1 p.val z / b66g_coef R t q₀ p.val z)
          (R.atlas.A p.val p.val).2 := fun v p =>
    b66g_cform_order R t T
      (fun a z => b66g_coef R t v.1.1 a z / b66g_coef R t q₀ a z)
      (b66g_ratio_law R t hq₀ T hT v.1.2) p
  have hker : ∀ v : V, ∀ j, b66g_beta R t hq₀ T j v.1 = 0 := by
    intro v j
    have h := LinearMap.mem_ker.mp v.2
    have := LinearMap.congr_fun h j
    rwa [LinearMap.flip_apply, LinearMap.zero_apply] at this
  apply RiemannRochEichler_no_poles_finrank_le hE F hF
  · intro v p
    rw [hord v p]
    by_cases hv : v.1.1 = 0
    · have h0 : (fun z => b66g_coef R t v.1.1 p.val z / b66g_coef R t q₀ p.val z) = 0 := by
        funext z
        simp [b66g_coef, hv]
      rw [h0]
      exact le_of_le_of_eq le_top
        (meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)).symm
    · rw [fun_meromorphicOrderAt_div (b66g_coef_analytic' R t v.1.2 p).meromorphicAt
        (b66g_coef_analytic' R t hq₀ p).meromorphicAt, b66g_ord_eq R t v.1.2 hv p,
        b66g_ord_eq R t hq₀ hq₀0 p]
      have := b66g_betaT_order R t hq₀ hq₀0 T hT v.1.2 hv (hker v) p
      exact_mod_cast (by omega : (0 : ℤ) ≤ b66g_ord R t v.1.1 p - b66g_ord R t q₀ p)
  · intro v hv0
    by_contra hne
    have hv : v.1.1 ≠ 0 := fun h => hne (Subtype.ext (Subtype.ext h))
    obtain ⟨p⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
    have htop : meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0 = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (hv0 p)
    rw [hord v p, fun_meromorphicOrderAt_div (b66g_coef_analytic' R t v.1.2 p).meromorphicAt
      (b66g_coef_analytic' R t hq₀ p).meromorphicAt, b66g_ord_eq R t v.1.2 hv p,
      b66g_ord_eq R t hq₀ hq₀0 p] at htop
    exact WithTop.coe_ne_top (a := b66g_ord R t v.1.1 p - b66g_ord R t q₀ p) htop

theorem b66g_ord_zero_of_ne (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q₀ : b66g_Coeff R} (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0) (x : R.C)
    (h : q₀ (t, x) x ≠ 0) : b66g_ord R t q₀ (b66g_pt R t x) = 0 := by
  have hne : b66g_coef R t q₀ (t, x) (b66g_ζ R t x) ≠ 0 := by rwa [b66g_coef_at_ζ]
  unfold b66g_ζ at hne
  have hz : meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (R.atlas.A (t, x) (t, x)).2 = 0 := by
    rw [(b66g_coef_analytic R t hq₀ x).meromorphicOrderAt_eq,
      (b66g_coef_analytic R t hq₀ x).analyticOrderAt_eq_zero.mpr hne]
    rfl
  have := b66g_ord_eq R t hq₀ hq₀0 (b66g_pt R t x)
  change meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (R.atlas.A (t, x) (t, x)).2 = _ at this
  rw [hz] at this
  exact_mod_cast this.symm

theorem b66g_sum_k (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0) (T : Finset R.C)
    (hT : ∀ x, q₀ (t, x) x = 0 → x ∈ T) :
    ∑ x ∈ T, (b66g_k R t q₀ x : ℤ) =
      2 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 2 := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  let w : b4c_MeroForm ℂ (rf8_fibre R.C t) hE := ⟨b66g_toForm R t q₀, b66g_toForm_mero R t hq₀⟩
  have hfin := b4c_meroForm_orderSupport_finite hE w
  obtain ⟨y⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
  have hgw : meromorphicOrderAt (HurwitzPrymRR_loc hE w y) 0 ≠ ⊤ := by
    change meromorphicOrderAt (HurwitzPrymRR_loc hE (b66g_toForm R t q₀) y) 0 ≠ ⊤
    rw [← b66g_cform_coef, b66g_cform_order R t ∅ _ (b66g_coef_law R t hq₀) y,
      b66g_ord_eq R t hq₀ hq₀0 y]
    exact WithTop.coe_ne_top
  have hw : (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) ≠ 0 := by
    intro h
    apply hgw
    rw [h]
    exact meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
  have hcan := b4c_deg_canonical hE w hw ⟨y, hgw⟩
  have hsupp : Function.support (b4c_ordForm (hE := hE)
      (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)) ⊆ ↑(T.map (b66g_pt R t)) := by
    intro p hp
    have hp' : b66g_ord R t q₀ p ≠ 0 := by
      rwa [Function.mem_support, show b4c_ordForm (hE := hE) (w : TangentBundle 𝓘(ℂ, ℂ)
        (rf8_fibre R.C t) → ℂ) p = b66g_ord R t q₀ p from b66g_ordForm_toForm R t hq₀ p] at hp
    have hpt : b66g_pt R t p.val.2 = p := b66g_fibre_mk R t p
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p.val.2, ?_, hpt⟩)
    by_contra hx
    apply hp'
    rw [← hpt]
    exact b66g_ord_zero_of_ne R t hq₀ hq₀0 p.val.2 (fun h => hx (hT _ h))
  rw [b66g_deg_eq_sum R t _ hfin _ hsupp, Finset.sum_map] at hcan
  rw [← hcan]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((b66g_ord R t q₀ (b66g_pt R t x)).toNat : ℤ) = _
  rw [Int.toNat_of_nonneg (b66g_ord_nonneg R t hq₀ hq₀0 _)]
  exact (b66g_ordForm_toForm R t hq₀ _).symm

/-- The jet of the constant function one. -/
def b66g_j1 (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (q₀ : b66g_Coeff R)
    (T : Finset R.C) : (x : T) → Fin (b66g_k R t q₀ x.1) → ℂ :=
  fun _ i => if (i : ℕ) = 0 then 1 else 0

theorem b66g_beta_j1 (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0) (T : Finset R.C)
    (hT : ∀ x, q₀ (t, x) x = 0 → x ∈ T) (q : b66g_forms R t 2) :
    b66g_beta R t hq₀ T (b66g_j1 R t q₀ T) q = 0 := by
  have hterm : ∀ x : T, ∑ i : Fin (b66g_k R t q₀ x.1), b66g_j1 R t q₀ T x i *
      TauCeti.Contour.residue (fun w => (w - b66g_ζ R t x.1) ^ (i : ℕ) *
        (b66g_coef R t q.val (t, x.1) w / b66g_coef R t q₀ (t, x.1) w)) (b66g_ζ R t x.1) =
      TauCeti.Contour.residue (fun w => b66g_coef R t q.val (t, x.1) w /
        b66g_coef R t q₀ (t, x.1) w) (b66g_ζ R t x.1) := by
    intro x
    by_cases hk : 0 < b66g_k R t q₀ x.1
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp only [b66g_j1, ite_true, one_mul, pow_zero]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [b66g_j1, this]
      · simp
    · have hk0 : b66g_k R t q₀ x.1 = 0 := by omega
      rw [Finset.sum_eq_zero (fun i _ => absurd i.2 (by omega))]
      symm
      apply TauCeti.Contour.residue_eq_zero_of_analyticAt
      have hord : b66g_ord R t q₀ (b66g_pt R t x.1) = 0 := by
        have h0 := b66g_ord_nonneg R t hq₀ hq₀0 (b66g_pt R t x.1)
        unfold b66g_k at hk0
        omega
      have hne : b66g_coef R t q₀ (t, x.1) (b66g_ζ R t x.1) ≠ 0 := by
        have han := b66g_coef_analytic R t hq₀ x.1
        have e : meromorphicOrderAt (b66g_coef R t q₀ (t, x.1)) (R.atlas.A (t, x.1) (t, x.1)).2 =
            (b66g_ord R t q₀ (b66g_pt R t x.1) : WithTop ℤ) := b66g_ord_eq R t hq₀ hq₀0 (b66g_pt R t x.1)
        rw [hord] at e
        have e0 : meromorphicOrderAt (b66g_coef R t q₀ (t, x.1))
            (R.atlas.A (t, x.1) (t, x.1)).2 = 0 := by
          rw [e]
          rfl
        unfold b66g_ζ
        exact han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp e0
      exact (b66g_coef_analytic R t q.property x.1).div (b66g_coef_analytic R t hq₀ x.1) hne
  simp only [b66g_beta, LinearMap.mk₂_apply]
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  rw [Finset.sum_coe_sort T (fun x => TauCeti.Contour.residue (fun w =>
    b66g_coef R t q.val (t, x) w / b66g_coef R t q₀ (t, x) w) (b66g_ζ R t x))]
  apply b66g_cform_residue_sum R t T (fun a z => b66g_coef R t q.val a z / b66g_coef R t q₀ a z)
  · intro a z hz
    exact ((b66g_forms_spec R t 2 q.property).1 a z hz).meromorphicAt.div
      ((b66g_forms_spec R t 1 hq₀).1 a z hz).meromorphicAt
  · intro a z hz hxT
    apply ((b66g_forms_spec R t 2 q.property).1 a z hz).div ((b66g_forms_spec R t 1 hq₀).1 a z hz)
    intro h0
    apply hxT
    apply hT
    have hp := b66g_inv_point R t a z hz
    exact (b66g_form_zero_iff R t hq₀ a (b66g_pt R t _) hp.1).mp h0
  · exact b66g_ratio_law R t hq₀ T hT q.property

theorem b66g_beta_ker (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {q₀ : b66g_Coeff R}
    (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0) (T : Finset R.C)
    (hT : ∀ x, q₀ (t, x) x = 0 → x ∈ T) :
    LinearMap.ker (b66g_beta R t hq₀ T) ≤ Submodule.span ℂ {b66g_j1 R t q₀ T} := by
  have : FiniteDimensional ℂ (b66g_forms R t 2) := b66g_forms_two_finite R t
  set β := b66g_beta R t hq₀ T
  have hJ : Module.finrank ℂ ((x : T) → Fin (b66g_k R t q₀ x.1) → ℂ) =
      ∑ x : T, b66g_k R t q₀ x.1 := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun x _ => Module.finrank_fin_fun ℂ
  have hJZ : (Module.finrank ℂ ((x : T) → Fin (b66g_k R t q₀ x.1) → ℂ) : ℤ) =
      2 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 2 := by
    rw [hJ, ← b66g_sum_k R t hq₀ hq₀0 T hT]
    push_cast
    exact Finset.sum_coe_sort T (fun x => (b66g_k R t q₀ x : ℤ))
  have hβ : β = β.flip.dualMap ∘ₗ
      (Module.evalEquiv ℂ ((x : T) → Fin (b66g_k R t q₀ x.1) → ℂ)).toLinearMap := by
    apply LinearMap.ext
    intro j
    apply LinearMap.ext
    intro q
    rfl
  have hrange : Module.finrank ℂ (LinearMap.range β) =
      Module.finrank ℂ (LinearMap.range β.flip) := by
    have hr : LinearMap.range β = LinearMap.range β.flip.dualMap := by
      conv_lhs => rw [hβ]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
    rw [hr, LinearMap.finrank_range_dualMap_eq_finrank_range]
  have h1 := β.finrank_range_add_finrank_ker
  have h2 := β.flip.finrank_range_add_finrank_ker
  have h3 := b66g_betaT_finrank R t hq₀ hq₀0 T hT
  have h4 := b66g_forms_two_finrank R t
  have hk1 : Module.finrank ℂ (LinearMap.ker β) ≤ 1 := by
    have : (Module.finrank ℂ (LinearMap.ker β) : ℤ) ≤ 1 := by
      have e1 : (Module.finrank ℂ (LinearMap.range β) : ℤ) +
          Module.finrank ℂ (LinearMap.ker β) =
          Module.finrank ℂ ((x : T) → Fin (b66g_k R t q₀ x.1) → ℂ) := by exact_mod_cast h1
      have e2 : (Module.finrank ℂ (LinearMap.range β.flip) : ℤ) +
          Module.finrank ℂ (LinearMap.ker β.flip) = Module.finrank ℂ (b66g_forms R t 2) := by
        exact_mod_cast h2
      have e3 : (Module.finrank ℂ (LinearMap.ker β.flip) : ℤ) ≤
          Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) := by exact_mod_cast h3
      have e4 : (Module.finrank ℂ (LinearMap.range β) : ℤ) =
          Module.finrank ℂ (LinearMap.range β.flip) := by exact_mod_cast hrange
      linarith
    exact_mod_cast this
  have hj1 : b66g_j1 R t q₀ T ∈ LinearMap.ker β := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro q
    exact b66g_beta_j1 R t hq₀ hq₀0 T hT q
  by_cases hz : b66g_j1 R t q₀ T = 0
  · intro j _
    have hj : j = 0 := by
      funext x i
      exfalso
      have hk : 0 < b66g_k R t q₀ x.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have := congrFun (congrFun hz x) ⟨0, hk⟩
      simp [b66g_j1] at this
    rw [hj]
    exact Submodule.zero_mem _
  · have hle : Submodule.span ℂ {b66g_j1 R t q₀ T} ≤ LinearMap.ker β :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hj1
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      rw [finrank_span_singleton hz]
      exact hk1)
    rw [heq]

end B66gSerreInjective
section B66gSerreFinal

theorem b66g_res_taylor {φ Q Q₀ ρ : ℂ → ℂ} {ζ : ℂ} {k : ℕ} (α : Fin k → ℂ)
    (hexp : ∀ z, φ z = ∑ i : Fin k, α i * (z - ζ) ^ (i : ℕ) + (z - ζ) ^ k * ρ z)
    (hρ : AnalyticAt ℂ ρ ζ) (hQ : AnalyticAt ℂ Q ζ) (hQ₀ : AnalyticAt ℂ Q₀ ζ)
    (hord : meromorphicOrderAt Q₀ ζ = (k : WithTop ℤ)) :
    TauCeti.Contour.residue (fun z => φ z * (Q z / Q₀ z)) ζ =
      ∑ i : Fin k, α i * TauCeti.Contour.residue (fun z => (z - ζ) ^ (i : ℕ) * (Q z / Q₀ z)) ζ := by
  have hr : MeromorphicAt (fun z => Q z / Q₀ z) ζ := hQ.meromorphicAt.div hQ₀.meromorphicAt
  have hmk : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      MeromorphicAt (fun z => α i * ((z - ζ) ^ (i : ℕ) * (Q z / Q₀ z))) ζ := fun i _ =>
    (MeromorphicAt.const _ ζ).mul (((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt.mul hr)
  have hm1 : MeromorphicAt (fun z => ∑ i : Fin k, α i * ((z - ζ) ^ (i : ℕ) * (Q z / Q₀ z))) ζ :=
    MeromorphicAt.fun_sum hmk
  have hm2 : MeromorphicAt (fun z => (z - ζ) ^ k * ρ z * (Q z / Q₀ z)) ζ :=
    ((((analyticAt_id.sub analyticAt_const).pow _).mul hρ).meromorphicAt).mul hr
  have he : (fun z => φ z * (Q z / Q₀ z)) =
      (fun z => ∑ i : Fin k, α i * ((z - ζ) ^ (i : ℕ) * (Q z / Q₀ z))) +
        (fun z => (z - ζ) ^ k * ρ z * (Q z / Q₀ z)) := by
    funext z
    simp only [Pi.add_apply, hexp z, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : TauCeti.Contour.residue (fun z => (z - ζ) ^ k * ρ z * (Q z / Q₀ z)) ζ = 0 := by
    apply TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
    have hp : MeromorphicAt (fun z => (z - ζ) ^ k * ρ z) ζ :=
      (((analyticAt_id.sub analyticAt_const).pow _).mul hρ).meromorphicAt
    have hpk' : MeromorphicAt (fun z => (z - ζ) ^ k) ζ :=
      ((analyticAt_id.sub analyticAt_const).pow k).meromorphicAt
    rw [fun_meromorphicOrderAt_mul hp hr, fun_meromorphicOrderAt_mul hpk' hρ.meromorphicAt,
      fun_meromorphicOrderAt_div hQ.meromorphicAt hQ₀.meromorphicAt, hord]
    have hpk : meromorphicOrderAt (fun z => (z - ζ) ^ k) ζ = (k : WithTop ℤ) :=
      meromorphicOrderAt_pow_id_sub_const (x := ζ) (n := k)
    rw [hpk]
    have hρn := hρ.meromorphicOrderAt_nonneg
    have hQn := hQ.meromorphicOrderAt_nonneg
    rcases eq_or_ne (meromorphicOrderAt ρ ζ) ⊤ with h1 | h1
    · rw [h1]
      simp
    rcases eq_or_ne (meromorphicOrderAt Q ζ) ⊤ with h2 | h2
    · rw [h2]
      simp
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp h1
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp h2
    rw [← ha] at hρn ⊢
    rw [← hb] at hQn ⊢
    have ha0 : 0 ≤ a := by exact_mod_cast hρn
    have hb0 : 0 ≤ b := by exact_mod_cast hQn
    have : ((k : ℕ) : WithTop ℤ) + (a : WithTop ℤ) + ((b : WithTop ℤ) - ((k : ℕ) : WithTop ℤ)) =
        (((k : ℤ) + a + (b - k) : ℤ) : WithTop ℤ) := by norm_cast
    rw [this]
    exact_mod_cast (by omega : (0 : ℤ) ≤ (k : ℤ) + a + (b - k))
  rw [he, TauCeti.Contour.residue_add hm1 hm2, h0, add_zero,
    show (fun z => ∑ i : Fin k, α i * ((z - ζ) ^ (i : ℕ) * (Q z / Q₀ z))) =
      ∑ i : Fin k, (fun z => α i * ((z - ζ) ^ (i : ℕ) * (Q z / Q₀ z))) by
        funext z
        rw [Finset.sum_apply],
    TauCeti.Contour.residue_sum _ hmk]
  exact Finset.sum_congr rfl fun i _ => TauCeti.Contour.residue_const_mul _

theorem b66g_serre_injective (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (E : b66k_cechH1 R t →ₗ[ℂ] Module.Dual ℂ (b66g_forms R t 2))
    (hE : ∀ (u : b66k_Cochain R)
      (_hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))
      (c : b66k_cechH1 R t) (_hc : c.val = (b66k_boundaries R t).mkQ u)
      (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
      (_hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
      (_hreg : ∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
      (_hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source →
        u a b x = b66k_boundary R t v a b x) (q : b66g_forms R t 2),
      E c q = b66g_residueSum R t S v q.val) :
    Function.Injective E := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  obtain ⟨u, hu, hcu⟩ := Submodule.mem_map.mp c.property
  apply Subtype.ext
  change c.val = 0
  rw [← hcu, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hEz : ∀ (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
      (_hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
      (_hreg : ∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
      (_hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source →
        u a b x = b66k_boundary R t v a b x) (q : b66g_forms R t 2),
      b66g_residueSum R t S v q.val = 0 := by
    intro S v h1 h2 h3 q
    rw [← hE u hu c hcu.symm S v h1 h2 h3 q, hc0]
    rfl
  obtain ⟨S, v, hmero, hreg, hv⟩ := b66g_meromorphic_splitting_aux R t u hu
  obtain ⟨q₀, hq₀, hq₀0⟩ := b66g_form_exists R t
  obtain ⟨hqa₀, hql₀, _⟩ := b66g_forms_spec R t 1 hq₀
  obtain ⟨T, hT⟩ := b66g_form_zeros_finite R t hq₀ hq₀0
  have hnz : ∀ a x, x ∉ T → (t, x) ∈ (R.atlas.A a).source → q₀ a x ≠ 0 := by
    intro a x hx hax hz
    exact hx (hT x ((b66g_form_zero_iff R t hq₀ a (b66g_pt R t x) hax).mp hz))
  -- the scalar cocycle and its splitting
  have hs := b66g_contract_mem R t hq₀ hu
  obtain ⟨h', hh'a, hh's⟩ := b66g_scalar_dual R t hs S
    (fun a z => b66g_coef R t q₀ a z * v a z)
    (fun a z hz => (hqa₀ a z hz).meromorphicAt.mul (hmero a z hz))
    (fun a z hz hS => (hqa₀ a z hz).mul (hreg a z hz hS))
    (fun a b x hx ha hb => by
      have e := hv a b x hx ha hb
      simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
        (R.atlas.A b).source from ⟨ha, hb⟩)] at e
      simp only [b66g_contract, b66g_coef]
      rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2, e,
        hql₀ a b x ha hb, pow_one]
      ring)
    (fun η hη => by
      have hprod := (b66g_cup_aux R t).2 ⟨q₀, hq₀⟩ ⟨η, hη⟩
      have := hEz S v hmero hreg hv ⟨b66g_product R q₀ η, hprod⟩
      rw [← this]
      unfold b66g_residueSum
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      funext z
      simp only [b66g_coef, b66g_product]
      ring)
  -- the splitting h'/q₀, holomorphic off T
  set w : b66k_Index R → ℂ → ℂ := fun a z => h' a z / b66g_coef R t q₀ a z
  have hwv : ∀ a b x, x ∉ T → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66k_boundary R t w a b x := by
    intro a b x hx ha hb
    have e := hh's a b x ha hb
    simp only [b66g_contract] at e
    simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
      (R.atlas.A b).source from ⟨ha, hb⟩), w, b66g_coef]
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2, hql₀ a b x ha hb, pow_one]
    have h1 := hnz b x hx hb
    have h2 := b66g_vertical_ne R t a b x ha hb
    field_simp
    linear_combination e
  have hwm : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (w a) z := fun a z hz =>
    (hh'a a z hz).meromorphicAt.div (hqa₀ a z hz).meromorphicAt
  have hwr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ T → AnalyticAt ℂ (w a) z := by
    intro a z hz hxT
    exact (hh'a a z hz).div (hqa₀ a z hz) (hnz a _ hxT (b66g_inv_point R t a z hz).1)
  have hE' := hEz T w hwm hwr hwv
  -- Taylor jets of h' along T
  have hkord : ∀ x : R.C, meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (b66g_ζ R t x) =
      ((b66g_k R t q₀ x : ℕ) : WithTop ℤ) := by
    intro x
    have e : meromorphicOrderAt (b66g_coef R t q₀ (t, x)) (R.atlas.A (t, x) (t, x)).2 =
        (b66g_ord R t q₀ (b66g_pt R t x) : WithTop ℤ) := b66g_ord_eq R t hq₀ hq₀0 (b66g_pt R t x)
    unfold b66g_ζ b66g_k
    rw [e]
    have h := Int.toNat_of_nonneg (b66g_ord_nonneg R t hq₀ hq₀0 (b66g_pt R t x))
    conv_lhs => rw [← h]
    rfl
  choose α ρ hρ hexp using fun x : T =>
    b66g_taylor ((hh'a (t, x.1)) _ (b66g_own_domain R t x.1)) (b66g_k R t q₀ x.1)
  have hβ0 : b66g_beta R t hq₀ T (fun x i => α x i) = 0 := by
    apply LinearMap.ext
    intro q
    rw [LinearMap.zero_apply, ← hE' q]
    simp only [b66g_beta, LinearMap.mk₂_apply]
    unfold b66g_residueSum
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [b66g_ζ]
    rw [← b66g_res_taylor (α x) (hexp x) (hρ x) (b66g_coef_analytic R t q.property x.1)
      (b66g_coef_analytic R t hq₀ x.1) (hkord x.1)]
    congr 1
    funext z
    simp only [w, b66g_coef]
    ring
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.mp
    (b66g_beta_ker R t hq₀ hq₀0 T hT (LinearMap.mem_ker.mpr hβ0))
  have hα : ∀ x i, α x i = if (i : ℕ) = 0 then κ else 0 := by
    intro x i
    have := congrFun (congrFun hκ x) i
    simp only [b66g_j1, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this.symm
  have hvan : ∀ x : T, ((b66g_k R t q₀ x.1 : ℕ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z => h' (t, x.1) z - κ) (b66g_ζ R t x.1) := by
    intro x
    by_cases hk : b66g_k R t q₀ x.1 = 0
    · rw [hk]
      exact (((hh'a (t, x.1)) _ (b66g_own_domain R t x.1)).sub analyticAt_const).meromorphicOrderAt_nonneg
    · have hk' : 0 < b66g_k R t q₀ x.1 := Nat.pos_of_ne_zero hk
      have he : (fun z => h' (t, x.1) z - κ) =
          fun z => (z - b66g_ζ R t x.1) ^ (b66g_k R t q₀ x.1) * ρ x z := by
        funext z
        rw [hexp x z, Finset.sum_eq_single ⟨0, hk'⟩]
        · simp only [hα, ite_true, pow_zero, mul_one, b66g_ζ]
          ring
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
          simp [hα, this]
        · simp
      rw [he]
      have hpk : MeromorphicAt (fun z => (z - b66g_ζ R t x.1) ^ (b66g_k R t q₀ x.1))
          (b66g_ζ R t x.1) := ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt
      rw [fun_meromorphicOrderAt_mul hpk (hρ x).meromorphicAt,
        show meromorphicOrderAt (fun z => (z - b66g_ζ R t x.1) ^ (b66g_k R t q₀ x.1))
          (b66g_ζ R t x.1) = ((b66g_k R t q₀ x.1 : ℕ) : WithTop ℤ) from
          meromorphicOrderAt_pow_id_sub_const (x := b66g_ζ R t x.1) (n := b66g_k R t q₀ x.1)]
      exact le_add_of_nonneg_right (hρ x).meromorphicOrderAt_nonneg
  have hopen : ∀ a, IsOpen (b66k_domain R t a) := fun a =>
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  have hnn : ∀ a z, z ∈ b66k_domain R t a →
      0 ≤ meromorphicOrderAt (fun w => (h' a w - κ) / b66g_coef R t q₀ a w) z := by
    intro a z hz
    have hp := b66g_inv_point R t a z hz
    by_cases hq : b66g_coef R t q₀ a z ≠ 0
    · exact (((hh'a a z hz).sub analyticAt_const).div (hqa₀ a z hz) hq).meromorphicOrderAt_nonneg
    push Not at hq
    set x := ((R.atlas.A a).symm (t.val, z)).2
    have hxT : x ∈ T := hT x ((b66g_form_zero_iff R t hq₀ a (b66g_pt R t x) hp.1).mp hq)
    set c : b66k_Index R := (t, x)
    have hc : (t, x) ∈ (R.atlas.A c).source := (R.atlas.hA c).1
    have hz' : z ∈ b66k_refinementDomain R t 1 a c := ⟨hz, by rw [one_smul]; exact hc⟩
    obtain ⟨hTm, hTd, hTa, hDa⟩ := b66g_transition_mem R t a c z hz'
    have hTz : b66k_transition R a c (t.val, z) = b66g_ζ R t x := b66g_trans_point R t a c z hz
    have hD0 : fderiv ℂ (b66k_transition R a c) (t.val, z) (0, 1) ≠ 0 := by
      rw [← b66g_vertical_eq_D R t a c z hz]
      exact b66g_vertical_ne R t a c x hp.1 hc
    have hTd' : deriv (fun w => b66k_transition R a c (t.val, w)) z ≠ 0 := by
      rw [(b66g_transition_hasDerivAt R t a c z hTm).deriv]
      exact hD0
    have hdec : (fun w => h' a w - κ) =ᶠ[𝓝 z] fun w =>
        (h' c (b66k_transition R a c (t.val, w)) - κ) +
          b66g_coef R t q₀ c (b66k_transition R a c (t.val, w)) *
            u a c ((R.atlas.A a).symm (t.val, w)).2 := by
      filter_upwards [b66g_overlap_eventually R t a c z hz', (hopen a).mem_nhds hz]
        with w ⟨hmem, h1, h2⟩ hw
      have e := hh's a c _ hmem.1 hmem.2
      simp only [b66g_contract] at e
      rw [h1, h2] at e
      have hx' := (b66g_trans_inv R t a c w hw hmem.2).2
      simp only [b66g_coef]
      rw [hx']
      linear_combination -e
    have hu' := (b66g_holomorphic_spec R t hu.1).1 a c z hz'
    have hf1 : MeromorphicAt (fun w => h' c (b66k_transition R a c (t.val, w)) - κ) z :=
      ((AnalyticAt.comp (f := fun w => b66k_transition R a c (t.val, w))
        (by rw [hTz]; exact (hh'a c _ (b66g_own_domain R t x))) hTa).sub
        analyticAt_const).meromorphicAt
    have hQc : AnalyticAt ℂ (b66g_coef R t q₀ c) (b66k_transition R a c (t.val, z)) := by
      rw [hTz]
      exact b66g_coef_analytic R t hq₀ x
    have hf2a : MeromorphicAt (fun w => b66g_coef R t q₀ c (b66k_transition R a c (t.val, w))) z :=
      (AnalyticAt.comp (f := fun w => b66k_transition R a c (t.val, w)) hQc hTa).meromorphicAt
    have hf2 : MeromorphicAt (fun w => b66g_coef R t q₀ c (b66k_transition R a c (t.val, w)) *
        u a c ((R.atlas.A a).symm (t.val, w)).2) z := hf2a.mul hu'.meromorphicAt
    have hk1 : ((b66g_k R t q₀ x : ℕ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w => h' c (b66k_transition R a c (t.val, w)) - κ) z := by
      have h := hvan ⟨x, hxT⟩
      rw [show (fun w => h' c (b66k_transition R a c (t.val, w)) - κ) =
        (fun y => h' (t, x) y - κ) ∘ fun w => b66k_transition R a c (t.val, w) from rfl,
        meromorphicOrderAt_comp_of_deriv_ne_zero hTa hTd', hTz]
      exact h
    have hk2 : ((b66g_k R t q₀ x : ℕ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w => b66g_coef R t q₀ c (b66k_transition R a c (t.val, w)) *
          u a c ((R.atlas.A a).symm (t.val, w)).2) z := by
      rw [fun_meromorphicOrderAt_mul hf2a hu'.meromorphicAt,
        show (fun w => b66g_coef R t q₀ c (b66k_transition R a c (t.val, w))) =
          b66g_coef R t q₀ c ∘ fun w => b66k_transition R a c (t.val, w) from rfl,
        meromorphicOrderAt_comp_of_deriv_ne_zero hTa hTd', hTz, hkord x]
      exact le_add_of_nonneg_right hu'.meromorphicOrderAt_nonneg
    have hnum : ((b66g_k R t q₀ x : ℕ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w => h' a w - κ) z := by
      rw [meromorphicOrderAt_congr (hdec.filter_mono nhdsWithin_le_nhds)]
      exact le_trans (le_min hk1 hk2) (meromorphicOrderAt_add hf1 hf2)
    have hden : meromorphicOrderAt (b66g_coef R t q₀ a) z = ((b66g_k R t q₀ x : ℕ) : WithTop ℤ) := by
      rw [b66g_coef_order_chart R t hq₀ a z hz]
      exact hkord x
    have hnm : MeromorphicAt (fun w => h' a w - κ) z :=
      ((hh'a a z hz).sub analyticAt_const).meromorphicAt
    have hdm : MeromorphicAt (b66g_coef R t q₀ a) z := (hqa₀ a z hz).meromorphicAt
    rw [fun_meromorphicOrderAt_div hnm hdm, hden]
    rcases eq_or_ne (meromorphicOrderAt (fun w => h' a w - κ) z) ⊤ with htop | htop
    · rw [htop]
      simp
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hn] at hnum ⊢
      have : ((b66g_k R t q₀ x : ℕ) : ℤ) ≤ n := by exact_mod_cast hnum
      have h2 : (n : WithTop ℤ) - ((b66g_k R t q₀ x : ℕ) : WithTop ℤ) =
          ((n - (b66g_k R t q₀ x : ℕ) : ℤ) : WithTop ℤ) := by norm_cast
      rw [h2]
      exact_mod_cast (by omega : (0 : ℤ) ≤ n - (b66g_k R t q₀ x : ℕ))
  -- the holomorphic splitting
  set W : b66k_Index R → ℂ → ℂ := fun a => b66g_nf (fun w => (h' a w - κ) / b66g_coef R t q₀ a w)
  have hWm : ∀ a z, z ∈ b66k_domain R t a →
      MeromorphicAt (fun w => (h' a w - κ) / b66g_coef R t q₀ a w) z := fun a z hz =>
    ((hh'a a z hz).sub analyticAt_const).meromorphicAt.div (hqa₀ a z hz).meromorphicAt
  have hWa : ∀ a, AnalyticOnNhd ℂ (W a) (b66k_domain R t a) := fun a z hz =>
    b66g_nf_analytic (hWm a z hz) (hnn a z hz)
  have hueq : u = b66k_boundary R t W := by
    funext a b x
    by_cases hab : (t, x) ∈ (R.atlas.A a).source ∩ (R.atlas.A b).source
    · set z := (R.atlas.A a (t, x)).2
      have hz : z ∈ b66k_refinementDomain R t 1 a b :=
        b66g_refinement_point R t 1 a b x hab.1 (by rw [one_smul]; exact hab.2)
      have hxz : ((R.atlas.A a).symm (t.val, z)).2 = x := (b66g_chart_slice R t a x hab.1).2
      obtain ⟨hTm, hTd, hTa, hDa⟩ := b66g_transition_mem R t a b z hz
      have hU := (b66g_holomorphic_spec R t hu.1).1 a b z hz
      have hB : AnalyticAt ℂ (fun w => fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) * W a w -
          W b (b66k_transition R a b (t.val, w))) z :=
        (hDa.mul (hWa a z hz.1)).sub
          (AnalyticAt.comp (f := fun w => b66k_transition R a b (t.val, w)) (hWa b _ hTd) hTa)
      have heq := b66g_eq_of_nhdsNE hU.continuousAt hB.continuousAt (by
        filter_upwards [b66g_avoid R t a z hz.1 T,
          nhdsWithin_le_nhds (b66g_boundary_near R t w a b z hz),
          b66g_nf_eventually (hWm a z hz.1),
          (b66g_trans_tendsto R t a b z hz).eventually (b66g_nf_eventually (hWm b _ hTd)),
          nhdsWithin_le_nhds (b66g_overlap_eventually R t a b z hz),
          nhdsWithin_le_nhds ((hopen a).mem_nhds hz.1)] with ν hwT hbw hna hnb ⟨hmem, _, _⟩ hwd
        simp only [W]
        rw [hwv a b _ hwT hmem.1 hmem.2, hbw, hna, hnb]
        have hx' := (b66g_trans_inv R t a b ν hwd hmem.2).2
        have hlaw : b66g_coef R t q₀ a ν = fderiv ℂ (b66k_transition R a b) (t.val, ν) (0, 1) *
            b66g_coef R t q₀ b (b66k_transition R a b (t.val, ν)) := by
          simp only [b66g_coef]
          rw [hx', ← b66g_vertical_eq_D R t a b ν hwd]
          have := hql₀ a b _ hmem.1 hmem.2
          rwa [pow_one] at this
        have hnb0 : b66g_coef R t q₀ b (b66k_transition R a b (t.val, ν)) ≠ 0 := by
          simp only [b66g_coef]
          rw [hx']
          exact hnz b _ hwT hmem.2
        have hD0 : fderiv ℂ (b66k_transition R a b) (t.val, ν) (0, 1) ≠ 0 := by
          rw [← b66g_vertical_eq_D R t a b ν hwd]
          exact b66g_vertical_ne R t a b _ hmem.1 hmem.2
        simp only [w]
        rw [hlaw]
        field_simp
        ring)
      rw [hxz] at heq
      rw [heq]
      simp only [b66k_boundary, ite_eq_left hab]
      rw [← hxz, b66g_vertical_eq_D R t a b z hz.1, hxz, b66g_trans_point R t a b z hz.1, hxz]
    · rw [(b66g_holomorphic_spec R t hu.1).2 a b x hab]
      simp only [b66k_boundary, ite_eq_right hab]
  exact Submodule.subset_span ⟨W, hWa, hueq⟩

theorem b66g_serre_pairing_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    ∃ E : b66k_cechH1 R t ≃ₗ[ℂ] Module.Dual ℂ (b66g_forms R t 2),
      ∀ (u : b66k_Cochain R)
      (_hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))
      (c : b66k_cechH1 R t) (_hc : c.val = (b66k_boundaries R t).mkQ u)
      (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
      (_hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
      (_hreg : ∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
      (_hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source →
        u a b x = b66k_boundary R t v a b x) (q : b66g_forms R t 2),
      E c q = b66g_residueSum R t S v q.val := by
  obtain ⟨E, hE⟩ := b66g_serre_functional R t
  exact ⟨LinearEquiv.ofBijective E ⟨b66g_serre_injective R t E hE, b66g_serre_surjective R t E hE⟩,
    fun u hu c hc S v hmero hreg hv q => hE u hu c hc S v hmero hreg hv q⟩

end B66gSerreFinal

end HodgeLean.Foundations.Program
