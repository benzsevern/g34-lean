module

public import HodgeLean.Foundations.Program.GriffithsTransversalityDefs
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.LogDeriv
public import HodgeLean.Foundations.Program.GriffithsTransversalityResiduesPart1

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

theorem b66g_deck_ne (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_refinementDomain R t g a b) :
    deriv (b66k_deckCoordinate R t g a b) z ≠ 0 := by
  intro h0
  have h := (b66g_deck_inverse R t g a b z hz).2.2
  rw [h0, mul_zero] at h
  exact zero_ne_one h

theorem b66g_deck_chain (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b c d : b66k_Index R) (x : R.C)
    (ha : (t, x) ∈ (R.atlas.A a).source) (hc : (t, x) ∈ (R.atlas.A c).source)
    (hb : (t, g • x) ∈ (R.atlas.A b).source) (hd : (t, g • x) ∈ (R.atlas.A d).source) :
    deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 * b66k_vertical R t a c x =
      b66k_vertical R t b d (g • x) *
        deriv (b66k_deckCoordinate R t g a b) (R.atlas.A a (t, x)).2 := by
  set z := (R.atlas.A a (t, x)).2
  have hzab := b66g_refinement_point R t g a b x ha hb
  have hzcd := b66g_refinement_point R t g c d x hc hd
  have hzac : z ∈ b66k_refinementDomain R t 1 a c :=
    b66g_refinement_point R t 1 a c x ha (by rwa [one_smul])
  have hgx : (R.atlas.A b (t, g • x)).2 ∈ b66k_refinementDomain R t 1 b d :=
    b66g_refinement_point R t 1 b d (g • x) hb (by rwa [one_smul])
  obtain ⟨hmac, _, _, _⟩ := b66g_transition_mem R t a c z hzac
  obtain ⟨hmbd, _, _, _⟩ := b66g_transition_mem R t b d _ hgx
  have hTac := b66g_transition_hasDerivAt R t a c z hmac
  have hTbd := b66g_transition_hasDerivAt R t b d _ hmbd
  have hpc : b66k_transition R a c (t.val, z) = (R.atlas.A c (t, x)).2 := by
    change (R.atlas.A c ((R.atlas.A a).symm (t.val, (R.atlas.A a (t, x)).2))).2 = _
    rw [show (t.val, (R.atlas.A a (t, x)).2) = R.atlas.A a (t, x) from
      Prod.ext (R.atlas.hparam a _ ha).symm rfl, (R.atlas.A a).left_inv ha]
  have hDab := (b66k_deckCoordinate_analytic R t g a b z hzab).differentiableAt.hasDerivAt
  have hDcd := (b66k_deckCoordinate_analytic R t g c d _ hzcd).differentiableAt.hasDerivAt
  rw [← hpc] at hDcd
  have hL := hDcd.comp z hTac
  have hDv : b66k_deckCoordinate R t g a b z = (R.atlas.A b (t, g • x)).2 :=
    b66g_deck_value R t g a b x ha
  rw [← hDv] at hTbd
  have hR := hTbd.comp z hDab
  have heq : (b66k_deckCoordinate R t g c d ∘ fun w => b66k_transition R a c (t.val, w)) =ᶠ[𝓝 z]
      ((fun w => b66k_transition R b d (t.val, w)) ∘ b66k_deckCoordinate R t g a b) := by
    have hev1 := b66g_refinement_eventually R t g a b z hzab
    have hev2 := b66g_overlap_eventually R t a c z hzac
    filter_upwards [hev1, hev2] with w hw1 hw2
    obtain ⟨hmem, haw, hcw⟩ := hw2
    set y := ((R.atlas.A a).symm (t.val, w)).2
    have hyw : (R.atlas.A a (t, y)).2 = w := by rw [haw]
    simp only [Function.comp_apply]
    rw [← hcw, b66g_deck_value R t g c d y hmem.2]
    have h1 := b66g_deck_value R t g a b y hmem.1
    rw [hyw] at h1
    rw [h1]
    change _ = (R.atlas.A d ((R.atlas.A b).symm
      (t.val, (R.atlas.A b (t, g • y)).2))).2
    rw [show (t.val, (R.atlas.A b (t, g • y)).2) = R.atlas.A b (t, g • y) from
      Prod.ext (R.atlas.hparam b _ hw1.2).symm rfl, (R.atlas.A b).left_inv hw1.2]
  have hfin := hL.unique (hR.congr_of_eventuallyEq heq)
  have hva : fderiv ℂ (b66k_transition R a c) (t.val, z) (0, 1) = b66k_vertical R t a c x := by
    change _ = fderiv ℂ (b66k_transition R a c) (R.atlas.A a (t, x)) (0, 1)
    rw [show (t.val, z) = R.atlas.A a (t, x) from Prod.ext (R.atlas.hparam a _ ha).symm rfl]
  have hvb : fderiv ℂ (b66k_transition R b d) (t.val, b66k_deckCoordinate R t g a b z) (0, 1) =
      b66k_vertical R t b d (g • x) := by
    change _ = fderiv ℂ (b66k_transition R b d) (R.atlas.A b (t, g • x)) (0, 1)
    rw [hDv, show (t.val, (R.atlas.A b (t, g • x)).2) = R.atlas.A b (t, g • x) from
      Prod.ext (R.atlas.hparam b _ hb).symm rfl]
  rw [hva, hvb, hpc] at hfin
  exact hfin

/-- The pulled-back splitting minus the original and the holomorphic deck correction. -/
def b66g_pulled (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (g : b4b_Group)
    (v : b66k_Index R → ℂ → ℂ) (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (a b : b66k_Index R) (z : ℂ) : ℂ :=
  v b (b66k_deckCoordinate R t g a b z) / deriv (b66k_deckCoordinate R t g a b) z -
    v a z - V a b z / deriv (b66k_deckCoordinate R t g a b) z

theorem b66g_pulled_law (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    (a b c d : b66k_Index R) (x : R.C) (hx : x ∉ S) (hgx : g • x ∉ S)
    (ha : (t, x) ∈ (R.atlas.A a).source) (hc : (t, x) ∈ (R.atlas.A c).source)
    (hb : (t, g • x) ∈ (R.atlas.A b).source) (hd : (t, g • x) ∈ (R.atlas.A d).source) :
    b66g_pulled R t g v V c d (R.atlas.A c (t, x)).2 =
      b66k_vertical R t a c x * b66g_pulled R t g v V a b (R.atlas.A a (t, x)).2 := by
  have hch := b66g_deck_chain R t g a b c d x ha hc hb hd
  have hne1 := b66g_deck_ne R t g a b _ (b66g_refinement_point R t g a b x ha hb)
  have hne2 := b66g_deck_ne R t g c d _ (b66g_refinement_point R t g c d x hc hd)
  have hac := hv a c x hx ha hc
  have hbd := hv b d (g • x) hgx hb hd
  have hdi := hV a b c d x ha hc hb hd
  simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
      (R.atlas.A c).source from ⟨ha, hc⟩),
    ite_eq_left (show (t, g • x) ∈ (R.atlas.A b).source ∩
      (R.atlas.A d).source from ⟨hb, hd⟩)] at hac hbd
  unfold b66g_pulled
  rw [b66g_deck_value R t g a b x ha, b66g_deck_value R t g c d x hc]
  rw [hac, hbd] at hdi
  set A' := deriv (b66k_deckCoordinate R t g a b) (R.atlas.A a (t, x)).2
  set C' := deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2
  set vb := v b (R.atlas.A b (t, g • x)).2
  set Vab := V a b (R.atlas.A a (t, x)).2
  rw [← sub_eq_zero]
  have hE : A' * v d (R.atlas.A d (t, g • x)).2 - A' * C' * v c (R.atlas.A c (t, x)).2 -
      A' * V c d (R.atlas.A c (t, x)).2 - b66k_vertical R t a c x * C' * vb +
      b66k_vertical R t a c x * A' * C' * v a (R.atlas.A a (t, x)).2 +
      b66k_vertical R t a c x * C' * Vab = 0 := by
    linear_combination (-A') * hdi - (vb - Vab) * hch
  have hq : v d (R.atlas.A d (t, g • x)).2 / C' - v c (R.atlas.A c (t, x)).2 -
      V c d (R.atlas.A c (t, x)).2 / C' -
      b66k_vertical R t a c x * (vb / A' - v a (R.atlas.A a (t, x)).2 - Vab / A') =
      (A' * v d (R.atlas.A d (t, g • x)).2 - A' * C' * v c (R.atlas.A c (t, x)).2 -
      A' * V c d (R.atlas.A c (t, x)).2 - b66k_vertical R t a c x * C' * vb +
      b66k_vertical R t a c x * A' * C' * v a (R.atlas.A a (t, x)).2 +
      b66k_vertical R t a c x * C' * Vab) / (A' * C') := by
    field_simp
    ring
  rw [hq, hE, zero_div]

/-- Coefficient of the meromorphic one-form built from the pulled-back splitting. -/
def b66g_omega (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (g : b4b_Group)
    (v : b66k_Index R → ℂ → ℂ) (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (P : b66g_Coeff R) (a b : b66k_Index R) (z : ℂ) : ℂ :=
  b66g_pulled R t g v V a b z * P a ((R.atlas.A a).symm (t.val, z)).2

theorem b66g_omega_law (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2)
    (a b c d : b66k_Index R) (x : R.C) (hx : x ∉ S) (hgx : g • x ∉ S)
    (ha : (t, x) ∈ (R.atlas.A a).source) (hc : (t, x) ∈ (R.atlas.A c).source)
    (hb : (t, g • x) ∈ (R.atlas.A b).source) (hd : (t, g • x) ∈ (R.atlas.A d).source) :
    b66g_omega R t g v V P a b (R.atlas.A a (t, x)).2 =
      b66k_vertical R t a c x * b66g_omega R t g v V P c d (R.atlas.A c (t, x)).2 := by
  have hlaw := b66g_pulled_law R t h g S v hv V hV a b c d x hx hgx ha hc hb hd
  obtain ⟨_, hPl, _⟩ := b66g_forms_spec R t 2 hP
  unfold b66g_omega
  rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t c x hc).2, hlaw,
    hPl a c x ha hc]
  ring

theorem b66g_omega_mero (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hVa : ∀ a b, AnalyticOnNhd ℂ (V a b) (b66k_refinementDomain R t g a b))
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2) (a b : b66k_Index R) (z : ℂ)
    (hz : z ∈ b66k_refinementDomain R t g a b) :
    MeromorphicAt (b66g_omega R t g v V P a b) z := by
  obtain ⟨hPa, _, _⟩ := b66g_forms_spec R t 2 hP
  have hD := b66k_deckCoordinate_analytic R t g a b z hz
  have hDz : b66k_deckCoordinate R t g a b z ∈ b66k_domain R t b := by
    have := (b66g_deck_inverse R t g a b z hz).1
    exact this.1
  have h1 : MeromorphicAt (fun w => v b (b66k_deckCoordinate R t g a b w)) z :=
    (hmero b _ hDz).comp_analyticAt hD
  have hd : MeromorphicAt (deriv (b66k_deckCoordinate R t g a b)) z := hD.deriv.meromorphicAt
  unfold b66g_omega b66g_pulled
  exact (((h1.div hd).sub (hmero a z hz.1)).sub ((hVa a b z hz).meromorphicAt.div hd)).mul
    (hPa a z hz.1).meromorphicAt

theorem b66g_omega_analytic (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hVa : ∀ a b, AnalyticOnNhd ℂ (V a b) (b66k_refinementDomain R t g a b))
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2) (a b : b66k_Index R) (x : R.C)
    (hx : x ∉ S) (hgx : g • x ∉ S)
    (ha : (t, x) ∈ (R.atlas.A a).source) (hb : (t, g • x) ∈ (R.atlas.A b).source) :
    AnalyticAt ℂ (b66g_omega R t g v V P a b) (R.atlas.A a (t, x)).2 := by
  obtain ⟨hPa, _, _⟩ := b66g_forms_spec R t 2 hP
  have hz := b66g_refinement_point R t g a b x ha hb
  have hD := b66k_deckCoordinate_analytic R t g a b _ hz
  have hDz : b66k_deckCoordinate R t g a b (R.atlas.A a (t, x)).2 ∈ b66k_domain R t b :=
    (b66g_deck_inverse R t g a b _ hz).1.1
  have hvb : AnalyticAt ℂ (v b) (b66k_deckCoordinate R t g a b (R.atlas.A a (t, x)).2) := by
    apply hreg b _ hDz
    rw [b66g_deck_value R t g a b x ha, (b66g_chart_slice R t b _ hb).2]
    exact hgx
  have hva : AnalyticAt ℂ (v a) (R.atlas.A a (t, x)).2 := by
    apply hreg a _ hz.1
    rw [(b66g_chart_slice R t a x ha).2]
    exact hx
  have hne := b66g_deck_ne R t g a b _ hz
  unfold b66g_omega b66g_pulled
  exact ((((AnalyticAt.comp (f := b66k_deckCoordinate R t g a b) hvb hD).div hD.deriv hne).sub
    hva).sub ((hVa a b _ hz).div hD.deriv hne)).mul (hPa a _ hz.1)

/-- The fibre one-form with these coefficients in centred charts. -/
def b66g_omegaForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (g : b4b_Group)
    (v : b66k_Index R → ℂ → ℂ) (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (P : b66g_Coeff R) : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ := fun q =>
  b66g_omega R t g v V P q.proj.val (g • q.proj).val (R.atlas.A q.proj.val q.proj.val).2 *
    b66g_sliceD R t q.proj.val q.proj q.2

theorem b66g_omegaForm_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2)
    (p : rf8_fibre R.C t) (hp1 : p.val.2 ∉ S) (hp2 : g • p.val.2 ∉ S) (a b : b66k_Index R)
    (ha : p.val ∈ (R.atlas.A a).source) (hb : (g • p).val ∈ (R.atlas.A b).source) (w : ℂ) :
    b66g_omegaForm R t g v V P ⟨p, w⟩ =
      b66g_omega R t g v V P a b (R.atlas.A a p.val).2 * b66g_sliceD R t a p w := by
  have hc : p.val ∈ (R.atlas.A p.val).source := (R.atlas.hA p.val).1
  have hd : (g • p).val ∈ (R.atlas.A (g • p).val).source := (R.atlas.hA (g • p).val).1
  have ha' := (b66g_mem_source R t a p).mp ha
  have hc' := (b66g_mem_source R t p.val p).mp hc
  have hlaw := b66g_omega_law R t h g S v hv V hV hP a b p.val (g • p).val p.val.2 hp1 hp2
    ha' hc' hb hd
  rw [← b66g_fibre_val R t p] at hlaw
  change b66g_omega R t g v V P p.val (g • p).val (R.atlas.A p.val p.val).2 *
    b66g_sliceD R t p.val p w = _
  rw [b66g_slice_change R t a p.val p ha hc w, hlaw]
  ring

theorem b66g_lineEquiv_apply (τ : ℂ) :
    b4cov_lineEquiv (Module.finrank_self ℂ) τ = τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem b66g_omegaForm_loc (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2)
    (x₀ : rf8_fibre R.C t) :
    HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_omegaForm R t g v V P) x₀ =ᶠ[𝓝[≠] 0]
      fun τ => b66g_omega R t g v V P x₀.val (g • x₀).val
        ((b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
          (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) *
        deriv (fun σ => (b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
          (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + σ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) τ := by
  set e := extChartAt 𝓘(ℂ, ℂ) x₀
  set a₀ := x₀.val
  set b₀ := (g • x₀).val
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set hh := b66g_slice R t a₀ ∘ e.symm
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have := (b4cov_lineEquiv (Module.finrank_self ℂ)).injective (h0.trans (map_zero _).symm)
    exact one_ne_zero this
  have hx₀e : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hex : e x₀ ∈ e.target := e.map_source hx₀e
  have ha₀ : x₀.val ∈ (R.atlas.A a₀).source := (R.atlas.hA a₀).1
  have hb₀ : (g • x₀).val ∈ (R.atlas.A b₀).source := (R.atlas.hA b₀).1
  have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a₀).source ∧
      (g • y).val ∈ (R.atlas.A b₀).source} := by
    change IsOpen
      (((fun y : rf8_fibre R.C t => y.val) ⁻¹' (R.atlas.A a₀).source) ∩
        ((fun y : rf8_fibre R.C t => (g • y).val) ⁻¹' (R.atlas.A b₀).source))
    exact ((R.atlas.A a₀).open_source.preimage continuous_subtype_val).inter
      ((R.atlas.A b₀).open_source.preimage
        (continuous_subtype_val.comp (R.hG t g).continuous))
  set B : Set (rf8_fibre R.C t) :=
    (fun x : R.C => (⟨(t, x), rfl⟩ : rf8_fibre R.C t)) ''
      ((↑S : Set R.C) ∪ (fun x => g⁻¹ • x) '' (↑S : Set R.C)) \ {x₀}
  have hBf : B.Finite :=
    ((S.finite_toSet.union (S.finite_toSet.image _)).image _).sdiff
  have hBc : Bᶜ ∈ 𝓝 x₀ := by
    refine (hBf.isClosed.isOpen_compl).mem_nhds ?_
    intro hx
    exact hx.2 rfl
  have hsc : Tendsto (fun τ : ℂ => e x₀ + τ * c₀) (𝓝 0) (𝓝 (e x₀)) := by
    have : Continuous (fun τ : ℂ => e x₀ + τ * c₀) := by fun_prop
    simpa using this.tendsto 0
  have hsymc : Tendsto (fun τ : ℂ => e.symm (e x₀ + τ * c₀)) (𝓝 0) (𝓝 x₀) := by
    have := (continuousAt_extChartAt_symm'' hex).tendsto.comp hsc
    rwa [e.left_inv hx₀e] at this
  have hev1 : ∀ᶠ τ in 𝓝 (0 : ℂ), e x₀ + τ * c₀ ∈ e.target :=
    hsc.eventually (extChartAt_target_mem_nhds' hex)
  have hev2 : ∀ᶠ τ in 𝓝 (0 : ℂ), e.symm (e x₀ + τ * c₀) ∈
      {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a₀).source ∧
        (g • y).val ∈ (R.atlas.A b₀).source} :=
    hsymc.eventually (hopen.mem_nhds ⟨ha₀, hb₀⟩)
  have hev3 : ∀ᶠ τ in 𝓝 (0 : ℂ), e.symm (e x₀ + τ * c₀) ∈ Bᶜ :=
    hsymc.eventually hBc
  filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, nhdsWithin_le_nhds hev3,
    self_mem_nhdsWithin] with τ h1 h2 h3 h4
  set y := e.symm (e x₀ + τ * c₀)
  have hy : y ∈ e.source := e.map_target h1
  have hyx : y ≠ x₀ := by
    intro hyx
    have := e.right_inv h1
    rw [show e.symm (e x₀ + τ * c₀) = y from rfl, hyx] at this
    have h5 : τ * c₀ = 0 := by linear_combination -this
    exact h4 (mul_eq_zero.mp h5 |>.resolve_right hc₀)
  have hyS : y.val.2 ∉ S ∧ g • y.val.2 ∉ S := by
    constructor
    · intro hS
      exact h3 ⟨⟨y.val.2, Or.inl hS, b66g_fibre_mk R t y⟩, hyx⟩
    · intro hS
      exact h3 ⟨⟨y.val.2, Or.inr ⟨g • y.val.2, hS, inv_smul_smul g _⟩,
        b66g_fibre_mk R t y⟩, hyx⟩
  obtain ⟨hyan, _, hD⟩ := b66g_slice_chart R t a₀ x₀ y hy h2.1
  have hey : e y = e x₀ + τ * c₀ := e.right_inv h1
  have hdΦ : deriv (fun σ => hh (e x₀ + σ * c₀)) τ = deriv hh (e x₀ + τ * c₀) * c₀ := by
    rw [hey] at hyan
    have hs : HasDerivAt (fun σ : ℂ => e x₀ + σ * c₀) c₀ τ := by
      simpa using ((hasDerivAt_id τ).mul_const c₀).const_add (e x₀)
    exact (hyan.differentiableAt.hasDerivAt.comp τ hs).deriv
  change b4cov_coef (b66g_omegaForm R t g v V P) x₀ c₀
    (e x₀ + b4cov_lineEquiv (Module.finrank_self ℂ) τ) = _
  rw [b66g_lineEquiv_apply τ]
  unfold b4cov_coef
  change b66g_omegaForm R t g v V P ⟨y, b4cov_vec x₀ y c₀⟩ = _
  refine (b66g_omegaForm_apply R t h g S v hv V hV hP y hyS.1 hyS.2 a₀ b₀ h2.1 h2.2
    (b4cov_vec x₀ y c₀)).trans ?_
  have hk : b66g_sliceD R t a₀ y (b4cov_vec x₀ y c₀) = deriv hh (e x₀ + τ * c₀) * c₀ := by
    refine (hD _).trans ?_
    rw [b66g_chartD_vec R t x₀ y hy, hey]
  rw [hk, hdΦ]
  rfl

theorem b66g_omegaForm_res (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hVa : ∀ a b, AnalyticOnNhd ℂ (V a b) (b66k_refinementDomain R t g a b))
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2)
    (x₀ : rf8_fibre R.C t) :
    MeromorphicAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_omegaForm R t g v V P) x₀) 0 ∧
    TauCeti.Contour.residue
      (HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_omegaForm R t g v V P) x₀) 0 =
      TauCeti.Contour.residue (b66g_omega R t g v V P x₀.val (g • x₀).val)
        (R.atlas.A x₀.val x₀.val).2 := by
  have hloc := b66g_omegaForm_loc R t h g S v hv V hV hP x₀
  set e := extChartAt 𝓘(ℂ, ℂ) x₀
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set hh := b66g_slice R t x₀.val ∘ e.symm
  set Φ : ℂ → ℂ := fun σ => hh (e x₀ + σ * c₀)
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have := (b4cov_lineEquiv (Module.finrank_self ℂ)).injective (h0.trans (map_zero _).symm)
    exact one_ne_zero this
  have ha₀ : x₀.val ∈ (R.atlas.A x₀.val).source := (R.atlas.hA x₀.val).1
  obtain ⟨hhan, hhd, _⟩ := b66g_slice_chart R t x₀.val x₀ x₀ (mem_extChartAt_source x₀) ha₀
  have hs : HasDerivAt (fun σ : ℂ => e x₀ + σ * c₀) c₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c₀).const_add (e x₀)
  have hsa : AnalyticAt ℂ (fun σ : ℂ => e x₀ + σ * c₀) 0 := by fun_prop
  have hh0 : (fun σ : ℂ => e x₀ + σ * c₀) 0 = e x₀ := by simp
  have hhan' : AnalyticAt ℂ hh ((fun σ : ℂ => e x₀ + σ * c₀) 0) := by
    rw [hh0]
    exact hhan
  have hΦ : AnalyticAt ℂ Φ 0 := AnalyticAt.comp (f := fun σ : ℂ => e x₀ + σ * c₀) hhan' hsa
  have hΦd : deriv Φ 0 ≠ 0 := by
    change deriv (hh ∘ fun σ : ℂ => e x₀ + σ * c₀) 0 ≠ 0
    rw [(hhan'.differentiableAt.hasDerivAt.comp 0 hs).deriv]
    simp only [zero_mul, add_zero]
    exact mul_ne_zero hhd hc₀
  have hΦ0 : Φ 0 = (R.atlas.A x₀.val x₀.val).2 := by
    simp only [Φ, hh, zero_mul, add_zero, Function.comp_apply,
      e.left_inv (mem_extChartAt_source x₀)]
    rfl
  have hgx : (g • x₀).val ∈ (R.atlas.A (g • x₀).val).source := (R.atlas.hA (g • x₀).val).1
  have hz : (R.atlas.A x₀.val x₀.val).2 ∈ b66k_refinementDomain R t g x₀.val (g • x₀).val := by
    have := b66g_refinement_point R t g x₀.val (g • x₀).val x₀.val.2
      ((b66g_mem_source R t _ x₀).mp ha₀) hgx
    rwa [← b66g_fibre_val R t x₀] at this
  have hm := b66g_omega_mero R t g v hmero V hVa hP x₀.val (g • x₀).val _ hz
  rw [← hΦ0] at hm
  have hcm : MeromorphicAt (fun τ => b66g_omega R t g v V P x₀.val (g • x₀).val (Φ τ) *
      deriv Φ τ) 0 :=
    (hm.comp_analyticAt hΦ).mul hΦ.deriv.meromorphicAt
  refine ⟨hcm.congr hloc.symm, ?_⟩
  rw [TauCeti.Contour.residue_congr_nhdsNE hloc, ← hΦ0]
  exact b66g_residue_comp hΦ hΦd hm

theorem b66g_omegaForm_lin (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (g : b4b_Group)
    (v : b66k_Index R → ℂ → ℂ) (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (P : b66g_Coeff R) (x : rf8_fibre R.C t) (c u w : ℂ) :
    b66g_omegaForm R t g v V P ⟨x, c * u + w⟩ =
      c * b66g_omegaForm R t g v V P ⟨x, u⟩ + b66g_omegaForm R t g v V P ⟨x, w⟩ := by
  unfold b66g_omegaForm
  simp only
  rw [b66g_clm_apply (b66g_sliceD R t x.val x) (c * u + w),
    b66g_clm_apply (b66g_sliceD R t x.val x) u, b66g_clm_apply (b66g_sliceD R t x.val x) w]
  ring

/-- The fibre point over a retained surface point. -/
def b66g_pt (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) : R.C ↪ rf8_fibre R.C t where
  toFun x := ⟨(t, x), rfl⟩
  inj' _ _ hxy := congrArg (fun p : rf8_fibre R.C t => p.val.2) hxy

theorem b66g_omega_residue_sum (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hVa : ∀ a b, AnalyticOnNhd ℂ (V a b) (b66k_refinementDomain R t g a b))
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2) :
    ∑ x ∈ S ∪ S.image (fun x => g⁻¹ • x), TauCeti.Contour.residue
      (b66g_omega R t g v V P (t, x) (t, g • x)) (R.atlas.A (t, x) (t, x)).2 = 0 := by
  set θ := b66g_omegaForm R t g v V P
  have hres := b66g_omegaForm_res R t h g S v hmero hv V hVa hV hP
  have hlin : HurwitzPrymRR_IsLinear θ := fun x c u w => b66g_omegaForm_lin R t g v V P x c u w
  let w : b4c_MeroForm ℂ (rf8_fibre R.C t) (Module.finrank_self ℂ) :=
    ⟨θ, hlin, fun x => (hres x).1⟩
  have hsum := b4c_residue_sum (Module.finrank_self ℂ) w
  set F := S ∪ S.image (fun x => g⁻¹ • x)
  have hsupp : Function.support (fun x => b4c_res (hE := Module.finrank_self ℂ)
      (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) x) ⊆ ↑(F.map (b66g_pt R t)) := by
    intro p hp
    by_contra hnot
    apply hp
    have hpF : p.val.2 ∉ F := by
      intro hm
      apply hnot
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p.val.2, hm, ?_⟩)
      exact b66g_fibre_mk R t p
    have h1 : p.val.2 ∉ S := fun hS => hpF (Finset.mem_union_left _ hS)
    have h2 : g • p.val.2 ∉ S := fun hS => hpF (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨g • p.val.2, hS, inv_smul_smul g _⟩))
    change TauCeti.Contour.residue (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p) 0 = 0
    rw [(hres p).2]
    apply TauCeti.Contour.residue_eq_zero_of_analyticAt
    have ha : p.val ∈ (R.atlas.A p.val).source := (R.atlas.hA p.val).1
    have hb : (g • p).val ∈ (R.atlas.A (g • p).val).source := (R.atlas.hA (g • p).val).1
    have han := b66g_omega_analytic R t g S v hreg V hVa hP p.val (g • p).val p.val.2 h1 h2
      ((b66g_mem_source R t _ p).mp ha) hb
    rwa [← b66g_fibre_val R t p] at han
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map] at hsum
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun x _ => ?_
  exact ((hres (b66g_pt R t x)).2).symm

theorem b66g_vertical_self (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (b : b66k_Index R) (x : R.C) (hb : (t, x) ∈ (R.atlas.A b).source) :
    b66k_vertical R t b b x = 1 := by
  have hu : R.atlas.A b (t, x) ∈ (R.atlas.A b).target := (R.atlas.A b).map_source hb
  have he : b66k_transition R b b =ᶠ[𝓝 (R.atlas.A b (t, x))] Prod.snd := by
    filter_upwards [(R.atlas.A b).open_target.mem_nhds hu] with u hu'
    change (R.atlas.A b ((R.atlas.A b).symm u)).2 = u.2
    rw [(R.atlas.A b).right_inv hu']
  unfold b66k_vertical
  rw [he.fderiv_eq, fderiv_snd]
  rfl

theorem b66g_pull_chart (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2) (g : b4b_Group) (a b : b66k_Index R)
    (y : R.C) (hb : (t, y) ∈ (R.atlas.A b).source) (ha : (t, g • y) ∈ (R.atlas.A a).source) :
    b66g_pull R t 2 g P b y =
      P a (g • y) * deriv (b66k_deckCoordinate R t g b a) (R.atlas.A b (t, y)).2 ^ 2 := by
  obtain ⟨_, hPl, _⟩ := b66g_forms_spec R t 2 hP
  have hc : (t, g • y) ∈ (R.atlas.A (t, g • y)).source := (R.atlas.hA _).1
  have hch := b66g_deck_chain R t g b a b (t, g • y) y hb hb ha hc
  rw [b66g_vertical_self R t b y hb, mul_one] at hch
  change (if (t, y) ∈ (R.atlas.A b).source then P (t, g • y) (g • y) *
    deriv (b66k_deckCoordinate R t g b (t, g • y)) (R.atlas.A b (t, y)).2 ^ 2 else 0) = _
  rw [ite_eq_left hb, hch, hPl a (t, g • y) (g • y) ha hc]
  ring

theorem b66g_residueSum_extend (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S T : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hST : S ⊆ T) :
    b66g_residueSum R t T v q = b66g_residueSum R t S v q := by
  obtain ⟨hqa, _, _⟩ := b66g_forms_spec R t m hq
  unfold b66g_residueSum
  symm
  refine Finset.sum_subset hST fun x _ hx => ?_
  have hxa : (t, x) ∈ (R.atlas.A (t, x)).source := (R.atlas.hA _).1
  have hdom : (R.atlas.A (t, x) (t, x)).2 ∈ b66k_domain R t (t, x) := by
    show (t.val, (R.atlas.A (t, x) (t, x)).2) ∈ (R.atlas.A (t, x)).target
    rw [← (b66g_chart_slice R t (t, x) x hxa).1]
    exact (R.atlas.A (t, x)).map_source hxa
  apply TauCeti.Contour.residue_eq_zero_of_analyticAt
  refine (hreg (t, x) _ hdom ?_).mul (hqa (t, x) _ hdom)
  rw [(b66g_chart_slice R t (t, x) x hxa).2]
  exact hx

theorem b66g_residue_pull_inv (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (g : b4b_Group) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (V : b66k_Index R → b66k_Index R → ℂ → ℂ)
    (hVa : ∀ a b, AnalyticOnNhd ℂ (V a b) (b66k_refinementDomain R t g a b))
    (hV : ∀ (a b c d : b66k_Index R) (x : R.C),
        (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A c).source →
        (t, g • x) ∈ (R.atlas.A b).source →
        (t, g • x) ∈ (R.atlas.A d).source →
        b66k_cocycle R t h b d (g • x) -
          deriv (b66k_deckCoordinate R t g c d) (R.atlas.A c (t, x)).2 *
            b66k_cocycle R t h a c x =
          b66k_vertical R t b d (g • x) * V a b (R.atlas.A a (t, x)).2 -
            V c d (R.atlas.A c (t, x)).2)
    {P : b66g_Coeff R} (hP : P ∈ b66g_forms R t 2)
    (hPg : b66g_pull R t 2 g⁻¹ P ∈ b66g_forms R t 2) :
    b66g_residueSum R t S v (b66g_pull R t 2 g⁻¹ P) = b66g_residueSum R t S v P := by
  obtain ⟨hPa, _, _⟩ := b66g_forms_spec R t 2 hP
  obtain ⟨hQa, _, _⟩ := b66g_forms_spec R t 2 hPg
  set Q := b66g_pull R t 2 g⁻¹ P
  set F := S ∪ S.image (fun x => g⁻¹ • x)
  have hzero := b66g_omega_residue_sum R t h g S v hmero hreg hv V hVa hV hP
  have hterm : ∀ x : R.C, TauCeti.Contour.residue
      (b66g_omega R t g v V P (t, x) (t, g • x)) (R.atlas.A (t, x) (t, x)).2 =
      TauCeti.Contour.residue (fun w => v (t, g • x) w *
        Q (t, g • x) ((R.atlas.A (t, g • x)).symm (t.val, w)).2)
        (R.atlas.A (t, g • x) (t, g • x)).2 -
      TauCeti.Contour.residue (fun z => v (t, x) z *
        P (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2) (R.atlas.A (t, x) (t, x)).2 := by
    intro x
    set a : b66k_Index R := (t, x)
    set b : b66k_Index R := (t, g • x)
    have ha : (t, x) ∈ (R.atlas.A a).source := (R.atlas.hA a).1
    have hb : (t, g • x) ∈ (R.atlas.A b).source := (R.atlas.hA b).1
    set z₀ := (R.atlas.A a (t, x)).2
    set D := b66k_deckCoordinate R t g a b
    have hz := b66g_refinement_point R t g a b x ha hb
    have hDa := b66k_deckCoordinate_analytic R t g a b z₀ hz
    have hne := b66g_deck_ne R t g a b z₀ hz
    have hDz : D z₀ = (R.atlas.A b (t, g • x)).2 := b66g_deck_value R t g a b x ha
    have hDdom : D z₀ ∈ b66k_domain R t b := (b66g_deck_inverse R t g a b z₀ hz).1.1
    set f1 : ℂ → ℂ := fun z => v b (D z) / deriv D z * P a ((R.atlas.A a).symm (t.val, z)).2
    set f2 : ℂ → ℂ := fun z => v a z * P a ((R.atlas.A a).symm (t.val, z)).2
    set f3 : ℂ → ℂ := fun z => V a b z / deriv D z * P a ((R.atlas.A a).symm (t.val, z)).2
    have hsplit : b66g_omega R t g v V P a b = f1 - f2 - f3 := by
      funext z
      simp only [b66g_omega, b66g_pulled, f1, f2, f3, Pi.sub_apply, D]
      ring
    have hPz := (hPa a z₀ hz.1).meromorphicAt
    have hm1 : MeromorphicAt f1 z₀ :=
      ((((hmero b _ hDdom).comp_analyticAt hDa).div hDa.deriv.meromorphicAt)).mul hPz
    have hm2 : MeromorphicAt f2 z₀ := (hmero a z₀ hz.1).mul hPz
    have ha3 : AnalyticAt ℂ f3 z₀ := ((hVa a b z₀ hz).div hDa.deriv hne).mul (hPa a z₀ hz.1)
    rw [hsplit, TauCeti.Contour.residue_sub (hm1.sub hm2) ha3.meromorphicAt,
      TauCeti.Contour.residue_sub hm1 hm2, TauCeti.Contour.residue_eq_zero_of_analyticAt ha3,
      sub_zero]
    congr 1
    set Fb : ℂ → ℂ := fun w => v b w * Q b ((R.atlas.A b).symm (t.val, w)).2
    have hFm : MeromorphicAt Fb (D z₀) := (hmero b _ hDdom).mul (hQa b _ hDdom).meromorphicAt
    rw [← hDz, ← b66g_residue_comp hDa hne hFm]
    apply TauCeti.Contour.residue_congr_nhdsNE
    apply nhdsWithin_le_nhds
    filter_upwards [b66g_refinement_eventually R t g a b z₀ hz] with z hzz
    obtain ⟨hDzz, _, hinv⟩ := b66g_deck_inverse R t g a b z hzz
    have hxz := b66k_inverse_slice R t a z hzz.1
    set y := ((R.atlas.A a).symm (t.val, z)).2
    have hya : (t, y) ∈ (R.atlas.A a).source := by
      rw [hxz]
      exact (R.atlas.A a).map_target hzz.1
    have hyz : (R.atlas.A a (t, y)).2 = z := by rw [hxz, (R.atlas.A a).right_inv hzz.1]
    have hgy : (t, g • y) ∈ (R.atlas.A b).source := hzz.2
    have hDy : D z = (R.atlas.A b (t, g • y)).2 := by
      rw [← hyz]
      exact b66g_deck_value R t g a b y hya
    have hsy : ((R.atlas.A b).symm (t.val, D z)).2 = g • y := by
      rw [hDy]
      exact (b66g_chart_slice R t b (g • y) hgy).2
    have hpc := b66g_pull_chart R t hP g⁻¹ a b (g • y) hgy (by rwa [inv_smul_smul])
    rw [inv_smul_smul] at hpc
    have hpc' : Q b (g • y) = P a y *
        deriv (b66k_deckCoordinate R t g⁻¹ b a) (R.atlas.A b (t, g • y)).2 ^ 2 := hpc
    have hne' := b66g_deck_ne R t g a b z hzz
    simp only [Fb, f1]
    rw [hsy, hpc', ← hDy]
    have hinv' : deriv (b66k_deckCoordinate R t g⁻¹ b a) (D z) = (deriv D z)⁻¹ :=
      eq_inv_of_mul_eq_one_left hinv
    rw [hinv']
    simp only [D] at hne' ⊢
    field_simp
    rfl
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ F) => hterm x
  rw [Finset.sum_sub_distrib] at hsum
  rw [hzero] at hsum
  have h1 : ∑ x ∈ F, TauCeti.Contour.residue (fun z => v (t, x) z *
      P (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2) (R.atlas.A (t, x) (t, x)).2 =
      b66g_residueSum R t S v P :=
    b66g_residueSum_extend R t S F v hreg hP Finset.subset_union_left
  have h2 : ∑ x ∈ F, TauCeti.Contour.residue (fun w => v (t, g • x) w *
      Q (t, g • x) ((R.atlas.A (t, g • x)).symm (t.val, w)).2)
        (R.atlas.A (t, g • x) (t, g • x)).2 = b66g_residueSum R t S v Q := by
    have hinj : Set.InjOn (fun x : R.C => g • x) ↑F := fun x _ y _ hxy => smul_left_cancel g hxy
    rw [← b66g_residueSum_extend R t S (F.image (fun x => g • x)) v hreg hPg ?_]
    · unfold b66g_residueSum
      rw [Finset.sum_image hinj]
    · intro y hy
      refine Finset.mem_image.mpr ⟨g⁻¹ • y, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨y, hy, rfl⟩), smul_inv_smul g y⟩
  rw [h1, h2] at hsum
  exact sub_eq_zero.mp hsum.symm

theorem b66g_residueSum_smul (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ) (c : ℂ) (q : b66g_Coeff R) :
    b66g_residueSum R t S v (c • q) = c * b66g_residueSum R t S v q := by
  unfold b66g_residueSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← TauCeti.Contour.residue_const_mul]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem b66g_residueSum_sum (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    {ι : Type} (s : Finset ι) (q : ι → b66g_Coeff R) (hq : ∀ i, q i ∈ b66g_forms R t 2) :
    b66g_residueSum R t S v (∑ i ∈ s, q i) = ∑ i ∈ s, b66g_residueSum R t S v (q i) := by
  unfold b66g_residueSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hxa : (t, x) ∈ (R.atlas.A (t, x)).source := (R.atlas.hA _).1
  have hdom : (R.atlas.A (t, x) (t, x)).2 ∈ b66k_domain R t (t, x) := by
    show (t.val, (R.atlas.A (t, x) (t, x)).2) ∈ (R.atlas.A (t, x)).target
    rw [← (b66g_chart_slice R t (t, x) x hxa).1]
    exact (R.atlas.A (t, x)).map_source hxa
  have hm : ∀ i ∈ s, MeromorphicAt (fun z => v (t, x) z *
      q i (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2) (R.atlas.A (t, x) (t, x)).2 :=
    fun i _ => (hmero (t, x) _ hdom).mul
      ((b66g_forms_spec R t 2 (hq i)).1 (t, x) _ hdom).meromorphicAt
  rw [← TauCeti.Contour.residue_sum s hm]
  congr 1
  funext z
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]

theorem b66g_invariant_primitive_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (h : Fin 10 → ℂ) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66k_cocycle R t h a b x = b66k_boundary R t v a b x)
    (q r : b66g_primitiveForms R t) :
    ∃ Q : b66g_forms R t 2,
      Q.val = b66g_average R t (b66g_product R q.val r.val) ∧
      (∀ g : b4b_Group, b66g_pull R t 2 g Q.val = Q.val) ∧
      b66g_residueSum R t S v Q.val =
        b66g_residueSum R t S v (b66g_product R q.val r.val) := by
  have hq : q.val ∈ b66g_forms R t 1 := (Submodule.mem_inf.mp q.property).1
  have hr : r.val ∈ b66g_forms R t 1 := (Submodule.mem_inf.mp r.property).1
  obtain ⟨hmem, hinv⟩ := b66g_average_product R t hq hr
  refine ⟨⟨_, hmem⟩, rfl, hinv, ?_⟩
  set P := b66g_product R q.val r.val
  have hP : P ∈ b66g_forms R t 2 := (b66g_cup_aux R t).2 ⟨_, hq⟩ ⟨_, hr⟩
  have hPg : ∀ g : b4b_Group, b66g_pull R t 2 g P ∈ b66g_forms R t 2 := fun g => by
    rw [b66g_pull_product]
    exact (b66g_cup_aux R t).2 ⟨_, b66g_pull_one_mem R t hq g⟩ ⟨_, b66g_pull_one_mem R t hr g⟩
  have heach : ∀ g : b4b_Group, b66g_residueSum R t S v (b66g_pull R t 2 g P) =
      b66g_residueSum R t S v P := by
    intro g
    obtain ⟨V, hVa, hV⟩ := b66k_deck_invariant R t h g⁻¹
    have := b66g_residue_pull_inv R t h g⁻¹ S v hmero hreg hv V hVa hV hP
      (by rw [inv_inv]; exact hPg g)
    rwa [inv_inv] at this
  change b66g_residueSum R t S v (b66g_average R t P) = _
  rw [b66g_average_apply, b66g_residueSum_smul,
    b66g_residueSum_sum R t S v hmero Finset.univ _ hPg]
  simp only [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card b4b_Group : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  rfl

section B66gMittagLeffler
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
attribute [local instance] b3Forms_isManifold_real

theorem b66g_principalClass_top [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (x₀ : C) : ∃ m : ℕ, LinearMap.range (RiemannRochAna_principalClassLinear
      (Module.finrank_self ℂ) (Finsupp.single x₀ (m : ℤ)) : _ →ₗ[ℂ] b4c_Dolbeault01 ℂ C) = ⊤ := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨m, hm⟩ := RiemannRochAna_exists_single_holResidueKernel_bot (C := C) hE x₀
  refine ⟨m, ?_⟩
  set D : C →₀ ℤ := Finsupp.single x₀ (m : ℤ)
  have hD : ∀ y, 0 ≤ D y := by
    intro y
    simp only [D, Finsupp.single_apply]
    split_ifs <;> positivity
  have : Module.Finite ℂ (b4c_Dolbeault01 ℂ C) := (b4c_dolbeault_finite_aux (E := ℂ) (C := C) hE).1
  have h1 := RiemannRochAna_principalResidue_rank_add_holKernel (C := C) hE D
  rw [hm, finrank_bot, add_zero] at h1
  have hk := RiemannRochAna_principalClass_kernel_eq_residueKernel_effective hE D hD x₀
  have hc := (RiemannRochAna_principalClassLinear hE D).finrank_range_add_finrank_ker
  have hr := (RiemannRochAna_principalResidueLinear hE D).finrank_range_add_finrank_ker
  rw [hk] at hc
  apply Submodule.eq_top_of_finrank_eq
  rw [(b4c_dolbeault_finite_aux (E := ℂ) (C := C) hE).2]
  omega

theorem b66g_mittagLeffler [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (γ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) (hγ : γ ∈ b4c_Smooth01 ℂ C) (x₀ : C) :
    ∃ F P : C → ℂ, ∃ N : ℕ, ∃ c : Fin N → ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F ∧
      (∀ y, y ≠ x₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P y) ∧
      (∀ y, y ≠ x₀ → ∀ v : ℂ, b4c_dbar ℂ C (F + P) ⟨y, v⟩ = γ ⟨y, v⟩) ∧
      (∀ᶠ y in 𝓝 x₀, ∀ v : ℂ, b4c_dbar ℂ C F ⟨y, v⟩ = γ ⟨y, v⟩) ∧
      P =ᶠ[𝓝 x₀] fun y => ∑ n, c n /
        RiemannRochAna_coordinate (Module.finrank_self ℂ) x₀ y ^ ((n : ℕ) + 1) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨m, hm⟩ := b66g_principalClass_top (C := C) x₀
  set D : C →₀ ℤ := Finsupp.single x₀ (m : ℤ)
  let g : b4c_Smooth01 ℂ C := ⟨γ, hγ⟩
  have hg : (Submodule.mkQ _ g : b4c_Dolbeault01 ℂ C) ∈
      LinearMap.range (RiemannRochAna_principalClassLinear hE D) := by
    rw [hm]
    trivial
  obtain ⟨c', hc'⟩ := hg
  have hdiff : g - RiemannRochAna_principalObstructionLinear hE D c' ∈
      (Submodule.span ℂ (b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)))).comap
        (b4c_Smooth01 ℂ C).subtype := by
    rw [← Submodule.Quotient.eq]
    exact hc'.symm
  have hmem : γ - (RiemannRochAna_principalObstructionLinear hE D c').1 ∈
      b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)) := by
    rw [← b4c_dbar_image_eq hE]
    exact hdiff
  obtain ⟨F, hF, hFd⟩ := hmem
  have hsupp : ∀ i : D.support, i.1 = x₀ := by
    intro i
    have := Finsupp.support_single_subset i.2
    simpa using this
  refine ⟨F, RiemannRochAna_principalScalar hE D c', ?_⟩
  have hoff : ∀ y, y ≠ x₀ → y ∉ D.support := fun y hy hyD => hy (hsupp ⟨y, hyD⟩)
  have hP : ∀ y, y ≠ x₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (RiemannRochAna_principalScalar hE D c') y := fun y hy =>
    RiemannRochAna_principalScalar_smooth_off_support hE D c' y (hoff y hy)
  have hdF : ∀ q, b4c_dbar ℂ C F q = γ q - (RiemannRochAna_principalObstructionLinear hE D c').1 q :=
    fun q => congrFun hFd q
  have hnear : ∀ᶠ y in 𝓝 x₀, ∀ v : ℂ,
      (RiemannRochAna_principalObstructionLinear hE D c').1 ⟨y, v⟩ = 0 := by
    have hall : ∀ᶠ y in 𝓝 x₀, ∀ (i : D.support) (n : Fin (Int.toNat (D i.1))) (v : ℂ),
        RiemannRochAna_principalObstructionPow hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n ⟨y, v⟩ = 0 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro n
      have h := RiemannRochAna_principalObstructionPow_zero_germ hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n (RiemannRochAna_divisorCutoff_spec hE D i).2.1
      have hx : (i : C) = x₀ := hsupp i
      exact hx ▸ h
    filter_upwards [hall] with y hy v
    rw [RiemannRochAna_principalObstructionLinear_apply]
    simp only [hy, mul_zero, Finset.sum_const_zero]
  by_cases hx : x₀ ∈ D.support
  · let i : D.support := ⟨x₀, hx⟩
    refine ⟨Int.toNat (D x₀), c' i, hF, hP, fun y hy v => ?_, ?_, ?_⟩
    · have hFm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y := (hF y).mdifferentiableAt (by simp)
      have hPm := (hP y hy).mdifferentiableAt (by simp)
      rw [RiemannRochAna_dbar_add_at _ _ y hFm hPm v, hdF,
        RiemannRochAna_principalScalar_dbar hE D c' y (hoff y hy) v]
      ring
    · filter_upwards [hnear] with y hy v
      rw [hdF, hy v, sub_zero]
    · exact RiemannRochAna_principalScalar_germ hE D c' i
  · have hzero : RiemannRochAna_principalScalar hE D c' = 0 := by
      funext y
      apply Finset.sum_eq_zero
      intro i _
      exact absurd (hsupp i ▸ i.2) hx
    refine ⟨0, Fin.elim0, hF, hP, fun y hy v => ?_, ?_, ?_⟩
    · rw [hzero, add_zero, hdF]
      have := RiemannRochAna_principalScalar_dbar hE D c' y (hoff y hy) v
      rw [hzero] at this
      rw [← this]
      have h0 := RiemannRochAna_dbar_const_germ (E := ℂ) (C := C) (u := (0 : C → ℂ)) (x := y)
        (a := 0) (Filter.EventuallyEq.refl _ _) v
      rw [h0, sub_zero]
    · filter_upwards [hnear] with y hy v
      rw [hdF, hy v, sub_zero]
    · rw [hzero]
      exact Filter.Eventually.of_forall fun y => by simp

end B66gMittagLeffler

section B66gSmoothing
attribute [local instance] b3Forms_isManifold_real

theorem b66g_scalarCycles_spec (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {u : b66k_Cochain R} (hu : u ∈ b66g_scalarCycles R t) :
    (∀ a b, AnalyticOnNhd ℂ
      (fun z => u a b ((R.atlas.A a).symm (t.val, z)).2)
      (b66k_refinementDomain R t 1 a b)) ∧
    (∀ a b x, (t, x) ∉ (R.atlas.A a).source ∩ (R.atlas.A b).source → u a b x = 0) ∧
    ∀ a b c x, (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → (t, x) ∈ (R.atlas.A c).source →
      u a c x = u b c x + u a b x := by
  induction hu using Submodule.span_induction with
  | mem u hu => exact hu
  | zero => exact ⟨fun a b z _ => analyticAt_const, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩
  | add u w _ _ hu hw =>
    refine ⟨fun a b => (hu.1 a b).add (hw.1 a b), fun a b x hx => ?_,
      fun a b c x ha hb hc => ?_⟩
    · simp only [Pi.add_apply]
      rw [hu.2.1 a b x hx, hw.2.1 a b x hx, add_zero]
    · simp only [Pi.add_apply]
      rw [hu.2.2 a b c x ha hb hc, hw.2.2 a b c x ha hb hc]
      ring
  | smul k u _ hu =>
    refine ⟨fun a b => (hu.1 a b).const_smul (c := k), fun a b x hx => ?_,
      fun a b c x ha hb hc => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hu.2.1 a b x hx, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hu.2.2 a b c x ha hb hc]
      ring

theorem b66g_inv_slice (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (y : rf8_fibre R.C t) (hy : y.val ∈ (R.atlas.A a).source) :
    ((R.atlas.A a).symm (t.val, b66g_slice R t a y)).2 = y.val.2 := by
  change ((R.atlas.A a).symm (t.val, (R.atlas.A a y.val).2)).2 = _
  rw [← b66g_slice_value R t a y hy, (R.atlas.A a).left_inv hy]

theorem b66g_slice_domain (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (y : rf8_fibre R.C t) (hy : y.val ∈ (R.atlas.A a).source) :
    b66g_slice R t a y ∈ b66k_domain R t a := by
  change (t.val, (R.atlas.A a y.val).2) ∈ (R.atlas.A a).target
  rw [← b66g_slice_value R t a y hy]
  exact (R.atlas.A a).map_source hy

theorem b66g_open_source (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
  (R.atlas.A a).open_source.preimage continuous_subtype_val

theorem b66g_cochain_holo (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : b66k_Cochain R) (c b : b66k_Index R)
    (hu : AnalyticOnNhd ℂ (fun z => u c b ((R.atlas.A c).symm (t.val, z)).2)
      (b66k_refinementDomain R t 1 c b))
    (y : rf8_fibre R.C t) (hc : y.val ∈ (R.atlas.A c).source)
    (hb : y.val ∈ (R.atlas.A b).source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : rf8_fibre R.C t => u c b y.val.2) y := by
  have hz : b66g_slice R t c y ∈ b66k_refinementDomain R t 1 c b := by
    refine ⟨b66g_slice_domain R t c y hc, ?_⟩
    rw [b66g_inv_slice R t c y hc, one_smul, ← b66g_fibre_val R t y]
    exact hb
  have han := hu _ hz
  have hF : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z => u c b ((R.atlas.A c).symm (t.val, z)).2) (b66g_slice R t c y) :=
    han.contDiffAt.contMDiffAt
  apply (hF.comp y (b66g_slice_contMDiffAt R t c y hc)).congr_of_eventuallyEq
  filter_upwards [(b66g_open_source R t c).mem_nhds hc] with y' hy'
  simp only [Function.comp_apply, b66g_inv_slice R t c y' hy']

/-- Partition-of-unity splitting of a scalar cochain. -/
def b66g_tau (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (s : b66k_Cochain R) (b : b66k_Index R) (y : rf8_fibre R.C t) : ℂ :=
  -∑ᶠ c, ρ c y • s c b y.val.2

theorem b66g_tau_smooth (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (b : b66k_Index R)
    (y : rf8_fibre R.C t) (hb : y.val ∈ (R.atlas.A b).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b66g_tau R t ρ s b) y := by
  have hsa := (b66g_scalarCycles_spec R t hs).1
  apply ContMDiffAt.neg
  apply ρ.contMDiffAt_finsum
  intro c hc
  exact (b3A_contMDiffWithinAt_real
    (b66g_cochain_holo R t s c b (hsa c b) y (hρ c hc) hb)).of_le (by simp)

theorem b66g_tau_sub (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (a b : b66k_Index R)
    (y : rf8_fibre R.C t) (ha : y.val ∈ (R.atlas.A a).source)
    (hb : y.val ∈ (R.atlas.A b).source) :
    b66g_tau R t ρ s a y - b66g_tau R t ρ s b y = s a b y.val.2 := by
  have hlaw := (b66g_scalarCycles_spec R t hs).2.2
  have hfin : (Function.support fun c => ρ c y).Finite := ρ.locallyFinite.point_finite y
  have hf1 : (Function.support fun c => ρ c y • s c a y.val.2).Finite :=
    hfin.subset fun c hc => by
      simp only [Function.mem_support] at hc ⊢
      exact fun h => hc (by rw [h, zero_smul])
  have hf2 : (Function.support fun c => ρ c y • s c b y.val.2).Finite :=
    hfin.subset fun c hc => by
      simp only [Function.mem_support] at hc ⊢
      exact fun h => hc (by rw [h, zero_smul])
  have hterm : ∀ c, ρ c y • s c b y.val.2 - ρ c y • s c a y.val.2 =
      ρ c y • s a b y.val.2 := by
    intro c
    by_cases h0 : ρ c y = 0
    · simp [h0]
    · have hyc : y.val ∈ (R.atlas.A c).source :=
        hρ c (subset_tsupport _ (Function.mem_support.mpr h0))
      rw [← smul_sub]
      congr 1
      rw [b66g_fibre_val R t y] at ha hb hyc
      rw [hlaw c a b y.val.2 hyc ha hb]
      ring
  unfold b66g_tau
  rw [neg_sub_neg, ← finsum_sub_distrib hf2 hf1]
  simp only [hterm]
  rw [← finsum_smul, ρ.sum_eq_one (mem_univ y), one_smul]

/-- The glued conjugate differential of the splitting. -/
def b66g_gamma (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (s : b66k_Cochain R) : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ :=
  fun p => b4c_dbar ℂ (rf8_fibre R.C t) (b66g_tau R t ρ s p.1.val) p

theorem b66g_gamma_local (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (b : b66k_Index R)
    (y : rf8_fibre R.C t) (hb : y.val ∈ (R.atlas.A b).source) :
    ∀ᶠ y' in 𝓝 y, ∀ v : ℂ, b66g_gamma R t ρ s ⟨y', v⟩ =
      b4c_dbar ℂ (rf8_fibre R.C t) (b66g_tau R t ρ s b) ⟨y', v⟩ := by
  have hsa := (b66g_scalarCycles_spec R t hs).1
  filter_upwards [(b66g_open_source R t b).mem_nhds hb] with y' hy' v
  have ha : y'.val ∈ (R.atlas.A y'.val).source := (R.atlas.hA y'.val).1
  have heq : b66g_tau R t ρ s y'.val =ᶠ[𝓝 y']
      b66g_tau R t ρ s b + fun y'' => s y'.val b y''.val.2 := by
    filter_upwards [(b66g_open_source R t y'.val).mem_nhds ha,
      (b66g_open_source R t b).mem_nhds hy'] with y'' h1 h2
    have := b66g_tau_sub R t ρ hρ hs y'.val b y'' h1 h2
    simp only [Pi.add_apply]
    linear_combination this
  change b4c_dbar ℂ (rf8_fibre R.C t) (b66g_tau R t ρ s y'.val) ⟨y', v⟩ = _
  rw [RiemannRochAna_dbar_congr heq v]
  have hS := b66g_cochain_holo R t s y'.val b (hsa _ _) y' ha hy'
  rw [RiemannRochAna_dbar_add_at _ _ y'
    ((b66g_tau_smooth R t ρ hρ hs b y' hy').mdifferentiableAt (by simp))
    ((b3A_contMDiffWithinAt_real hS).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      Filter.univ_mem) v,
    RiemannRochAna_dbar_holomorphic_at _ y' (hS.mdifferentiableAt (by simp)) v, add_zero]

theorem b66g_gamma_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) :
    b66g_gamma R t ρ s ∈ b4c_Smooth01 ℂ (rf8_fibre R.C t) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  refine ⟨fun p => ?_, fun x a v w => ?_⟩
  · set b := p.1.val
    have hb : p.1.val ∈ (R.atlas.A b).source := (R.atlas.hA b).1
    obtain ⟨χ, hχ, hχ1, hχs⟩ := RiemannRochAna_cutoff hE p.1
      ((b66g_open_source R t b).mem_nhds hb)
    let u : rf8_fibre R.C t → ℂ := fun y => (χ y : ℂ) * b66g_tau R t ρ s b y
    have hu : u ∈ b4c_SmoothFun ℂ (rf8_fibre R.C t) := by
      intro y
      by_cases hy : y ∈ tsupport χ
      · exact (Complex.ofRealCLM.contMDiff.comp hχ).contMDiffAt.mul
          (b66g_tau_smooth R t ρ hρ hs b y (hχs hy))
      · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        simp only [u, show χ z = 0 from hz, Complex.ofReal_zero, zero_mul]
    have hsm := RiemannRochAna_dbar_smooth (E := ℂ) (C := rf8_fibre R.C t) ⟨u, hu⟩
    apply (hsm p).congr_of_eventuallyEq
    have hbase : ∀ᶠ y' in 𝓝 p.1, ∀ v : ℂ, b66g_gamma R t ρ s ⟨y', v⟩ =
        b4c_dbar ℂ (rf8_fibre R.C t) u ⟨y', v⟩ := by
      filter_upwards [b66g_gamma_local R t ρ hρ hs b p.1 hb, hχ1.eventually_nhds]
        with y' h1 h2 v
      rw [h1 v]
      apply RiemannRochAna_dbar_congr
      filter_upwards [h2] with z hz
      simp only [u, show χ z = 1 from hz, Complex.ofReal_one, one_mul]
    have hp := (FiberBundle.continuous_proj ℂ
      (TangentSpace 𝓘(ℂ, ℂ) : rf8_fibre R.C t → Type)).continuousAt (x := p)
    filter_upwards [hp.preimage_mem_nhds hbase] with q hq
    rcases q with ⟨q1, q2⟩
    exact hq q2
  · exact RiemannRochAna_antilinear (E := ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (b66g_tau R t ρ s x.val) x) a v w

theorem b66g_pt_continuous (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_domain R t a) :
    ContinuousAt (fun w => b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2) z := by
  have hc : ContinuousAt (fun w : ℂ => (R.atlas.A a).symm (t.val, w)) z :=
    ((R.atlas.A a).continuousAt_symm hz).comp (continuous_const.prodMk continuous_id).continuousAt
  exact (b6m_coordinate mr_base R.C t).symm.continuous.continuousAt.comp
    (continuous_snd.continuousAt.comp hc)

theorem b66g_coord_analytic (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (H : rf8_fibre R.C t → ℂ) (a : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_domain R t a)
    (hH : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2)) :
    AnalyticAt ℂ (fun w => H (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) z := by
  set y₀ := b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2
  have hy₀v : y₀.val = (R.atlas.A a).symm (t.val, z) := b66k_inverse_slice R t a z hz
  have hy₀a : y₀.val ∈ (R.atlas.A a).source := by
    rw [hy₀v]
    exact (R.atlas.A a).map_target hz
  set e := extChartAt 𝓘(ℂ, ℂ) y₀
  set h := b66g_slice R t a ∘ e.symm
  obtain ⟨han, hder, _⟩ := b66g_slice_chart R t a y₀ y₀ (mem_extChartAt_source y₀) hy₀a
  have hz' : h (e y₀) = z := by
    change (R.atlas.A a (e.symm (e y₀)).val).2 = z
    rw [e.left_inv (mem_extChartAt_source y₀), hy₀v, (R.atlas.A a).right_inv hz]
  rw [← hz']
  refine (analyticAt_comp_iff_of_deriv_ne_zero han hder).mp ?_
  have hex : e y₀ ∈ e.target := e.map_source (mem_extChartAt_source y₀)
  have hU : e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source} ∈ 𝓝 (e y₀) := by
    refine inter_mem (extChartAt_target_mem_nhds' hex) ?_
    apply (continuousAt_extChartAt_symm'' hex).preimage_mem_nhds
    rw [e.left_inv (mem_extChartAt_source y₀)]
    exact (b66g_open_source R t a).mem_nhds hy₀a
  have hsym : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e y₀) :=
    (contMDiffOn_extChartAt_symm y₀ (e y₀) hex).contMDiffAt
      (extChartAt_target_mem_nhds' hex)
  have hH' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H (e.symm (e y₀)) := by
    rw [e.left_inv (mem_extChartAt_source y₀)]
    exact hH
  have hK : AnalyticAt ℂ (H ∘ e.symm) (e y₀) :=
    (contMDiffAt_iff_contDiffAt.mp (hH'.comp (e y₀) hsym)).analyticAt
  apply hK.congr
  filter_upwards [hU] with w hw
  simp only [Function.comp_apply]
  rw [b66g_inv_slice R t a (e.symm w) hw.2]
  exact congrArg H (b66g_fibre_mk R t (e.symm w)).symm

theorem b66g_split_of_ml (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (y₀ : rf8_fibre R.C t)
    (F P : rf8_fibre R.C t → ℂ) (N : ℕ) (c : Fin N → ℂ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hP : ∀ y, y ≠ y₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P y)
    (hFP : ∀ y, y ≠ y₀ → ∀ v : ℂ,
      b4c_dbar ℂ (rf8_fibre R.C t) (F + P) ⟨y, v⟩ = b66g_gamma R t ρ s ⟨y, v⟩)
    (hFnear : ∀ᶠ y in 𝓝 y₀, ∀ v : ℂ,
      b4c_dbar ℂ (rf8_fibre R.C t) F ⟨y, v⟩ = b66g_gamma R t ρ s ⟨y, v⟩)
    (hPg : P =ᶠ[𝓝 y₀] fun y => ∑ n, c n /
        RiemannRochAna_coordinate (Module.finrank_self ℂ) y₀ y ^ ((n : ℕ) + 1)) :
    (∀ a z, z ∈ b66k_domain R t a → MeromorphicAt
      (fun w => (b66g_tau R t ρ s a - (F + P)) (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) z) ∧
    (∀ a z, z ∈ b66k_domain R t a → ((R.atlas.A a).symm (t.val, z)).2 ≠ y₀.val.2 →
      AnalyticAt ℂ (fun w =>
        (b66g_tau R t ρ s a - (F + P)) (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) z) ∧
    ∀ a b x, (t, x) ∈ (R.atlas.A a).source → (t, x) ∈ (R.atlas.A b).source →
      s a b x = (b66g_tau R t ρ s a - (F + P)) (b66g_pt R t
          ((R.atlas.A a).symm (t.val, (R.atlas.A a (t, x)).2)).2) -
        (b66g_tau R t ρ s b - (F + P)) (b66g_pt R t
          ((R.atlas.A b).symm (t.val, (R.atlas.A b (t, x)).2)).2) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  let H : b66k_Index R → rf8_fibre R.C t → ℂ := fun a => b66g_tau R t ρ s a - (F + P)
  have hpt : ∀ a z, z ∈ b66k_domain R t a →
      (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2).val ∈ (R.atlas.A a).source := by
    intro a z hz
    change (t, ((R.atlas.A a).symm (t.val, z)).2) ∈ (R.atlas.A a).source
    rw [b66k_inverse_slice R t a z hz]
    exact (R.atlas.A a).map_target hz
  have hAn : ∀ a z, z ∈ b66k_domain R t a → ((R.atlas.A a).symm (t.val, z)).2 ≠ y₀.val.2 →
      AnalyticAt ℂ (fun w => H a (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) z := by
    intro a z hz hne
    apply b66g_coord_analytic R t (H a) a z hz
    set y := b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2
    have hya := hpt a z hz
    have hyne : y ≠ y₀ := fun h => hne (by rw [← h]; rfl)
    apply RiemannRochAna_analyticAt_of_dbar_germ hE (H a) y
    have hopen : IsOpen ({y' : rf8_fibre R.C t | y'.val ∈ (R.atlas.A a).source} ∩ {y₀}ᶜ) :=
      (b66g_open_source R t a).inter isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds ⟨hya, hyne⟩] with y' hy'
    have hτ := b66g_tau_smooth R t ρ hρ hs a y' hy'.1
    have hFP' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F + P) y' := (hF y').add (hP y' hy'.2)
    refine ⟨hτ.sub hFP', fun v => ?_⟩
    rw [RiemannRochAna_dbar_sub_at _ _ y' (hτ.mdifferentiableAt (by simp))
      (hFP'.mdifferentiableAt (by simp)) v, hFP y' hy'.2 v,
      ← (b66g_gamma_local R t ρ hρ hs a y' hy'.1).self_of_nhds v, sub_self]
  refine ⟨fun a z hz => ?_, hAn, fun a b x ha hb => ?_⟩
  · by_cases hne : ((R.atlas.A a).symm (t.val, z)).2 ≠ y₀.val.2
    · exact (hAn a z hz hne).meromorphicAt
    push Not at hne
    have hy : b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2 = y₀ := by
      rw [hne]
      exact b66g_fibre_mk R t y₀
    have hya : y₀.val ∈ (R.atlas.A a).source := hy ▸ hpt a z hz
    have hG1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b66g_tau R t ρ s a - F) y₀ := by
      apply RiemannRochAna_analyticAt_of_dbar_germ hE _ y₀
      filter_upwards [(b66g_open_source R t a).mem_nhds hya, hFnear,
        b66g_gamma_local R t ρ hρ hs a y₀ hya] with y' h1 h2 h3
      have hτ := b66g_tau_smooth R t ρ hρ hs a y' h1
      refine ⟨hτ.sub (hF y'), fun v => ?_⟩
      rw [RiemannRochAna_dbar_sub_at _ _ y' (hτ.mdifferentiableAt (by simp))
        ((hF y').mdifferentiableAt (by simp)) v, h2 v, h3 v, sub_self]
    have hk := RiemannRochAna_coordinate_analytic hE y₀ y₀ (mem_extChartAt_source y₀)
    have hA1 : AnalyticAt ℂ (fun w => b66g_tau R t ρ s a
        (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2) -
        F (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) z :=
      b66g_coord_analytic R t (b66g_tau R t ρ s a - F) a z hz (by rw [hy]; exact hG1)
    have hA2 : AnalyticAt ℂ (fun w => RiemannRochAna_coordinate hE y₀
        (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) z :=
      b66g_coord_analytic R t _ a z hz (by rw [hy]; exact hk)
    have hM : MeromorphicAt (fun w => (b66g_tau R t ρ s a
        (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2) -
        F (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) -
        ∑ n, c n / RiemannRochAna_coordinate hE y₀
          (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2) ^ ((n : ℕ) + 1)) z :=
      hA1.meromorphicAt.sub (MeromorphicAt.fun_sum (s := Finset.univ)
        fun n _ => (MeromorphicAt.const (c n) z).div (hA2.meromorphicAt.pow ((n : ℕ) + 1)))
    apply hM.congr
    have htend := (b66g_pt_continuous R t a z hz).tendsto
    rw [hy] at htend
    filter_upwards [nhdsWithin_le_nhds (htend.eventually hPg)] with w hw
    simp only [Pi.sub_apply, Pi.add_apply, hw]
    ring
  · change s a b x = H a (b66g_pt R t ((R.atlas.A a).symm (t.val, (R.atlas.A a (t, x)).2)).2) -
      H b (b66g_pt R t ((R.atlas.A b).symm (t.val, (R.atlas.A b (t, x)).2)).2)
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2]
    have := b66g_tau_sub R t ρ hρ hs a b (b66g_pt R t x) ha hb
    simp only [H, Pi.sub_apply, Pi.add_apply]
    change _ = s a b x at this
    linear_combination -this

theorem b66g_scalar_split (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) :
    ∃ (x₀ : R.C) (h : b66k_Index R → ℂ → ℂ),
      (∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (h a) z) ∧
      (∀ a z, z ∈ b66k_domain R t a → ((R.atlas.A a).symm (t.val, z)).2 ≠ x₀ →
        AnalyticAt ℂ (h a) z) ∧
      ∀ a b x, (t, x) ∈ (R.atlas.A a).source → (t, x) ∈ (R.atlas.A b).source →
        s a b x = h a (R.atlas.A a (t, x)).2 - h b (R.atlas.A b (t, x)).2 := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ))
    (M := rf8_fibre R.C t) isClosed_univ
    (fun c => {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A c).source})
    (fun c => b66g_open_source R t c)
    (fun y _ => mem_iUnion.mpr ⟨y.val, (R.atlas.hA y.val).1⟩)
  obtain ⟨y₀⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
  obtain ⟨F, P, N, c, hF, hP, hFP, hFnear, hPg⟩ :=
    b66g_mittagLeffler (b66g_gamma R t ρ s) (b66g_gamma_mem R t ρ hρ hs) y₀
  obtain ⟨hm, han, hsp⟩ := b66g_split_of_ml R t ρ hρ hs y₀ F P N c hF hP hFP hFnear hPg
  exact ⟨y₀.val.2, fun a w =>
    (b66g_tau R t ρ s a - (F + P)) (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2), hm, han, hsp⟩

theorem b66g_form_exists (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    ∃ q : b66g_Coeff R, q ∈ b66g_forms R t 1 ∧ q ≠ 0 := by
  have h6 := b66g_primitiveForms_finrank R t
  have hne : b66g_primitiveForms R t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h6
    norm_num at h6
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨q, (inf_le_left : b66g_primitiveForms R t ≤ b66g_forms R t 1) hq, hq0⟩

theorem b66g_vertical_ne (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (x : R.C) (ha : (t, x) ∈ (R.atlas.A a).source)
    (hb : (t, x) ∈ (R.atlas.A b).source) : b66k_vertical R t a b x ≠ 0 := by
  have hch := b66g_slice_change R t a b ⟨(t, x), rfl⟩ ha hb 1
  have hnb := b66g_slice_ne R t b ⟨(t, x), rfl⟩ hb
  rw [hch] at hnb
  exact left_ne_zero_of_mul hnb

theorem b66g_form_zero_iff (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (a : b66k_Index R)
    (y : rf8_fibre R.C t) (ha : y.val ∈ (R.atlas.A a).source) :
    q a y.val.2 = 0 ↔ q y.val y.val.2 = 0 := by
  have hb : y.val ∈ (R.atlas.A y.val).source := (R.atlas.hA y.val).1
  have ha' := (b66g_mem_source R t a y).mp ha
  have hb' := (b66g_mem_source R t y.val y).mp hb
  have hlaw := (b66g_forms_spec R t m hq).2.1 a y.val y.val.2 ha' hb'
  have hV := pow_ne_zero m (b66g_vertical_ne R t a y.val y.val.2 ha' hb')
  rw [hlaw]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hV, fun h => by rw [h, mul_zero]⟩

theorem b66g_form_dichotomy (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (y : rf8_fibre R.C t) :
    (∀ᶠ y' in 𝓝 y, q y'.val y'.val.2 = 0) ∨
      ∃ W ∈ 𝓝 y, ∀ y' ∈ W, y' ≠ y → q y'.val y'.val.2 ≠ 0 := by
  set a := y.val
  have ha : y.val ∈ (R.atlas.A a).source := (R.atlas.hA a).1
  have hf : AnalyticAt ℂ (fun z => q a ((R.atlas.A a).symm (t.val, z)).2)
      (b66g_slice R t a y) :=
    (b66g_forms_spec R t m hq).1 a _ (b66g_slice_domain R t a y ha)
  have hs := (b66g_slice_contMDiffAt R t a y ha).continuousAt.tendsto
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · left
    filter_upwards [hs.eventually h0, (b66g_open_source R t a).mem_nhds ha] with y' h1 h2
    rw [← b66g_form_zero_iff R t hq a y' h2]
    simpa only [b66g_inv_slice R t a y' h2] using h1
  · right
    refine ⟨b66g_slice R t a ⁻¹' {z | z ≠ b66g_slice R t a y →
        q a ((R.atlas.A a).symm (t.val, z)).2 ≠ 0} ∩
        {y' | y'.val ∈ (R.atlas.A a).source}, inter_mem
        (hs.eventually (eventually_nhdsWithin_iff.mp h1))
        ((b66g_open_source R t a).mem_nhds ha), fun y' hy' hne => ?_⟩
    have hsl : b66g_slice R t a y' ≠ b66g_slice R t a y := by
      intro heq
      apply hne
      apply Subtype.ext
      apply (R.atlas.A a).injOn hy'.2 ha
      rw [b66g_slice_value R t a y' hy'.2, b66g_slice_value R t a y ha]
      exact congrArg (fun z => (t.val, z)) heq
    have h := hy'.1 hsl
    rw [b66g_inv_slice R t a y' hy'.2] at h
    exact fun hz => h ((b66g_form_zero_iff R t hq a y' hy'.2).mpr hz)

theorem b66g_form_isolated (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq0 : q ≠ 0) (y : rf8_fibre R.C t) :
    ∃ W ∈ 𝓝 y, ∀ y' ∈ W, y' ≠ y → q y'.val y'.val.2 ≠ 0 := by
  let A : Set (rf8_fibre R.C t) := {y | ∀ᶠ y' in 𝓝 y, q y'.val y'.val.2 = 0}
  have hopen : IsOpen A := isOpen_iff_mem_nhds.mpr fun y hy => hy.eventually_nhds
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    rcases b66g_form_dichotomy R t hq y with h | ⟨W, hW, hiso⟩
    · exact absurd h hy
    filter_upwards [hW] with y' hy' hA'
    by_cases he : y' = y
    · exact hy (he ▸ hA')
    · exact hiso y' hy' he hA'.self_of_nhds
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hA | hA
  · rcases b66g_form_dichotomy R t hq y with h | h
    · have : y ∈ A := h
      rw [hA] at this
      exact absurd this (notMem_empty y)
    · exact h
  · exfalso
    apply hq0
    funext a x
    by_cases hax : (t, x) ∈ (R.atlas.A a).source
    · have hy : b66g_pt R t x ∈ A := hA ▸ mem_univ _
      exact (b66g_form_zero_iff R t hq a (b66g_pt R t x) hax).mpr hy.self_of_nhds
    · exact (b66g_forms_spec R t m hq).2.2 a x hax

theorem b66g_form_zeros_finite (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq0 : q ≠ 0) :
    ∃ T : Finset R.C, ∀ x, q (t, x) x = 0 → x ∈ T := by
  choose W hW hiso using b66g_form_isolated R t hq hq0
  obtain ⟨T, hT⟩ := isCompact_univ.elim_nhds_subcover W (fun y _ => hW y)
  refine ⟨T.image fun y => y.val.2, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hT.2 (mem_univ (b66g_pt R t x)))
  by_cases he : b66g_pt R t x = y
  · exact Finset.mem_image.mpr ⟨y, hy, by rw [← he]; rfl⟩
  · exact absurd hx (hiso y _ hxy he)

theorem b66g_meromorphic_splitting_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : b66k_Cochain R)
    (hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)) :
    ∃ (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ),
      (∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z) ∧
      (∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z) ∧
      ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source →
        u a b x = b66k_boundary R t v a b x := by
  obtain ⟨q, hq, hq0⟩ := b66g_form_exists R t
  obtain ⟨hqa, hql, _⟩ := b66g_forms_spec R t 1 hq
  obtain ⟨T, hT⟩ := b66g_form_zeros_finite R t hq hq0
  obtain ⟨x₀, h, hmero, hreg, hsplit⟩ := b66g_scalar_split R t (b66g_contract_mem R t hq hu)
  have hnz : ∀ a x, x ∉ T → (t, x) ∈ (R.atlas.A a).source → q a x ≠ 0 := by
    intro a x hx hax hz
    exact hx (hT x ((b66g_form_zero_iff R t hq a (b66g_pt R t x) hax).mp hz))
  refine ⟨insert x₀ T, fun a z => h a z / q a ((R.atlas.A a).symm (t.val, z)).2,
    fun a z hz => (hmero a z hz).div (hqa a z hz).meromorphicAt,
    fun a z hz hS => ?_, fun a b x hS ha hb => ?_⟩
  · rw [Finset.mem_insert, not_or] at hS
    have hax : (t, ((R.atlas.A a).symm (t.val, z)).2) ∈ (R.atlas.A a).source := by
      rw [b66k_inverse_slice R t a z hz]
      exact (R.atlas.A a).map_target hz
    exact (hreg a z hz hS.1).div (hqa a z hz) (hnz a _ hS.2 hax)
  · rw [Finset.mem_insert, not_or] at hS
    have hs := hsplit a b x ha hb
    simp only [b66g_contract] at hs
    simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
      (R.atlas.A b).source from ⟨ha, hb⟩)]
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2,
      hql a b x ha hb, pow_one]
    have hqb := hnz b x hS.2 hb
    have hV := b66g_vertical_ne R t a b x ha hb
    field_simp
    linear_combination hs

end B66gSmoothing

end HodgeLean.Foundations.Program
