module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyDefs
public import HodgeLean.Foundations.AnalyticGermLyingOver
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.DerivedSet
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.Submodule.Union
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart4

@[expose] public section


/-! # Homogeneous cone projection and vertex extension

Implication from punctured homogeneous analytic cone data to a finite pure
cover of the cone, from a pure cone to a surjective finite proper whole-cone
projection, and from such a projection to vertex analyticity, glued over the
finite cover. The six confinement and sheet interfaces and the attained
dimension projection are preserved.
-/

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

open scoped ContDiff in
/-- An analytic branch of roots through a simple root of a polynomial with analytic
coefficients. -/
private theorem adim9_root_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (p : Polynomial (E → ℂ)) (w₀ : E)
    (hp : ∀ i, AnalyticAt ℂ (p.coeff i) w₀) (t₀ : ℂ)
    (h0 : p.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) w₀) t₀ = 0)
    (h1 : p.derivative.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) w₀) t₀ ≠ 0) :
    ∃ τ : E → ℂ, AnalyticAt ℂ τ w₀ ∧ τ w₀ = t₀ ∧
      ∀ᶠ v in 𝓝 w₀, p.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) v) (τ v) = 0 := by
  set F : E × ℂ → ℂ := fun x ↦ p.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) x.1) x.2 with hFdef
  have hFsum : F = fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i x.1 * x.2 ^ i := by
    funext x
    simp only [hFdef, Polynomial.eval₂_eq_sum_range, Pi.evalRingHom_apply]
  have hF : AnalyticAt ℂ F (w₀, t₀) := by
    rw [hFsum]
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    exact ((hp i).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow i)
  have cdf : ContDiffAt ℂ ω F (w₀, t₀) := hF.contDiffAt
  set c : ℂ := p.derivative.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) w₀) t₀
  have hline : HasDerivAt (fun s : ℂ ↦ F (w₀, s)) c t₀ := by
    have h := (p.map (Pi.evalRingHom (fun _ : E ↦ ℂ) w₀)).hasDerivAt t₀
    simp only [Polynomial.derivative_map, Polynomial.eval_map] at h
    exact h
  have hcomp : HasFDerivAt (fun s : ℂ ↦ F (w₀, s))
      ((fderiv ℂ F (w₀, t₀)).comp (ContinuousLinearMap.inr ℂ E ℂ)) t₀ := by
    have hi : HasFDerivAt (fun s : ℂ ↦ ((w₀, s) : E × ℂ)) (ContinuousLinearMap.inr ℂ E ℂ) t₀ :=
      (hasFDerivAt_const w₀ t₀).prodMk (hasFDerivAt_id t₀)
    exact (cdf.differentiableAt (by simp)).hasFDerivAt.comp t₀ hi
  have heq : (fderiv ℂ F (w₀, t₀)).comp (ContinuousLinearMap.inr ℂ E ℂ) =
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c h1) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) := by
    rw [hcomp.unique hline.hasFDerivAt]
    ext
    simp
  have if₂ : ((fderiv ℂ F (w₀, t₀)).comp (ContinuousLinearMap.inr ℂ E ℂ)).IsInvertible :=
    ⟨_, heq.symm⟩
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨cdf.implicitFunction pn if₂, (cdf.contDiffAt_implicitFunction pn if₂).analyticAt,
    cdf.implicitFunction_apply_self pn if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction pn if₂] with v hv
  rw [show p.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) v) (cdf.implicitFunction pn if₂ v) =
    F (v, cdf.implicitFunction pn if₂ v) from rfl, hv]
  exact h0


/-- A polynomial with analytic coefficients, evaluated along an analytic function. -/
private theorem adim9_analyticAt_eval₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Polynomial (E → ℂ)) (τ : E → ℂ) (w : E)
    (hp : ∀ i, AnalyticAt ℂ (p.coeff i) w) (hτ : AnalyticAt ℂ τ w) :
    AnalyticAt ℂ (fun v ↦ p.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) v) (τ v)) w := by
  have h : (fun v ↦ p.eval₂ (Pi.evalRingHom (fun _ : E ↦ ℂ) v) (τ v)) =
      fun v ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i v * τ v ^ i := by
    funext v
    simp only [Polynomial.eval₂_eq_sum_range, Pi.evalRingHom_apply]
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (hp i).mul (hτ.pow i)

/-- As many distinct roots as the degree are all the roots. -/
private theorem adim9_roots_exhaust (p : Polynomial ℂ) (hp : p ≠ 0) (m : ℕ) (hm : p.natDegree ≤ m)
    (S : Finset ℂ) (hS : S.card = m) (hroot : ∀ s ∈ S, p.eval s = 0) (x : ℂ)
    (hx : p.eval x = 0) : x ∈ S := by
  classical
  have hsub : S ⊆ p.roots.toFinset := fun s hs ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hroot s hs))
  have hcard : p.roots.toFinset.card ≤ S.card := by
    rw [hS]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hm)
  rw [Finset.eq_of_subset_of_card_le hsub hcard]
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)

/-- Off the discriminants and the separating functions, the points of C near y over a
parameter are enumerated by analytic sheets through the simple roots of the primitive
relations of the components. -/
private theorem adim9_sheets_at_good_parameter (N D : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Set (Fin N → ℂ)) (y : Fin N → ℂ) (L : (Fin N → ℂ) →L[ℂ] (Fin D → ℂ))
    (ε₀ : ℝ) (Ω : Set (Fin D → ℂ)) (hΩ : IsOpen Ω)
    (s : ι → (Fin N → ℂ) → Prop) (ℓ : ι → (Fin N → ℂ) →L[ℂ] ℂ)
    (q b c : ι → Polynomial ((Fin D → ℂ) → ℂ)) (Δ : ι → (Fin D → ℂ) → ℂ)
    (r : ι → Fin N → Polynomial ((Fin D → ℂ) → ℂ)) (α : ι → ι → (Fin D → ℂ) → ℂ)
    (m : ι → ℕ)
    (hreal : ∀ w ∈ Ω, ∀ i t, Δ i w ≠ 0 →
      (q i).eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) t = 0 →
      let z : Fin N → ℂ := fun k ↦
        (r i k).eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) t / Δ i w
      ‖z‖ < ε₀ ∧ L z = w ∧ ℓ i z = t ∧ s i z)
    (hpt : ∀ z : Fin N → ℂ, ‖z‖ < ε₀ → ∀ i, s i z →
      (q i).eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) (L z)) (ℓ i z) = 0 ∧
      ∀ k, Δ i (L z) * z k =
        (r i k).eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) (L z)) (ℓ i z))
    (hsep : ∀ z : Fin N → ℂ, ‖z‖ < ε₀ → ∀ i j, i ≠ j → s i z → s j z → α i j (L z) = 0)
    (hcover : ∀ z : Fin N → ℂ, ‖z‖ < ε₀ → (y + z ∈ C ↔ ∃ i, s i z))
    (hbez : ∀ w ∈ Ω, ∀ i,
      (b i).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) *
          (q i).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) +
        (c i).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) *
          ((q i).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).derivative =
        Polynomial.C (Δ i w))
    (hmonic : ∀ w ∈ Ω, ∀ i, ((q i).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).Monic ∧
      ((q i).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).natDegree = m i)
    (hqan : ∀ w ∈ Ω, ∀ i k, AnalyticAt ℂ ((q i).coeff k) w)
    (hran : ∀ w ∈ Ω, ∀ i j k, AnalyticAt ℂ ((r i j).coeff k) w)
    (hΔan : ∀ w ∈ Ω, ∀ i, AnalyticAt ℂ (Δ i) w)
    (hαan : ∀ w ∈ Ω, ∀ i j, AnalyticAt ℂ (α i j) w)
    (w₀ : Fin D → ℂ) (hw₀ : w₀ ∈ Ω) (hΔw₀ : ∀ i, Δ i w₀ ≠ 0)
    (hαw₀ : ∀ i j, i ≠ j → α i j w₀ ≠ 0) :
    ∃ k, k ≤ ∑ i, m i ∧ ∃ (W : Set (Fin D → ℂ)) (σ : Fin k → (Fin D → ℂ) → (Fin N → ℂ)),
      IsOpen W ∧ w₀ ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (σ j) W) ∧
      ∀ v ∈ W, Function.Injective (fun j ↦ σ j v) ∧
        ∀ z, (z ∈ C ∧ z ∈ Metric.ball y ε₀ ∧ L z = L y + v) ↔ ∃ j, σ j v = z := by
  classical
  let ev : (Fin D → ℂ) → ((Fin D → ℂ) → ℂ) →+* ℂ :=
    fun w ↦ Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w
  have hne : ∀ w ∈ Ω, ∀ i, (q i).map (ev w) ≠ 0 := fun w hw i ↦ (hmonic w hw i).1.ne_zero
  let S : ι → Finset ℂ := fun i ↦ ((q i).map (ev w₀)).roots.toFinset
  have hSroot : ∀ i, ∀ t ∈ S i, (q i).eval₂ (ev w₀) t = 0 := by
    intro i t ht
    have := (Polynomial.mem_roots (hne w₀ hw₀ i)).mp (Multiset.mem_toFinset.mp ht)
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at this
  have hderiv : ∀ i t, (q i).eval₂ (ev w₀) t = 0 → (q i).derivative.eval₂ (ev w₀) t ≠ 0 := by
    intro i t ht hd
    have h := congrArg (Polynomial.eval t) (hbez w₀ hw₀ i)
    rw [Polynomial.derivative_map] at h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_C]
      at h
    change _ * (q i).eval₂ (ev w₀) t + _ * (q i).derivative.eval₂ (ev w₀) t = _ at h
    rw [ht, hd, mul_zero, mul_zero, add_zero] at h
    exact hΔw₀ i h.symm
  have hScard : ∀ i, (S i).card = m i := by
    intro i
    have hsep : ((q i).map (ev w₀)).Separable := by
      refine ⟨Polynomial.C (Δ i w₀)⁻¹ * (b i).map (ev w₀),
        Polynomial.C (Δ i w₀)⁻¹ * (c i).map (ev w₀), ?_⟩
      have h := hbez w₀ hw₀ i
      calc Polynomial.C (Δ i w₀)⁻¹ * (b i).map (ev w₀) * (q i).map (ev w₀) +
            Polynomial.C (Δ i w₀)⁻¹ * (c i).map (ev w₀) * ((q i).map (ev w₀)).derivative =
          Polynomial.C (Δ i w₀)⁻¹ * ((b i).map (ev w₀) * (q i).map (ev w₀) +
            (c i).map (ev w₀) * ((q i).map (ev w₀)).derivative) := by ring
        _ = 1 := by
          rw [show (b i).map (ev w₀) * (q i).map (ev w₀) +
            (c i).map (ev w₀) * ((q i).map (ev w₀)).derivative = Polynomial.C (Δ i w₀) from h,
            ← Polynomial.C_mul, inv_mul_cancel₀ (hΔw₀ i), Polynomial.C_1]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, (hmonic w₀ hw₀ i).2]
  let J := Σ i : ι, (S i)
  have hbranch : ∀ j : J, ∃ τ : (Fin D → ℂ) → ℂ, AnalyticAt ℂ τ w₀ ∧ τ w₀ = j.2 ∧
      ∀ᶠ v in 𝓝 w₀, (q j.1).eval₂ (ev v) (τ v) = 0 := fun j ↦
    adim9_root_branch (q j.1) w₀ (hqan w₀ hw₀ j.1) j.2 (hSroot _ _ j.2.2)
      (hderiv _ _ (hSroot _ _ j.2.2))
  choose τ hτan hτ0 hτroot using hbranch
  have hev : ∀ᶠ v in 𝓝 w₀, v ∈ Ω ∧ (∀ i, Δ i v ≠ 0) ∧ (∀ i j, i ≠ j → α i j v ≠ 0) ∧
      (∀ j : J, (q j.1).eval₂ (ev v) (τ j v) = 0) ∧
      (∀ j j' : J, j.1 = j'.1 → j ≠ j' → τ j v ≠ τ j' v) ∧
      (∀ j : J, AnalyticAt ℂ (τ j) v) := by
    refine (show ∀ᶠ v in 𝓝 w₀, v ∈ Ω from hΩ.mem_nhds hw₀).and ((Filter.eventually_all.mpr fun i ↦
      (hΔan w₀ hw₀ i).continuousAt.eventually_ne (hΔw₀ i)).and
      ((Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun i' ↦ ?_).and
      ((Filter.eventually_all.mpr hτroot).and
      ((Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun j' ↦ ?_).and
      (Filter.eventually_all.mpr fun j ↦ (hτan j).eventually_analyticAt)))))
    · by_cases h : i = i'
      · exact Filter.Eventually.of_forall fun _ h' ↦ absurd h h'
      · exact ((hαan w₀ hw₀ i i').continuousAt.eventually_ne (hαw₀ i i' h)).mono
          fun _ hv _ ↦ hv
    · by_cases h : j.1 = j'.1 ∧ j ≠ j'
      · have hval : τ j w₀ ≠ τ j' w₀ := by
          rw [hτ0, hτ0]
          obtain ⟨i, t⟩ := j
          obtain ⟨i', t'⟩ := j'
          obtain ⟨h1, h2⟩ := h
          dsimp only at h1
          subst h1
          intro ht
          exact h2 (Sigma.ext rfl (heq_of_eq (Subtype.ext ht)))
        exact ((ContinuousAt.ne_iff_eventually_ne (hτan j).continuousAt
          (hτan j').continuousAt).mp hval).mono fun _ hv _ _ ↦ hv
      · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ h
  obtain ⟨W, hWsub, hWo, hw₀W⟩ := mem_nhds_iff.mp hev
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let recon : ι → (Fin D → ℂ) → ℂ → (Fin N → ℂ) := fun i w t k ↦
    (r i k).eval₂ (ev w) t / Δ i w
  refine ⟨Fintype.card J, ?_, W, fun j v ↦ y + recon (e j).1 v (τ (e j) v), hWo, hw₀W, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.card_coe, hScard i]).le
  · intro j v hv
    obtain ⟨hvΩ, hvΔ, -, -, -, hvτ⟩ := hWsub hv
    refine analyticAt_const.add (AnalyticAt.pi fun k ↦ ?_)
    exact (adim9_analyticAt_eval₂ _ _ v (hran v hvΩ _ k) (hvτ _)).div (hΔan v hvΩ _) (hvΔ _)
  intro v hv
  obtain ⟨hvΩ, hvΔ, hvα, hvroot, hvdist, -⟩ := hWsub hv
  have hrec (j : J) := hreal v hvΩ j.1 (τ j v) (hvΔ j.1) (hvroot j)
  refine ⟨?_, ?_⟩
  · intro j j' hjj'
    simp only [add_right_inj, recon] at hjj'
    obtain ⟨hn, hL, hℓ, hs⟩ := hrec (e j)
    obtain ⟨hn', hL', hℓ', hs'⟩ := hrec (e j')
    apply e.injective
    by_contra hne'
    by_cases h1 : (e j).1 = (e j').1
    · apply hvdist (e j) (e j') h1 hne'
      rw [← hℓ, ← hℓ', hjj', h1]
    · apply hvα _ _ h1
      have := hsep _ hn _ _ h1 hs (by rw [hjj']; exact hs')
      rwa [hL] at this
  · intro z
    constructor
    · rintro ⟨hzC, hzB, hzL⟩
      have hz' : ‖z - y‖ < ε₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hzB
      have hLz : L (z - y) = v := by rw [map_sub, hzL, add_sub_cancel_left]
      obtain ⟨i, hi⟩ := (hcover _ hz').mp (by rwa [add_sub_cancel])
      obtain ⟨hroot, hcoord⟩ := hpt _ hz' i hi
      rw [hLz] at hroot hcoord
      have hmem : ℓ i (z - y) ∈ (S i).attach.image (fun t ↦ τ ⟨i, t⟩ v) := by
        refine adim9_roots_exhaust ((q i).map (ev v)) (hne v hvΩ i) (m i)
          (hmonic v hvΩ i).2.le _ ?_ ?_ _ ?_
        · rw [Finset.card_image_of_injective, Finset.card_attach, hScard i]
          intro t t' htt'
          by_contra hne'
          exact hvdist ⟨i, t⟩ ⟨i, t'⟩ rfl (fun h ↦ hne' (eq_of_heq (Sigma.mk.inj h).2)) htt'
        · intro x hx
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
          rw [Polynomial.eval_map]
          exact hvroot ⟨i, t⟩
        · rw [Polynomial.eval_map]
          exact hroot
      obtain ⟨t, -, hτt⟩ := Finset.mem_image.mp hmem
      refine ⟨e.symm ⟨i, t⟩, ?_⟩
      simp only [Equiv.apply_symm_apply]
      have hrz : recon i v (τ ⟨i, t⟩ v) = z - y := by
        funext k
        simp only [recon]
        rw [hτt, div_eq_iff (hvΔ i), mul_comm]
        exact (hcoord k).symm
      rw [hrz, add_sub_cancel]
    · rintro ⟨j, rfl⟩
      obtain ⟨hn, hL, -, hs⟩ := hrec (e j)
      refine ⟨(hcover _ hn).mpr ⟨_, hs⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hn
      · rw [map_add, hL]


/-- A germ of the prime vanishes near the origin on every set germ inside its zero germ. -/
private theorem adim9_vanish_of_mem (N : ℕ) (P : Ideal (AnalyticGerm N))
    (s : (Fin N → ℂ) → Prop) (hs : (Germ.ofFun s : adim2_SetGerm N) ≤ adim2_zeroSet N P)
    (b : AnalyticGerm N) (hb : b ∈ P) (f : (Fin N → ℂ) → ℂ) (hf : Germ.ofFun f = b.val) :
    ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), s z → f z = 0 := by
  have hI : P ≤ adim2_ideal N (adim2_zeroSet N P) := (adim2_galois N _ P).mp le_rfl
  have h : (Germ.ofFun s : adim2_SetGerm N) ≤ adim2_zero N b := hs.trans (hI hb)
  change (Germ.ofFun s : adim2_SetGerm N) ≤ b.val.map (· = 0) at h
  rw [← hf, Germ.map_coe, Germ.coe_le] at h
  exact h

/-- Polynomial evaluation through compatible parameters is the class of the composed function. -/
private theorem adim9_primitive_eval_germ (N D : ℕ) (P : Ideal (AnalyticGerm N))
    (L : (Fin N → ℂ) →L[ℂ] (Fin D → ℂ))
    (θ : AnalyticGerm D →+* (AnalyticGerm N ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm D) (h : (Fin D → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm N,
      Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (ℓ : (Fin N → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm N) (hv : v.val = Germ.ofFun (fun z ↦ ℓ z))
    (T : Polynomial (AnalyticGerm D)) (t : Polynomial ((Fin D → ℂ) → ℂ))
    (ht : ∀ i, AnalyticAt ℂ (t.coeff i) 0 ∧ Germ.ofFun (t.coeff i) = (T.coeff i).val) :
    ∃ b : AnalyticGerm N,
      b.val = Germ.ofFun (fun z ↦ t.eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) (L z)) (ℓ z)) ∧
      T.eval₂ θ (Ideal.Quotient.mk P v) = Ideal.Quotient.mk P b := by
  classical
  let B : ℕ → AnalyticGerm N := fun i ↦
    ⟨Germ.ofFun (fun z ↦ t.coeff i (L z)), _,
      (ht i).1.comp_of_eq (L.analyticAt 0) (map_zero L), rfl⟩
  have hdeg : T.natDegree < t.natDegree + 1 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    apply Subtype.ext
    rw [← (ht i).2, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
    rfl
  refine ⟨∑ i ∈ Finset.range (t.natDegree + 1), B i * v ^ i, ?_, ?_⟩
  · have h1 : (∑ i ∈ Finset.range (t.natDegree + 1), B i * v ^ i).val =
        (analyticGermSubring N).subtype (∑ i ∈ Finset.range (t.natDegree + 1), B i * v ^ i) :=
      rfl
    rw [h1, map_sum]
    simp only [map_mul, map_pow, Subring.subtype_apply, hv]
    change ∑ i ∈ Finset.range (t.natDegree + 1),
        Germ.coeRingHom (𝓝 (0 : Fin N → ℂ)) (fun z ↦ t.coeff i (L z)) *
          Germ.coeRingHom (𝓝 (0 : Fin N → ℂ)) (fun z ↦ ℓ z) ^ i = _
    simp only [← map_pow, ← map_mul, ← map_sum]
    refine congrArg (fun f : (Fin N → ℂ) → ℂ ↦ (f : Germ (𝓝 (0 : Fin N → ℂ)) ℂ))
      (funext fun z ↦ ?_)
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Polynomial.eval₂_eq_sum_range,
      Pi.evalRingHom_apply]
  · rw [Polynomial.eval₂_eq_sum_range' θ hdeg, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow,
      hcomp (T.coeff i) (t.coeff i) (ht i).1 (ht i).2 (B i) rfl]

/-- Points of the zero germ of the prime give roots of the primitive relation and the
reconstruction of their coordinates. -/
private theorem adim9_points_are_roots (N D : ℕ) (P : Ideal (AnalyticGerm N))
    (L : (Fin N → ℂ) →L[ℂ] (Fin D → ℂ))
    (θ : AnalyticGerm D →+* (AnalyticGerm N ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm D) (h : (Fin D → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm N,
      Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin N → AnalyticGerm N)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin N → ℂ ↦ z i))
    (ℓ : (Fin N → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm N) (hv : v.val = Germ.ofFun (fun z ↦ ℓ z))
    (Q : Polynomial (AnalyticGerm D)) (δ : AnalyticGerm D)
    (R : Fin N → Polynomial (AnalyticGerm D))
    (hmin : ∀ T : Polynomial (AnalyticGerm D),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin D → ℂ) → ℂ)) (Δ : (Fin D → ℂ) → ℂ)
    (r : Fin N → Polynomial ((Fin D → ℂ) → ℂ))
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧ Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : AnalyticAt ℂ Δ 0) (hΔrep : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, AnalyticAt ℂ ((r j).coeff i) 0 ∧
      Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (s : (Fin N → ℂ) → Prop) (hs : (Germ.ofFun s : adim2_SetGerm N) ≤ adim2_zeroSet N P) :
    ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), s z →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) (L z)) (ℓ z) = 0 ∧
      ∀ i, Δ (L z) * z i = (r i).eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) (L z)) (ℓ z) := by
  obtain ⟨b, hb, hbθ⟩ := adim9_primitive_eval_germ N D P L θ hcomp ℓ v hv Q q hq
  have hbP : b ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hbθ]
    exact (hmin Q).mpr dvd_rfl
  have hroot := adim9_vanish_of_mem N P s hs b hbP _ hb.symm
  have hrec (i : Fin N) : ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), s z →
      Δ (L z) * z i -
        (r i).eval₂ (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) (L z)) (ℓ z) = 0 := by
    obtain ⟨b', hb', hb'θ⟩ := adim9_primitive_eval_germ N D P L θ hcomp ℓ v hv (R i) (r i) (hr i)
    let e : AnalyticGerm N := ⟨Germ.ofFun (fun z ↦ Δ (L z)), _,
      hΔ.comp_of_eq (L.analyticAt 0) (map_zero L), rfl⟩
    have he : θ δ = Ideal.Quotient.mk P e := hcomp δ Δ hΔ hΔrep e rfl
    have hmem : e * c i - b' ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← he, hcoord i, hb'θ, sub_self]
    refine adim9_vanish_of_mem N P s hs _ hmem _ ?_
    change _ = (analyticGermSubring N).subtype (e * c i - b')
    rw [map_sub, map_mul]
    simp only [Subring.subtype_apply, hc, hb']
    rfl
  filter_upwards [hroot, Filter.eventually_all.mpr hrec] with z hz hz' hsz
  exact ⟨hz hsz, fun i ↦ sub_eq_zero.mp (hz' i hsz)⟩

/-- Two distinct components are separated off a nonzero parameter function. -/
private theorem adim9_separating_parameter (N D : ℕ) (P P' : Ideal (AnalyticGerm N))
    (hP : P.IsPrime) (hP'P : ¬ P' ≤ P)
    (L : (Fin N → ℂ) →L[ℂ] (Fin D → ℂ))
    (θ : AnalyticGerm D →+* (AnalyticGerm N ⧸ P)) (hθ : θ.Finite)
    (hcomp : ∀ (a : AnalyticGerm D) (h : (Fin D → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm N,
      Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (s s' : (Fin N → ℂ) → Prop)
    (hs : (Germ.ofFun s : adim2_SetGerm N) ≤ adim2_zeroSet N P)
    (hs' : (Germ.ofFun s' : adim2_SetGerm N) ≤ adim2_zeroSet N P') :
    ∃ a : AnalyticGerm D, a ≠ 0 ∧ ∃ α : (Fin D → ℂ) → ℂ, AnalyticAt ℂ α 0 ∧
      Germ.ofFun α = a.val ∧ ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), s z → s' z → α (L z) = 0 := by
  obtain ⟨h, hhP', hhP⟩ := Set.not_subset.mp hP'P
  have hne : Ideal.Quotient.mk P h ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨p, hpm, hp⟩ := hθ.to_isIntegral (Ideal.Quotient.mk P h)
  have hbot := Ideal.comap_ne_bot_of_root_mem hne
    (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P h)) hpm.ne_zero hp
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp ha)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨α, hα, hαrep⟩ := a.property
  obtain ⟨fu, hfu, hfurep⟩ := u.property
  obtain ⟨fh, hfh, hfhrep⟩ := h.property
  refine ⟨a, ha0, α, hα, hαrep, ?_⟩
  let e : AnalyticGerm N := ⟨Germ.ofFun (fun z ↦ α (L z)), _,
    hα.comp_of_eq (L.analyticAt 0) (map_zero L), rfl⟩
  have he : θ a = Ideal.Quotient.mk P e := hcomp a α hα hαrep e rfl
  have hmem : e - u * h ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← he, ← hu, sub_self]
  have h1 := adim9_vanish_of_mem N P s hs _ hmem (fun z ↦ α (L z) - fu z * fh z) (by
    change _ = (analyticGermSubring N).subtype (e - u * h)
    rw [map_sub, map_mul]
    simp only [Subring.subtype_apply, ← hfurep, ← hfhrep]
    rfl)
  have h2 := adim9_vanish_of_mem N P' s' hs' h hhP' fh hfhrep
  filter_upwards [h1, h2] with z hz1 hz2 hsz hs'z
  have := hz1 hsz
  rw [hz2 hs'z, mul_zero, sub_zero] at this
  exact this


open Classical in
/-- A chosen analytic representative of a germ, zero for zero and one for one. -/
def adim9_rep {D : ℕ} (a : AnalyticGerm D) : (Fin D → ℂ) → ℂ :=
  if a = 0 then 0 else if a = 1 then 1 else a.property.choose

/-- The chosen representative is analytic at the origin and represents the germ. -/
theorem adim9_rep_spec {D : ℕ} (a : AnalyticGerm D) :
    AnalyticAt ℂ (adim9_rep a) 0 ∧ Germ.ofFun (adim9_rep a) = a.val := by
  unfold adim9_rep
  split_ifs with h0 h1
  · subst h0
    exact ⟨analyticAt_const, rfl⟩
  · subst h1
    exact ⟨analyticAt_const, rfl⟩
  · exact a.property.choose_spec

/-- The chosen representative of zero is zero. -/
private theorem adim9_rep_zero {D : ℕ} : adim9_rep (0 : AnalyticGerm D) = 0 := by
  simp [adim9_rep]

/-- The chosen representative of one is one. -/
private theorem adim9_rep_one {D : ℕ} : adim9_rep (1 : AnalyticGerm D) = 1 := by
  have : Nontrivial (AnalyticGerm D) := (analyticGermValue D).domain_nontrivial
  simp [adim9_rep]

/-- Coefficientwise analytic representatives of a polynomial over analytic germs. -/
private def adim9_liftPoly {D : ℕ} (T : Polynomial (AnalyticGerm D)) :
    Polynomial ((Fin D → ℂ) → ℂ) :=
  ∑ i ∈ Finset.range (T.natDegree + 1), Polynomial.C (adim9_rep (T.coeff i)) * X ^ i

/-- The coefficients of the lift are the chosen representatives. -/
private theorem adim9_liftPoly_coeff {D : ℕ} (T : Polynomial (AnalyticGerm D)) (j : ℕ) :
    (adim9_liftPoly T).coeff j = adim9_rep (T.coeff j) := by
  classical
  simp only [adim9_liftPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), adim9_rep_zero]

/-- The coefficients of the lift are analytic at the origin and represent the germs. -/
private theorem adim9_liftPoly_spec {D : ℕ} (T : Polynomial (AnalyticGerm D)) (j : ℕ) :
    AnalyticAt ℂ ((adim9_liftPoly T).coeff j) 0 ∧
      Germ.ofFun ((adim9_liftPoly T).coeff j) = (T.coeff j).val := by
  rw [adim9_liftPoly_coeff]
  exact adim9_rep_spec _

/-- Passing to germs undoes the lift. -/
private theorem adim9_liftPoly_map {D : ℕ} (T : Polynomial (AnalyticGerm D)) :
    (adim9_liftPoly T).map (Germ.coeRingHom (𝓝 (0 : Fin D → ℂ))) =
      T.map (analyticGermSubring D).subtype := by
  ext j
  simp only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply]
  exact (adim9_liftPoly_spec T j).2

/-- The representative of a monic polynomial stays monic of the same degree at every
parameter. -/
private theorem adim9_liftPoly_monic {D : ℕ} (T : Polynomial (AnalyticGerm D)) (hT : T.Monic)
    (w : Fin D → ℂ) :
    ((adim9_liftPoly T).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).Monic ∧
      ((adim9_liftPoly T).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).natDegree =
        T.natDegree := by
  have hc : ∀ j, ((adim9_liftPoly T).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).coeff j =
      adim9_rep (T.coeff j) w := by
    intro j
    rw [Polynomial.coeff_map, adim9_liftPoly_coeff]
    rfl
  have hle : ((adim9_liftPoly T).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).natDegree ≤
      T.natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hc, Polynomial.coeff_eq_zero_of_natDegree_lt hj, adim9_rep_zero]
    rfl
  have h1 : ((adim9_liftPoly T).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).coeff
      T.natDegree = 1 := by
    rw [hc, hT.coeff_natDegree, adim9_rep_one]
    rfl
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle h1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩

/-- The representatives are analytic near the origin, all coefficients at once. -/
private theorem adim9_liftPoly_analytic {D : ℕ} (T : Polynomial (AnalyticGerm D)) :
    ∀ᶠ w in 𝓝 (0 : Fin D → ℂ), ∀ k, AnalyticAt ℂ ((adim9_liftPoly T).coeff k) w := by
  have h : ∀ᶠ w in 𝓝 (0 : Fin D → ℂ), ∀ k ∈ Finset.range (T.natDegree + 1),
      AnalyticAt ℂ ((adim9_liftPoly T).coeff k) w :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦
      (adim9_liftPoly_spec T k).1.eventually_analyticAt
  filter_upwards [h] with w hw k
  by_cases hk : k ∈ Finset.range (T.natDegree + 1)
  · exact hw k hk
  · rw [adim9_liftPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simp at hk; omega), adim9_rep_zero]
    exact analyticAt_const

/-- A germ Bezout identity holds for the representatives at every nearby parameter. -/
private theorem adim9_bezout_eventually {D : ℕ} (Q B C : Polynomial (AnalyticGerm D))
    (δ : AnalyticGerm D) (h : B * Q + C * Q.derivative = Polynomial.C δ) :
    ∀ᶠ w in 𝓝 (0 : Fin D → ℂ),
      (adim9_liftPoly B).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) *
          (adim9_liftPoly Q).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) +
        (adim9_liftPoly C).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) *
          ((adim9_liftPoly Q).map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w)).derivative =
        Polynomial.C (adim9_rep δ w) := by
  set E := adim9_liftPoly B * adim9_liftPoly Q +
    adim9_liftPoly C * (adim9_liftPoly Q).derivative - Polynomial.C (adim9_rep δ) with hE
  have hmap : E.map (Germ.coeRingHom (𝓝 (0 : Fin D → ℂ))) = 0 := by
    rw [hE, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, Polynomial.map_C, adim9_liftPoly_map, adim9_liftPoly_map,
      adim9_liftPoly_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, h, Polynomial.map_C, sub_eq_zero]
    congr 1
    exact (adim9_rep_spec δ).2.symm
  have hc : ∀ k, ∀ᶠ w in 𝓝 (0 : Fin D → ℂ), E.coeff k w = 0 := by
    intro k
    have := congrArg (fun p ↦ p.coeff k) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Germ.coe_coeRingHom] at this
    exact Germ.coe_eq.mp this
  have hall : ∀ᶠ w in 𝓝 (0 : Fin D → ℂ), ∀ k ∈ Finset.range (E.natDegree + 1),
      E.coeff k w = 0 := (Filter.eventually_all_finset _).mpr fun k _ ↦ hc k
  filter_upwards [hall] with w hw
  have hEw : E.map (Pi.evalRingHom (fun _ : Fin D → ℂ ↦ ℂ) w) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k ∈ Finset.range (E.natDegree + 1)
    · exact hw k hk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      rfl
  rw [hE, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, sub_eq_zero, ← Polynomial.derivative_map] at hEw
  exact hEw

/-- The common zeros of the chosen generators of an ideal represent its zero germ. -/
private theorem adim9_generators_zeroSet {N : ℕ} (P : Ideal (AnalyticGerm N)) :
    (Germ.ofFun (fun z ↦ ∀ g ∈ adim2_generators N P, adim9_rep g z = 0) :
      adim2_SetGerm N) = adim2_zeroSet N P := by
  have hspan : Ideal.span (adim2_generators N P : Set (AnalyticGerm N)) = P :=
    ((isNoetherianRing_iff_ideal_fg _).mp (adim_noetherian N) P).choose_spec
  have hg : ∀ g : AnalyticGerm N, adim2_zero N g =
      Germ.ofFun (fun z ↦ adim9_rep g z = 0) := by
    intro g
    change g.val.map (· = 0) = _
    rw [← (adim9_rep_spec g).2, Germ.map_coe]
    rfl
  apply le_antisymm
  · apply (adim2_galois N _ P).mpr
    refine hspan.symm.le.trans (Ideal.span_le.mpr fun g hgP ↦ ?_)
    rw [SetLike.mem_coe]
    change (Germ.ofFun (fun z ↦ ∀ g ∈ adim2_generators N P, adim9_rep g z = 0) :
      adim2_SetGerm N) ≤ adim2_zero N g
    rw [hg, Germ.coe_le]
    exact Filter.Eventually.of_forall fun z hz ↦ hz g hgP
  · obtain ⟨σ, hσ⟩ : ∃ σ : (Fin N → ℂ) → Prop, (Germ.ofFun σ : adim2_SetGerm N) =
        adim2_zeroSet N P := Quot.exists_rep _
    rw [← hσ, Germ.coe_le]
    have h : ∀ g ∈ adim2_generators N P, ∀ᶠ z in 𝓝 (0 : Fin N → ℂ),
        σ z → adim9_rep g z = 0 := by
      intro g hgP
      have hle : (Germ.ofFun σ : adim2_SetGerm N) ≤ adim2_zero N g := by
        rw [hσ]
        exact Finset.inf_le hgP
      rw [hg, Germ.coe_le] at hle
      exact hle
    filter_upwards [(Filter.eventually_all_finset _).mpr h] with z hz hσz g hgP
    exact hz g hgP hσz

/-- Near the anchor, a point lies in the set exactly when it lies in the common zeros of
the generators of one of the covering primes. -/
theorem adim9_cover_eventually {N : ℕ} (C : Set (Fin N → ℂ)) (y : Fin N → ℂ)
    (F : Finset (Ideal (AnalyticGerm N)))
    (hcov : adim2_germ N C y = F.sup (adim2_zeroSet N))
    (hsub : ∀ P ∈ F, adim2_zeroSet N P ≤ adim2_germ N C y) :
    ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), (y + z ∈ C ↔
      ∃ P ∈ F, ∀ g ∈ adim2_generators N P, adim9_rep g z = 0) := by
  have h1 : adim2_germ N C y ≤ Germ.ofFun (fun z ↦
      ∃ P ∈ F, ∀ g ∈ adim2_generators N P, adim9_rep g z = 0) := by
    rw [hcov]
    apply Finset.sup_le
    intro P hP
    rw [← adim9_generators_zeroSet, Germ.coe_le]
    exact Filter.Eventually.of_forall fun z hz ↦ ⟨P, hP, hz⟩
  have h2 : ∀ P ∈ F, ∀ᶠ z in 𝓝 (0 : Fin N → ℂ),
      (∀ g ∈ adim2_generators N P, adim9_rep g z = 0) → y + z ∈ C := by
    intro P hP
    have := hsub P hP
    rw [← adim9_generators_zeroSet] at this
    exact Germ.coe_le.mp this
  have h1' : ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), y + z ∈ C →
      ∃ P ∈ F, ∀ g ∈ adim2_generators N P, adim9_rep g z = 0 := Germ.coe_le.mp h1
  filter_upwards [h1', (Filter.eventually_all_finset _).mpr h2] with z hz1 hz2
  exact ⟨hz1, fun ⟨P, hP, hs⟩ ↦ hz2 P hP hs⟩

/-- A function analytic on a ball and not locally zero at its centre is nowhere locally
zero there. -/
theorem adim9_not_locally_zero_ball {D : ℕ} (f : (Fin D → ℂ) → ℂ) (ε : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ε)) (h0 : ¬ (f =ᶠ[𝓝 0] fun _ ↦ 0)) :
    ∀ w ∈ Metric.ball (0 : Fin D → ℂ) ε, ¬ (f =ᶠ[𝓝 w] fun _ ↦ 0) := by
  intro w hw hz
  apply h0
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg w) (by simpa using hw)
  have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : Fin D → ℂ) ε).isPreconnected hw hz
  filter_upwards [Metric.ball_mem_nhds (0 : Fin D → ℂ) hε] with x hx
  exact hall hx



/-- Local sheets of C over L at one point of C, from finite parameters along L on every
component of the germ of C there. -/
theorem adim9_local_sheets_at (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) (y : Fin (n + 1) → ℂ) (hy : y ∈ C)
    (hlocy : ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ y ∈ U ∧
      ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧ ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hpurey : ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hfiny : ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b) :
    ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z := by
  classical
  intro O' hO'
  obtain ⟨U, hU, hyU, m, f, hf, hA⟩ := hlocy
  have hdim : ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      (1 : WithBot ℕ∞) ≤ ringKrullDim (AnalyticGerm (n + 1) ⧸ P) := by
    intro P hP
    rw [hpurey P hP]
    exact_mod_cast Nat.succ_pos d
  obtain ⟨F, hFeq, hcov, hFP⟩ := adim7_component_comparison n C y hy U hU hyU m f hf hA hdim
  have hFmin : ∀ P ∈ F, P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes :=
    fun P hP ↦ by rw [← hFeq]; exact hP
  let : NoZeroDivisors (AnalyticGerm (d + 1)) := analyticGerm_noZeroDivisors_succ
  let : Nontrivial (AnalyticGerm (d + 1)) := (analyticGermValue (d + 1)).domain_nontrivial
  let cN : Fin (n + 1) → AnalyticGerm (n + 1) := fun i ↦
    ⟨Germ.ofFun (fun z ↦ z i), _,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) i).analyticAt 0, rfl⟩
  have hcN : ∀ i, (cN i).val = Germ.ofFun (fun z : Fin (n + 1) → ℂ ↦ z i) := fun _ ↦ rfl
  have hdata : ∀ P : F, ∃ (θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ P.1))
      (ℓ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm (n + 1))
      (Q : Polynomial (AnalyticGerm (d + 1))) (δ : AnalyticGerm (d + 1))
      (R : Fin (n + 1) → Polynomial (AnalyticGerm (d + 1)))
      (B Cb : Polynomial (AnalyticGerm (d + 1))),
      P.1.IsPrime ∧ θ.Finite ∧
      (∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk P.1 b) ∧
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧ IsWeierstrassPolynomial Q ∧ δ ≠ 0 ∧
      B * Q + Cb * Q.derivative = Polynomial.C δ ∧
      (∀ T : Polynomial (AnalyticGerm (d + 1)),
        T.eval₂ θ (Ideal.Quotient.mk P.1 v) = 0 ↔ Q ∣ T) ∧
      ∀ i, θ δ * Ideal.Quotient.mk P.1 (cN i) =
        (R i).eval₂ θ (Ideal.Quotient.mk P.1 v) := by
    intro P
    have hP := hFmin P.1 P.2
    have hprime : P.1.IsPrime := hP.1.1
    obtain ⟨θ, hθ, hcomp⟩ := hfiny P.1 hP
    have hcomp' : ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk P.1 b :=
      fun a h ha hra b hb ↦ hcomp a h ha hra b (by simpa [map_add] using hb)
    have hinj := adim9_injective_of_finite_of_dim d θ hθ (hpurey P.1 hP)
    obtain ⟨ℓ, v, Q, δ, R, B, Cb, hv, -, hQ, hδ, hbez, hmin, hcoord⟩ :=
      adim7_primitive_form (n + 1) (d + 1) P.1 hprime L θ hθ hinj hcomp' cN hcN
    exact ⟨θ, ℓ, v, Q, δ, R, B, Cb, hprime, hθ, hcomp', hv, hQ, hδ, hbez, hmin, hcoord⟩
  choose θ ℓ v Q δ R B Cb hprime hθ hcomp hv hQ hδ hbez hmin hcoord using hdata
  let s : F → (Fin (n + 1) → ℂ) → Prop := fun P z ↦
    ∀ g ∈ adim2_generators (n + 1) P.1, adim9_rep g z = 0
  have hs : ∀ P : F, (Germ.ofFun (s P) : adim2_SetGerm (n + 1)) ≤
      adim2_zeroSet (n + 1) P.1 := fun P ↦ (adim9_generators_zeroSet P.1).le
  have hsepd : ∀ P P' : F, ∃ (α : (Fin (d + 1) → ℂ) → ℂ) (a : AnalyticGerm (d + 1)),
      AnalyticAt ℂ α 0 ∧ Germ.ofFun α = a.val ∧ a ≠ 0 ∧
      (P ≠ P' → ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), s P z → s P' z → α (L z) = 0) := by
    intro P P'
    by_cases hPP : P = P'
    · exact ⟨1, 1, analyticAt_const, rfl, one_ne_zero, fun h ↦ absurd hPP h⟩
    · have hle : ¬ P'.1 ≤ P.1 := by
        intro hle
        exact hPP (Subtype.ext (le_antisymm
          ((hFmin P.1 P.2).2 (hFmin P'.1 P'.2).1 hle) hle))
      obtain ⟨a, ha, α, hα, hαrep, hev⟩ := adim9_separating_parameter (n + 1) (d + 1) P.1 P'.1
        (hprime P) hle L (θ P) (hθ P) (hcomp P) (s P) (s P') (hs P) (hs P')
      exact ⟨α, a, hα, hαrep, ha, fun _ ↦ hev⟩
  choose α a hαan hαrep ha hαsep using hsepd
  let q : F → Polynomial ((Fin (d + 1) → ℂ) → ℂ) := fun P ↦ adim9_liftPoly (Q P)
  let bq : F → Polynomial ((Fin (d + 1) → ℂ) → ℂ) := fun P ↦ adim9_liftPoly (B P)
  let cq : F → Polynomial ((Fin (d + 1) → ℂ) → ℂ) := fun P ↦ adim9_liftPoly (Cb P)
  let Δ : F → (Fin (d + 1) → ℂ) → ℂ := fun P ↦ adim9_rep (δ P)
  let r : F → Fin (n + 1) → Polynomial ((Fin (d + 1) → ℂ) → ℂ) := fun P i ↦
    adim9_liftPoly (R P i)
  let offd : Finset (F × F) := Finset.univ.filter (fun x ↦ x.1 ≠ x.2)
  let Δt : (Fin (d + 1) → ℂ) → ℂ := fun w ↦ (∏ P, Δ P w) * ∏ x ∈ offd, α x.1 x.2 w
  have hΔt0 : ¬ (Δt =ᶠ[𝓝 0] fun _ ↦ 0) := by
    intro h
    have hX : (∏ P, δ P) * ∏ x ∈ offd, a x.1 x.2 ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun P _ ↦ hδ P)
        (Finset.prod_ne_zero_iff.mpr fun x _ ↦ ha x.1 x.2)
    apply hX
    apply Subtype.ext
    change (analyticGermSubring (d + 1)).subtype ((∏ P, δ P) * ∏ x ∈ offd, a x.1 x.2) =
      Germ.ofFun (fun _ : Fin (d + 1) → ℂ ↦ (0 : ℂ))
    rw [← Germ.coe_eq.mpr h]
    simp only [map_mul, map_prod, Subring.subtype_apply]
    simp_rw [← (adim9_rep_spec (δ _)).2, ← hαrep]
    change (∏ P, Germ.coeRingHom (𝓝 (0 : Fin (d + 1) → ℂ)) (Δ P)) *
        ∏ x ∈ offd, Germ.coeRingHom (𝓝 (0 : Fin (d + 1) → ℂ)) (α x.1 x.2) =
      Germ.coeRingHom (𝓝 (0 : Fin (d + 1) → ℂ)) Δt
    simp only [← map_prod, ← map_mul]
    refine congrArg (Germ.coeRingHom (𝓝 (0 : Fin (d + 1) → ℂ))) (funext fun w ↦ ?_)
    simp only [Pi.mul_apply, Finset.prod_apply, Δt]

  have hZ1 : ∀ P : F, ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), s P z →
      (q P).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) (L z)) (ℓ P z) = 0 ∧
      ∀ i, Δ P (L z) * z i =
        (r P i).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) (L z)) (ℓ P z) :=
    fun P ↦ adim9_points_are_roots (n + 1) (d + 1) P.1 L (θ P) (hcomp P) cN hcN (ℓ P) (v P)
      (hv P) (Q P) (δ P) (R P) (hmin P) (hcoord P) (q P) (Δ P) (r P)
      (adim9_liftPoly_spec _) (adim9_rep_spec _).1 (adim9_rep_spec _).2
      (fun _ ↦ adim9_liftPoly_spec _) (s P) (hs P)
  have hZ2 : ∀ P P' : F, ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
      P ≠ P' → s P z → s P' z → α P P' (L z) = 0 := by
    intro P P'
    by_cases h : P = P'
    · exact Filter.Eventually.of_forall fun _ h' ↦ absurd h h'
    · exact (hαsep P P' h).mono fun _ hz _ ↦ hz
  have hZ : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
      (∀ P : F, s P z →
        (q P).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) (L z)) (ℓ P z) = 0 ∧
        ∀ i, Δ P (L z) * z i =
          (r P i).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) (L z)) (ℓ P z)) ∧
      (∀ P P' : F, P ≠ P' → s P z → s P' z → α P P' (L z) = 0) ∧
      (y + z ∈ C ↔ ∃ P : F, s P z) := by
    filter_upwards [Filter.eventually_all.mpr hZ1,
      Filter.eventually_all.mpr fun P ↦ Filter.eventually_all.mpr (hZ2 P),
      adim9_cover_eventually C y F hcov (fun P hP ↦ (hFP P hP).1)] with z h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    rw [h3]
    constructor
    · rintro ⟨P, hP, hsP⟩
      exact ⟨⟨P, hP⟩, hsP⟩
    · rintro ⟨P, hsP⟩
      exact ⟨P.1, P.2, hsP⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hZ
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hO'
  set ε₀ := min ε₁ ε₂ with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have hZε : ∀ z : Fin (n + 1) → ℂ, ‖z‖ < ε₀ → _ := fun z hz ↦
    hball₁ (show dist z 0 < ε₁ by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
  have hspan : ∀ P : F, ∀ g ∈ adim2_generators (n + 1) P.1, g ∈ P.1 := by
    intro P g hg
    have h : Ideal.span (adim2_generators (n + 1) P.1 : Set (AnalyticGerm (n + 1))) = P.1 :=
      ((isNoetherianRing_iff_ideal_fg _).mp (adim_noetherian (n + 1)) P.1).choose_spec
    rw [← h]
    exact Ideal.subset_span hg
  have hW1 : ∀ P : F, ∀ᶠ w in 𝓝 (0 : Fin (d + 1) → ℂ), ∀ t : ℂ, Δ P w ≠ 0 →
      (q P).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) t = 0 →
      let z : Fin (n + 1) → ℂ := fun k ↦
        (r P k).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) t / Δ P w
      ‖z‖ < ε₀ ∧ L z = w ∧ ℓ P z = t ∧ s P z := by
    intro P
    have hreal := fun (g : AnalyticGerm (n + 1)) (hg : g ∈ P.1) ↦
      adim7_reconstructed_roots_realised (n + 1) (d + 1) P.1 (hprime P) L (θ P) (hθ P)
        (hcomp P) cN hcN (ℓ P) (v P) (hv P) (Q P) (δ P) (R P) (hmin P) (hcoord P) (q P) (Δ P)
        (r P) (fun i ↦ (adim9_liftPoly_spec _ i).2) (adim9_rep_spec _).2
        (fun j i ↦ (adim9_liftPoly_spec _ i).2) ε₀ hε₀ g hg (adim9_rep g)
        (adim9_rep_spec g).1 (adim9_rep_spec g).2
    filter_upwards [hreal 0 P.1.zero_mem, (Filter.eventually_all_finset _).mpr
      fun g hg ↦ hreal g (hspan P g hg)] with w h0 hg t hΔw ht
    obtain ⟨hn, hL, hℓ, -⟩ := h0 t hΔw ht
    exact ⟨hn, hL, hℓ, fun g hgP ↦ (hg g hgP t hΔw ht).2.2.2⟩
  have hW : ∀ᶠ w in 𝓝 (0 : Fin (d + 1) → ℂ),
      (∀ P : F, ∀ t : ℂ, Δ P w ≠ 0 →
        (q P).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) t = 0 →
        let z : Fin (n + 1) → ℂ := fun k ↦
          (r P k).eval₂ (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) t / Δ P w
        ‖z‖ < ε₀ ∧ L z = w ∧ ℓ P z = t ∧ s P z) ∧
      (∀ P : F, (bq P).map (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) *
          (q P).map (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) +
        (cq P).map (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w) *
          ((q P).map (Pi.evalRingHom (fun _ : Fin (d + 1) → ℂ ↦ ℂ) w)).derivative =
        Polynomial.C (Δ P w)) ∧
      (∀ P : F, ∀ k, AnalyticAt ℂ ((q P).coeff k) w) ∧
      (∀ (P : F) i k, AnalyticAt ℂ ((r P i).coeff k) w) ∧
      (∀ P : F, AnalyticAt ℂ (Δ P) w) ∧
      (∀ P P' : F, AnalyticAt ℂ (α P P') w) := by
    filter_upwards [Filter.eventually_all.mpr hW1,
      Filter.eventually_all.mpr fun P ↦ adim9_bezout_eventually (Q P) (B P) (Cb P) (δ P) (hbez P),
      Filter.eventually_all.mpr fun P ↦ adim9_liftPoly_analytic (Q P),
      Filter.eventually_all.mpr fun P ↦ Filter.eventually_all.mpr fun i ↦
        adim9_liftPoly_analytic (R P i),
      Filter.eventually_all.mpr fun P ↦ (adim9_rep_spec (δ P)).1.eventually_analyticAt,
      Filter.eventually_all.mpr fun P ↦ Filter.eventually_all.mpr fun P' ↦
        (hαan P P').eventually_analyticAt] with w h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.eventually_nhds_iff.mp hW
  have hWε : ∀ w ∈ Metric.ball (0 : Fin (d + 1) → ℂ) ε₃, _ := fun w hw ↦
    hball₃ (by rwa [Metric.mem_ball] at hw)
  have hΔtan : AnalyticOnNhd ℂ Δt (Metric.ball 0 ε₃) := by
    intro w hw
    obtain ⟨-, -, -, -, h5, h6⟩ := hWε w hw
    exact (Finset.univ.analyticAt_fun_prod fun P _ ↦ h5 P).mul
      (offd.analyticAt_fun_prod fun x _ ↦ h6 x.1 x.2)
  have hshift : ∀ w ∈ Metric.ball (L y) ε₃, w - L y ∈ Metric.ball (0 : Fin (d + 1) → ℂ) ε₃ := by
    intro w hw
    rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
  refine ⟨Metric.ball y ε₀, Metric.ball (L y) ε₃, fun w ↦ Δt (w - L y),
    ∑ P : F, (Q P).natDegree, Metric.isOpen_ball, Metric.mem_ball_self hε₀,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂, Metric.isOpen_ball,
    Metric.mem_ball_self hε₃, ?_, ?_, ?_⟩
  · intro w hw
    exact (hΔtan _ (hshift w hw)).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  · intro w hw h
    apply adim9_not_locally_zero_ball Δt ε₃ hΔtan hΔt0 (w - L y) (hshift w hw)
    have ht : Tendsto (fun u : Fin (d + 1) → ℂ ↦ u + L y) (𝓝 (w - L y)) (𝓝 w) := by
      have hc : Continuous (fun u : Fin (d + 1) → ℂ ↦ u + L y) :=
        continuous_id.add continuous_const
      simpa using hc.tendsto (w - L y)
    filter_upwards [ht.eventually h] with u hu
    simpa using hu
  · intro w hw hδw
    have hw₀ := hshift w hw
    have hδw' : Δt (w - L y) ≠ 0 := hδw
    obtain ⟨hΔne, hαne⟩ := mul_ne_zero_iff.mp hδw'
    have hΔw₀ : ∀ P : F, Δ P (w - L y) ≠ 0 := fun P ↦
      Finset.prod_ne_zero_iff.mp hΔne P (Finset.mem_univ P)
    have hαw₀ : ∀ P P' : F, P ≠ P' → α P P' (w - L y) ≠ 0 := fun P P' h ↦
      Finset.prod_ne_zero_iff.mp hαne (P, P') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨k, hk, W, σ, hWo, hw₀W, hσan, hσ⟩ := adim9_sheets_at_good_parameter (n + 1) (d + 1)
      C y L ε₀ (Metric.ball 0 ε₃) Metric.isOpen_ball s ℓ q bq cq Δ r α
      (fun P ↦ (Q P).natDegree)
      (fun w hw ↦ (hWε w hw).1) (fun z hz ↦ (hZε z hz).1)
      (fun z hz ↦ (hZε z hz).2.1) (fun z hz ↦ (hZε z hz).2.2)
      (fun w hw ↦ (hWε w hw).2.1) (fun w _ P ↦ adim9_liftPoly_monic (Q P) (hQ P).1 w)
      (fun w hw ↦ (hWε w hw).2.2.1) (fun w hw ↦ (hWε w hw).2.2.2.1)
      (fun w hw ↦ (hWε w hw).2.2.2.2.1) (fun w hw ↦ (hWε w hw).2.2.2.2.2)
      (w - L y) hw₀ hΔw₀ hαw₀
    refine ⟨k, hk, (fun v ↦ v - L y) ⁻¹' W, fun j v ↦ σ j (v - L y),
      hWo.preimage (continuous_sub_right _), hw₀W, ?_, ?_⟩
    · intro j v hv
      exact (hσan j _ hv).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
    · intro v hv
      obtain ⟨hinj, henum⟩ := hσ (v - L y) hv
      refine ⟨hinj, fun z ↦ ?_⟩
      rw [← henum z, add_sub_cancel]


/-- Local sheets over L at every point of C, from finite parameters along L on every
component of the germ of C at every point. -/
private theorem adim9_hlocal_of_hfinpar (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hfinpar : ∀ y ∈ C, ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b) :
    ∀ y ∈ C, ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z := by
  intro y hy
  obtain ⟨U, hU, hyU, -, m, f, hf, hA⟩ := hloc y hy
  exact adim9_local_sheets_at n d C L y hy ⟨U, hU, hyU, m, f, hf, hA⟩ (hpure y hy)
    (hfinpar y hy)

/-- The amended vertex extension from local sheets over L alone: finite parameters
come from the premises. -/
private theorem adim9_cone_vertex_extension_of_hlocal (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (hlocal : ∀ y ∈ C, ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) :=
  adim9_cone_vertex_extension_of_local_data n C hzero hne hclosed hscale hloc d L hpure
    hproper hfib hcentral hlocal (adim9_hfinpar_of_premises n C hloc d L hfib)

/-- The amended vertex extension from finite parameters along L on every component of the
germ at every point of the pure cone. -/
private theorem adim9_cone_vertex_extension_of_finite_parameters (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (hfinpar : ∀ y ∈ C, ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) := by
  refine adim9_cone_vertex_extension_of_local_data n C hzero hne hclosed hscale hloc d L hpure
    hproper hfib hcentral (adim9_hlocal_of_hfinpar n C hloc d L hpure hfinpar) ?_
  intro y hy
  have htop : adim2_ideal (n + 1) (adim2_germ (n + 1) C y) ≠ ⊤ := by
    intro htop
    have h1 : (1 : AnalyticGerm (n + 1)) ∈ adim2_ideal (n + 1) (adim2_germ (n + 1) C y) :=
      htop ▸ Submodule.mem_top
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), y + z ∈ C → (1 : ℂ) = 0 at h1
    exact one_ne_zero (h1.self_of_nhds (by simpa using hy))
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes htop
  exact ⟨Q, hQ, hfinpar y hy Q hQ⟩

/-- Implication from a finite proper linear projection of the whole homogeneous
cone to vertex extension. Linearity supplies compatibility with scalar multiplication.
The cone is pure of the target dimension, and the projection maps the cone onto the target.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Chapter 1 §3,
cone proof of Chow; Demailly, Complex Analytic and Differential Geometry (2012),
II, proof of Theorem 8.7, pp. 119--120, bounded symmetric sheet coefficients. -/
theorem adim9_cone_vertex_extension_aux (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (honto : Function.Surjective
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hsurj : Function.Surjective L)
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0}) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) :=
  adim9_cone_vertex_extension_of_finite_parameters n C hzero hne hclosed hscale hloc d L hpure
    hproper hfib hcentral (adim9_hfinpar_all_of_premises n C hloc d L hfib)

/-- Finitely many cones closed analytic through the vertex have a closed analytic union.
Source: Schnell, Complex Manifolds (lecture notes), Definition 3.2;
finite unions of analytic sets, `IsClosedAnalytic.biUnion_finset`. -/
theorem adim9_cone_vertex_extension_finite_union_aux (n k : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (Cι : Fin k → Set (Fin (n + 1) → ℂ))
    (hcover : insert 0 C = ⋃ i, insert 0 (Cι i))
    (hext : ∀ i, IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 (Cι i))) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) := by
  rw [hcover]
  simpa only [Finset.mem_univ, iUnion_true] using
    IsClosedAnalytic.biUnion_finset Finset.univ (fun i _ ↦ hext i)

end HodgeLean.Foundations

end
