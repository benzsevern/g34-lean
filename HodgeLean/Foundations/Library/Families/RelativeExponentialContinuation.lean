module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Extending a relative exponential from its identity chart
Implication from an analytic exponential chart along the zero section and holomorphic
fibrewise multiplication by positive integers.
-/

@[expose] public section

open Filter Manifold Set
open scoped ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.RelativeExponentialContinuation

/-- An analytic chart for the fibre exponentials along the zero section makes their total
map holomorphic, by scaling the argument down and composing with a fibrewise multiple.
Through a central period `v`, the local period section is `v - log (exp_b v)`.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005), §7.1
(relative exponential, checked against source). -/
theorem analytic_exp_and_kernel_sections
    {E V F B T : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace T] [ChartedSpace F T]
    {G : B → Type*} [∀ b, AddGroup (G b)]
    (exp : ∀ b, V →+ G b) (incl : ∀ b, G b → T)
    (hincl : ∀ b, Function.Injective (incl b))
    (multiple : ℕ → T → T)
    (hmultiple : ∀ n b x, multiple n (incl b x) = incl b (n • x))
    (hmultiple_analytic : ∀ n, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (multiple n))
    (e : OpenPartialHomeomorph (B × V) T)
    (hzero : ∀ b, (b, 0) ∈ e.source)
    (hexp : ∀ p ∈ e.source, e p = incl p.1 (exp p.1 p.2))
    (hbase : ∀ p ∈ e.source, ∀ b x, e p = incl b x → p.1 = b)
    (he : ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, F) ω e e.source)
    (hlog : ContMDiffOn 𝓘(ℂ, F) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω e.symm e.target) :
    ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, F) ω
      (fun p : B × V ↦ incl p.1 (exp p.1 p.2)) ∧
    ∀ (c : B) (v : V), exp c v = 0 →
      ∃ (W : Set B) (s : B → V), IsOpen W ∧ c ∈ W ∧
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, V) ω s W ∧ s c = v ∧ ∀ b ∈ W, exp b (s b) = 0 := by
  let exponential (p : B × V) := incl p.1 (exp p.1 p.2)
  have htotal : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, F) ω exponential := by
    intro p
    have ht : Tendsto (fun n : ℕ ↦ (p.1, ((n + 1 : ℕ) : ℂ)⁻¹ • p.2)) atTop
        (𝓝 (p.1, (0 : V))) := by
      have hi : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.prodMk_nhds (by simpa only [zero_smul] using hi.smul_const p.2)
    obtain ⟨k, hk⟩ := (ht.eventually (e.open_source.mem_nhds (hzero p.1))).exists
    let n := k + 1
    let small (q : B × V) := (q.1, (n : ℂ)⁻¹ • q.2)
    have hscale_analytic : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun w : V ↦ (n : ℂ)⁻¹ • w) :=
      (contDiff_const.smul contDiff_id).contMDiff
    have hsmall : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, V)) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω small :=
      contMDiff_fst.prodMk (hscale_analytic.comp contMDiff_snd)
    have hsp : small p ∈ e.source := hk
    have hreg := ((hmultiple_analytic n).contMDiffAt.comp p
      (((he _ hsp).contMDiffAt (e.open_source.mem_nhds hsp)).comp p hsmall.contMDiffAt))
    apply hreg.congr_of_eventuallyEq
    filter_upwards [hsmall.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hsp)] with q hq
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hscale : n • ((n : ℂ)⁻¹ • q.2) = q.2 := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn]
    change incl q.1 (exp q.1 q.2) = multiple n (e (small q))
    rw [hexp _ hq, hmultiple]
    change incl q.1 (exp q.1 q.2) = incl q.1 (n • exp q.1 ((n : ℂ)⁻¹ • q.2))
    rw [← map_nsmul, hscale]
  refine ⟨htotal, ?_⟩
  intro c v hv
  let endpoint (b : B) := exponential (b, v)
  have hend : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω endpoint :=
    htotal.comp (contMDiff_id.prodMk contMDiff_const)
  let W := endpoint ⁻¹' e.target
  let s (b : B) := v - (e.symm (endpoint b)).2
  have hW : IsOpen W := e.open_target.preimage hend.continuous
  have hcentre : endpoint c = e (c, 0) := by
    rw [hexp _ (hzero c)]
    change incl c (exp c v) = incl c (exp c 0)
    rw [hv, map_zero]
  have hc : c ∈ W := by
    change endpoint c ∈ e.target
    rw [hcentre]
    exact e.map_source (hzero c)
  have hsubtract : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun w : V ↦ v - w) :=
    (contDiff_const.sub contDiff_id).contMDiff
  have hsection : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, V) ω s W :=
    hsubtract.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
      (hlog.comp hend.contMDiffOn (fun _ hb ↦ hb)))
  refine ⟨W, s, hW, hc, hsection, ?_, ?_⟩
  · change v - (e.symm (endpoint c)).2 = v
    rw [hcentre, e.left_inv (hzero c), sub_zero]
  · intro b hb
    have htarget : endpoint b ∈ e.target := hb
    have hsource := e.map_target htarget
    have hinverse := e.right_inv htarget
    have hfirst : (e.symm (endpoint b)).1 = b :=
      hbase _ hsource b (exp b v) hinverse
    have hpoint : e.symm (endpoint b) = (b, (e.symm (endpoint b)).2) := Prod.ext hfirst rfl
    rw [hpoint] at hsource hinverse
    rw [hexp _ hsource] at hinverse
    change incl b (exp b (e.symm (endpoint b)).2) = incl b (exp b v) at hinverse
    change exp b (v - (e.symm (endpoint b)).2) = 0
    rw [map_sub, hincl b hinverse, sub_self]

#print axioms analytic_exp_and_kernel_sections

end HodgeLean.Foundations.Library.Families.RelativeExponentialContinuation
