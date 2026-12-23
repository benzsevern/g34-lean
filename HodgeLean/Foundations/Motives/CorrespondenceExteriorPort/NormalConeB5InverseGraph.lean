module

public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceFinite

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open Filter Topology Set
open HodgeLean.Foundations.Analytic

theorem a3b5_inverse_graph_of_model
    {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (c : an_Chart M) (e : OpenPartialHomeomorph M E)
    (x : M) (hx : x ∈ e.source) (hxc : x ∈ c.dom)
    (N : Set M) (hN : IsOpen N) (hxN : x ∈ N) (hNs : N ⊆ e.source)
    (H : (Fin c.n → ℂ) → E) (hH : AnalyticAt ℂ H (c.toFun x))
    (hEq : ∀ y ∈ N ∩ c.dom, e y = H (c.toFun y)) :
    anf_IsAnalyticNear {p : E × (Fin c.n → ℂ) | p.2 = c.toFun (e.symm p.1)}
      (e x, c.toFun x) := by
  classical
  obtain ⟨Ω, hΩ, hNΩ⟩ := anf_chart_open_eq c hN
  have hxΩ : c.toFun x ∈ Ω := by
    have hm : x ∈ N ∩ c.dom := ⟨hxN, hxc⟩
    rw [hNΩ] at hm
    exact hm.2
  have hcx : c.toFun x ∈ an_zeroLocus c.U c.eqns := by
    rw [← c.image_eq]
    exact ⟨x, hxc, rfl⟩
  let V : Set E := e.target ∩ e.symm ⁻¹' (N ∩ c.dom)
  have hV : IsOpen V := e.symm.isOpen_inter_preimage (hN.inter c.isOpen_dom)
  have hxV : e x ∈ V := by
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e x) ∈ N ∩ c.dom
    rw [e.left_inv hx]
    exact ⟨hxN, hxc⟩
  let W : Set (Fin c.n → ℂ) := (c.U ∩ Ω) ∩ {w | AnalyticAt ℂ H w}
  have hW : IsOpen W := (c.isOpen_U.inter hΩ).inter (isOpen_analyticAt ℂ H)
  have hxW : c.toFun x ∈ W := ⟨⟨hcx.1, hxΩ⟩, hH⟩
  let L : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨V ×ˢ W, hV.prod hW, ⟨hxV, hxW⟩,
    Fin c.k ⊕ Fin (Module.finrank ℂ E), inferInstance,
    Sum.elim (fun j p ↦ c.eqns p.2 j) (fun j p ↦ L (p.1 - H p.2) j), ?_, ?_⟩
  · intro j p hp
    cases j with
    | inl j =>
      exact analyticAt_pi_iff.mp ((c.analyticOnNhd_eqns p.2 hp.2.1.1).comp analyticAt_snd) j
    | inr j =>
      exact analyticAt_pi_iff.mp ((L.analyticAt _).comp
        (analyticAt_fst.sub (hp.2.2.comp analyticAt_snd))) j
  · intro p hp
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, mem_setOf_eq]
    constructor
    · intro heq
      have hyN : e.symm p.1 ∈ N := hp.1.2.1
      have hyc : e.symm p.1 ∈ c.dom := hp.1.2.2
      have hcy : c.toFun (e.symm p.1) ∈ an_zeroLocus c.U c.eqns := by
        rw [← c.image_eq]
        exact ⟨e.symm p.1, hyc, rfl⟩
      have hh : p.1 = H p.2 := by
        rw [heq, ← hEq _ ⟨hyN, hyc⟩, e.right_inv hp.1.1]
      refine ⟨?_, ?_⟩
      · intro j
        rw [heq]
        exact congrFun hcy.2 j
      · intro j
        simp [hh]
    · rintro ⟨hzero, heq⟩
      have hw : p.2 ∈ an_zeroLocus c.U c.eqns := ⟨hp.2.1.1, funext hzero⟩
      rw [← c.image_eq] at hw
      obtain ⟨y, hyc, hy⟩ := hw
      have hyN : y ∈ N := by
        have hm : y ∈ c.dom ∩ c.toFun ⁻¹' Ω := ⟨hyc, by
          change c.toFun y ∈ Ω
          rw [hy]
          exact hp.2.1.2⟩
        rw [← hNΩ] at hm
        exact hm.1
      have hL : L (p.1 - H p.2) = 0 := funext heq
      have hcoord : p.1 = H p.2 := sub_eq_zero.mp (L.injective (by simpa using hL))
      have hey : e y = p.1 := by rw [hEq y ⟨hyN, hyc⟩, hy, hcoord]
      rw [← hey, e.left_inv (hNs hyN)]
      exact hy.symm

#print axioms a3b5_inverse_graph_of_model
end HodgeLean.Adapters
