module

public import HodgeLean.Foundations.Program.RelativeTorusThetaDefs

@[expose] public section

noncomputable section

open Manifold Filter
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

namespace RelativeTorusThetaCover

private theorem thetaCover_eq_flatTriv
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) (b₀ : U) :
    ∃ S : (Fin g → ℂ) →ₗ[ℂ] L.cFiber b₀, ∀ (b : U) (z : Fin g → ℂ),
      b2_thetaCover L F U P.coord (b, z) = b2_flatTriv L F U hU b₀ (b, S z) := by
  classical
  let a (i : Fin g) : (Fin g → ℤ) × (Fin g → ℤ) := (Pi.single i 1, 0)
  let v (i : Fin g) : L.cFiber b₀ :=
    (P.degree i : ℂ)⁻¹ • b2_incl _ (P.marking b₀ (a i))
  let S : (Fin g → ℂ) →ₗ[ℂ] L.cFiber b₀ :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  refine ⟨S, fun b z ↦ ?_⟩
  have hmark (i : Fin g) :
      (L.flatTransport U hU b b₀).symm (b2_incl _ (P.marking b₀ (a i))) =
        b2_incl _ (P.marking b (a i)) := by
    apply (L.flatTransport U hU b b₀).injective
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (b2_incl (L.fiber b₀)) (hFlat b b₀ (a i)).symm
  have hcol (i j : Fin g) :
      P.coord b (b2_latticeMap (L.fiber b) (F b) (P.marking b (a i))) j =
        if j = i then (P.degree i : ℂ) else 0 := by
    rw [P.periods]
    simp only [a, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, h]
  change (⟨(b : B), QuotientAddGroup.mk ((P.coord b).symm z)⟩ :
      b2_totalSpace L F) =
    ⟨(b : B), QuotientAddGroup.mk
      (Submodule.Quotient.mk ((L.flatTransport U hU b b₀).symm (S z)))⟩
  apply congrArg (@Sigma.mk B (b2_fiberTorus L F) b)
  apply congrArg (QuotientAddGroup.mk : _ → b2_fiberTorus L F b)
  apply (P.coord b).injective
  rw [LinearEquiv.apply_symm_apply]
  change z = (P.coord b) ((F b).mkQ ((L.flatTransport U hU b b₀).symm (S z)))
  funext j
  simp only [S, v, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
    map_smul, hmark, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change z j = ∑ i, z i * ((P.degree i : ℂ)⁻¹ *
    P.coord b (b2_latticeMap (L.fiber b) (F b) (P.marking b (a i))) j)
  simp only [hcol]
  rw [Finset.sum_eq_single j]
  · have hj : (P.degree j : ℂ) ≠ 0 := by exact_mod_cast (P.degree_pos j).ne'
    rw [if_pos rfl, inv_mul_cancel₀ hj, mul_one]
  · intro i _ hi
    rw [if_neg hi.symm, mul_zero, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

private theorem triangularChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (D : Set E) (hD : IsOpen D) (A : E → V →L[ℂ] V) (v : E → V)
    (hA : ContDiffOn ℂ ω A D) (hv : ContDiffOn ℂ ω v D) :
    ∃ c : OpenPartialHomeomorph (E × V) (E × V),
      c.source = {p | p.1 ∈ D ∧ (A p.1).IsInvertible} ∧
      (∀ p, c p = (p.1, A p.1 p.2 + v p.1)) ∧
      ContDiffOn ℂ ω c c.source ∧ ContDiffOn ℂ ω c.symm c.target := by
  let G : Set E := D ∩ {x | (A x).IsInvertible}
  have hG : IsOpen G :=
    hA.continuousOn.isOpen_inter_preimage hD ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let S : Set (E × V) := Prod.fst ⁻¹' G
  have hS : IsOpen S := hG.preimage continuous_fst
  let f : E × V → E × V := fun p ↦ (p.1, A p.1 p.2 + v p.1)
  let j : E × V → E × V := fun p ↦ (p.1, (A p.1).inverse (p.2 - v p.1))
  have hf : ContDiffOn ℂ ω f S := by
    intro p hp
    have h₀ := hD.mem_nhds hp.1
    have h₁ := (hA.contDiffAt h₀).comp p contDiffAt_fst
    have h₂ := (hv.contDiffAt h₀).comp p contDiffAt_fst
    exact (contDiffAt_fst.prodMk ((h₁.clm_apply contDiffAt_snd).add h₂)).contDiffWithinAt
  have hj : ContDiffOn ℂ ω j S := by
    intro p hp
    have h₀ := hD.mem_nhds hp.1
    have h₁ := hp.2.contDiffAt_map_inverse.comp p ((hA.contDiffAt h₀).comp p contDiffAt_fst)
    have h₂ := (hv.contDiffAt h₀).comp p contDiffAt_fst
    exact (contDiffAt_fst.prodMk (h₁.clm_apply (contDiffAt_snd.sub h₂))).contDiffWithinAt
  let c : OpenPartialHomeomorph (E × V) (E × V) :=
    { toFun := f
      invFun := j
      source := S
      target := S
      map_source' := fun {_} h ↦ h
      map_target' := fun {_} h ↦ h
      left_inv' := fun {p} hp ↦ Prod.ext rfl (by
        change (A p.1).inverse (A p.1 p.2 + v p.1 - v p.1) = p.2
        rw [add_sub_cancel_right, hp.2.inverse_apply_self])
      right_inv' := fun {p} hp ↦ Prod.ext rfl (by
        change A p.1 ((A p.1).inverse (p.2 - v p.1)) + v p.1 = p.2
        rw [hp.2.self_apply_inverse, sub_add_cancel])
      open_source := hS
      open_target := hS
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hj.continuousOn }
  exact ⟨c, rfl, fun _ ↦ rfl, hf, hj⟩

set_option maxHeartbeats 400000 in
private theorem coverLocalChart
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ) (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B) (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) :
    letI := b2f_cs hT.holomorphic fr
    ∀ p : U × (Fin g → ℂ),
      ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
        p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
        ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e p ∧
        ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω e.symm (e p) := by
  letI := b2f_cs hT.holomorphic fr
  letI := b2f_isManifold hT.holomorphic fr
  rintro ⟨b, z⟩
  let q := b2_thetaCover L F U P.coord (b, z)
  let c := (chartAt E (b : B)).subtypeRestr (s := U) ⟨b⟩
  let d := b2f_lhAt hT.holomorphic fr q
  let w := b2f_wpt fr q
  let t := chartAt E (b : B) b
  have hb : (b : B) ∈ (chartAt E (b : B)).source := mem_chart_source E _
  have ht : t ∈ (fr b).D := (fr b).memD
  have hb' : b ∈ c.source := by rwa [OpenPartialHomeomorph.subtypeRestr_source]
  have htw : (t, w) ∈ d.source := b2f_center_mem hT.holomorphic fr q
  have hdq : d (t, w) = q := b2f_wpt_spec fr q
  obtain ⟨S, hS⟩ := thetaCover_eq_flatTriv L F Q U P hU hFlat b
  obtain ⟨A, α, hw, hagree⟩ := (fr b).glue U hU U.isOpen b b b.2 hb ht (S z) w
    ((hS b z).symm.trans (b2f_wpt_spec fr q).symm)
  let A' := LinearMap.toContinuousLinearMap (A ∘ₗ S)
  let M := fun x ↦ ((fr b).Q x).comp A'
  let a := fun x ↦ (fr b).Q x α
  have hM : ContDiffOn ℂ ω M (fr b).D := (fr b).hQ.clm_comp contDiffOn_const
  have ha : ContDiffOn ℂ ω a (fr b).D := (fr b).hQ.clm_apply contDiffOn_const
  have hagree' : ∀ᶠ b' : U in nhds b, ∀ v : Fin g → ℂ,
      b2_thetaCover L F U P.coord (b', v) =
        d (c b', M (c b') v + a (c b')) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hagree] with b' hb'
    obtain ⟨h₁, h₂, h₃, he⟩ := hb'
    intro v
    rw [hS b' v]
    have hglue := he (S v)
    change b2_flatTriv L F U hU b (b', S v) = _ at hglue
    rw [hglue]
    change (fr b).Ψ (c b', (fr b).Q (c b') (A (S v) + α)) =
      (fr b).Ψ (c b', M (c b') v + a (c b'))
    rw [map_add]
    rfl
  have hinj : Function.Injective (M t) := by
    change Function.Injective (M t).toLinearMap
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : M t v = 0 := hv
    have hh := hagree'.self_of_nhds
    let χ (r : ℂ) := (P.coord b).symm (r • v)
    have hχ (r : ℂ) : χ r ∈ (b2_latticeMap (L.fiber b) (F b)).range := by
      have H : b2_thetaCover L F U P.coord (b, r • v) =
          b2_thetaCover L F U P.coord (b, 0) := by
        rw [hh (r • v), hh 0]
        change d (t, M t (r • v) + a t) = d (t, M t 0 + a t)
        rw [map_smul, hv', smul_zero, map_zero]
      have H' := sigma_mk_injective H
      change (QuotientAddGroup.mk (χ r) : b2_fiberTorus L F b) =
        QuotientAddGroup.mk ((P.coord b).symm 0) at H'
      rw [map_zero] at H'
      exact (QuotientAddGroup.eq_zero_iff _).mp H'
    letI := b2_latticeMap_discrete (F b) (hT.hodge b)
    let f (r : ℂ) : (b2_latticeMap (L.fiber b) (F b)).range := ⟨χ r, hχ r⟩
    have hχc : Continuous χ :=
      (IsModuleTopology.continuous_of_linearMap (P.coord b).symm.toLinearMap).comp
        (continuous_id.smul continuous_const)
    have hfc : Continuous f := hχc.subtype_mk hχ
    have h₀ := congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous f hfc 1 0)
    change (P.coord b).symm ((1 : ℂ) • v) = (P.coord b).symm ((0 : ℂ) • v) at h₀
    exact by simpa only [one_smul, zero_smul] using (P.coord b).symm.injective h₀
  let T : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ) :=
    (LinearMap.linearEquivOfInjective (M t).toLinearMap hinj rfl).toContinuousLinearEquiv
  obtain ⟨s, hs, hsFun, hsf, hsi⟩ := triangularChart (fr b).D (fr b).hDo M a hM ha
  let C := c.prod (OpenPartialHomeomorph.refl (Fin g → ℂ))
  let e₀ := (C.trans s).trans d
  have hsp : (t, z) ∈ s.source := by
    rw [hs]
    exact ⟨ht, ⟨T, rfl⟩⟩
  have hsz : s (t, z) = (t, w) := by
    rw [hsFun, hw, map_add] <;> rfl
  have hp₀ : (b, z) ∈ e₀.source := by
    refine ⟨⟨⟨hb', trivial⟩, hsp⟩, ?_⟩
    change s (t, z) ∈ d.source
    rwa [hsz]
  have he₀ : e₀ (b, z) = q := by
    change d (s (t, z)) = q
    rwa [hsz]
  have hloc : ∀ᶠ x : U × (Fin g → ℂ) in nhds (b, z),
      e₀ x = b2_thetaCover L F U P.coord x := by
    filter_upwards [continuous_fst.continuousAt.eventually hagree'] with x hx
    exact (hx x.2).trans (congrArg d (hsFun (C x)).symm) |>.symm
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.mp hloc
  let e := e₀.restrOpen W hWo
  have hp : (b, z) ∈ e.source := ⟨hp₀, hpW⟩
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c b := by
    exact ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := (b : B))).contMDiffAt
      ((chartAt E (b : B)).open_source.mem_nhds hb)).comp b contMDiff_subtype_val.contMDiffAt
  have hci : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm t := by
    unfold ContMDiffAt ContMDiffWithinAt
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (⇑c.symm)]
    change ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (Subtype.val ∘ ⇑c.symm) t
    have hct : t ∈ c.target := c.map_source hb'
    refine ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := (b : B))).contMDiffAt
      ((chartAt E (b : B)).open_target.mem_nhds ((chartAt E (b : B)).map_source hb))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hct] with y hy
    have hmem : (↑(c.symm y) : B) ∈ (chartAt E (b : B)).source := by
      have hm := c.map_target hy
      change c.symm y ∈ ((chartAt E (b : B)).subtypeRestr (s := U) ⟨b⟩).source at hm
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hm
      exact hm
    have hl := (chartAt E (b : B)).left_inv hmem
    have hr := c.right_inv hy
    change chartAt E (b : B) (c.symm y : B) = y at hr
    rw [hr] at hl
    exact hl.symm
  have hsf₀ := (hsf.contDiffAt (s.open_source.mem_nhds hsp)).contMDiffAt
  have hsi₀ := (hsi.contDiffAt (s.open_target.mem_nhds (s.map_source hsp))).contMDiffAt
  have hd : ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω d (t, w) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, E × (Fin g → ℂ))) (x := q)).contMDiffAt
      (d.open_source.mem_nhds htw)
  have hdi : ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω d.symm q :=
    (contMDiffOn_chart (I := 𝓘(ℂ, E × (Fin g → ℂ))) (x := q)).contMDiffAt
      (d.open_target.mem_nhds (hdq ▸ d.map_source htw))
  refine ⟨e, hp, fun x hx ↦ hW hx.2, ?_, ?_⟩
  · change ContMDiffAt _ _ _ (d ∘ s ∘ C) (b, z)
    rw [← hsz] at hd
    have hC : ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ))
        𝓘(ℂ, E × (Fin g → ℂ)) ω C (b, z) :=
      (hc.comp (b, z) contMDiff_fst.contMDiffAt).prodMk_space contMDiff_snd.contMDiffAt
    have hsC : ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ))
        𝓘(ℂ, E × (Fin g → ℂ)) ω (s ∘ C) (b, z) :=
      (show ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω s
        (C (b, z)) from hsf₀).comp (b, z) hC
    exact (show ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ))
      ω d ((s ∘ C) (b, z)) from hd).comp (b, z) hsC
  · change ContMDiffAt _ _ _ (C.symm ∘ s.symm ∘ d.symm) (e₀ (b, z))
    rw [he₀]
    have hdt : d.symm q = (t, w) := hdq ▸ d.left_inv htw
    have hst : s.symm (t, w) = (t, z) := hsz ▸ s.left_inv hsp
    rw [hsz] at hsi₀
    have hsi' : ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ))
        ω s.symm (d.symm q) := by rwa [hdt]
    have hdsi := hsi'.comp q hdi
    have hcsi : ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ))
        ω C.symm (t, z) :=
      by
        change ContMDiffAt 𝓘(ℂ, E × (Fin g → ℂ))
          (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω
          (fun x ↦ (c.symm x.1, x.2)) (t, z)
        exact (hci.comp (t, z) contDiff_fst.contMDiff.contMDiffAt).prodMk
          contDiff_snd.contMDiff.contMDiffAt
    rw [← hst, ← hdt] at hcsi
    exact hcsi.comp q hdsi

theorem normalized_cover_forward_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) :
    letI := b2f_cs hT.holomorphic fr
    ∀ p : U × (Fin g → ℂ),
      ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
        p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
        ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source := by
  letI := b2f_cs hT.holomorphic fr
  have hcover : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ))
      𝓘(ℂ, E × (Fin g → ℂ)) ω (b2_thetaCover L F U P.coord) := by
    intro x
    obtain ⟨e, hx, he, hf, _⟩ := coverLocalChart L F Q hT g fr U P hU hFlat x
    apply hf.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (he hy).symm
  intro p
  obtain ⟨e, hp, he, _, _⟩ := coverLocalChart L F Q hT g fr U P hU hFlat p
  exact ⟨e, hp, he, hcover.contMDiffOn.congr he⟩

theorem normalized_cover_inverse_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v)
    (e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F))
    (he : Set.EqOn e (b2_thetaCover L F U P.coord) e.source) :
    letI := b2f_cs hT.holomorphic fr
    ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω e.symm e.target := by
  letI := b2f_cs hT.holomorphic fr
  intro y hy
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  obtain ⟨a, ha, hEq, _, hI⟩ := coverLocalChart L F Q hT g fr U P hU hFlat x
  have hay : a x = y := (hEq ha).trans ((he hx).symm.trans (e.right_inv hy))
  rw [hay] at hI
  apply (hI.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hy,
    (e.continuousAt_symm hy).eventually (a.open_source.mem_nhds ha)] with y' hy' hxy'
  have hx' : e.symm y' ∈ e.source := e.map_target hy'
  have haxy : a (e.symm y') = y' :=
    (hEq hxy').trans ((he hx').symm.trans (e.right_inv hy'))
  simpa only [haxy] using (a.left_inv hxy').symm

#print axioms normalized_cover_forward_aux
#print axioms normalized_cover_inverse_aux

end RelativeTorusThetaCover

end HodgeLean.Foundations.Program
