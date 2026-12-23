module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2OpenCharts
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-! # Reformulated bridge of A3-B4a: the normal disk of a slice chart

Let `jZ : X_s ⟶ X` be a morphism of smooth complex schemes, `e` a holomorphic chart of `X_s(ℂ)`
into `ℂʳ × ℂᶜ` with `e y = (u₀, 0)`, and `Φ` a holomorphic chart of `X(ℂ)` into `ℂʳ⁺¹ × ℂᶜ` centred
at `jZ y` whose last first coordinate vanishes on the image of `X_s`. Suppose regular functions on
`X` separate the derivatives of `jZ ∘ e⁻¹` at `e y`, and the first `r` coordinates of `Φ` have
injective derivative along `u ↦ jZ (e⁻¹ (u, 0))`. Then the slice `{Φ₁ = 0}` is, near `jZ y`, the
image of a disk `g₀` in `X_s(ℂ)` through `y`, parametrized by the normal coordinate of `Φ`, along
which the normal coordinate of `e` has invertible derivative. The proof applies the inverse
function theorem twice: to `(u, w) ↦ (Φ₁(u, w), w)`, which solves `Φ₁ = 0` by `u = θ(w)`, and to
`w ↦ Φ₂(θ(w), w)`. Source: Dieudonné, *Foundations of Modern Analysis*, (10.2.5) and (10.2.1);
Grauert–Remmert, *Coherent Analytic Sheaves*, §1.1.5. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry Point Topology Filter
open HodgeLean.Foundations.Analytic

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normal disk of a slice chart. -/
theorem a3b4g_slice_normal_disk (Xs X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Xs.hom] [LocallyOfFiniteType Xs.hom] [QuasiCompact Xs.hom] [IsSeparated Xs.hom]
    [Smooth X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (jZ : Xs ⟶ X) {r c N : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint Xs) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart Xs.hom e) (y : ComplexPoint Xs) (hy : y ∈ e.source)
    (hey : (e y).2 = 0)
    (Φ : OpenPartialHomeomorph (ComplexPoint X) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart X.hom Φ) (hxΦ : Point.map jZ y ∈ Φ.source)
    (hΦ0 : Φ (Point.map jZ y) = 0)
    (hlast : ∀ z : ComplexPoint Xs, Point.map jZ z ∈ Φ.source →
      (Φ (Point.map jZ z)).1 (Fin.last r) = 0)
    (U' : X.left.Opens) (F : Fin N → Γ(X.left, U')) (hxU' : Point.map jZ y ∈ overOpen (X := X) U')
    (D : ((Fin r → ℂ) × (Fin c → ℂ)) →L[ℂ] (Fin N → ℂ)) (hD : Function.Injective D)
    (hFD : HasFDerivAt (fun v l => Point.evaluate (X := X) U' (F l) (Point.map jZ (e.symm v))) D (e y))
    (hG' : Function.Injective (fderiv ℂ (fun u (k : Fin r) =>
      (Φ (Point.map jZ (e.symm (u, 0)))).1 k.castSucc) (e y).1)) :
    ∃ (g₀ : (Fin c → ℂ) → ComplexPoint Xs) (V : Set (Fin c → ℂ)), IsOpen V ∧ 0 ∈ V ∧
      ContinuousOn g₀ V ∧ g₀ 0 = y ∧
      (∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = Point.map jZ (g₀ v)) ∧
      ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
        HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap :
          (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0 := by
  classical
  set v₀ := e y with hv₀
  set x := Point.map jZ y with hx
  have hv₀t : v₀ ∈ e.target := e.map_source hy
  have hey' : v₀ = (v₀.1, 0) := Prod.ext rfl hey
  -- the chart read along `e`
  let Pfun : ((Fin r → ℂ) × (Fin c → ℂ)) → ((Fin (r + 1) → ℂ) × (Fin c → ℂ)) := fun v =>
    Φ (Point.map jZ (e.symm v))
  have hPx : Point.map jZ (e.symm v₀) = x := by rw [hv₀, e.left_inv hy]
  have hPan : AnalyticAt ℂ Pfun v₀ := by
    have h1 : ∀ j, AnalyticAt ℂ (fun v => (Φ (Point.map jZ (e.symm v))).1 j) v₀ := fun j =>
      a3b4g_holFun_comp_chart_analytic Xs X jZ e he Φ.source Φ.open_source
        (fun z => (Φ z).1 j) (hΦ.1 j) v₀ hv₀t (by rw [hPx]; exact hxΦ)
    have h2 : ∀ j, AnalyticAt ℂ (fun v => (Φ (Point.map jZ (e.symm v))).2 j) v₀ := fun j =>
      a3b4g_holFun_comp_chart_analytic Xs X jZ e he Φ.source Φ.open_source
        (fun z => (Φ z).2 j) (hΦ.2 j) v₀ hv₀t (by rw [hPx]; exact hxΦ)
    exact (analyticAt_pi_iff.mpr h1).prod (analyticAt_pi_iff.mpr h2)
  have hPcont : ContinuousAt (fun v => Point.map jZ (e.symm v)) v₀ :=
    (Point.continuous_map jZ).continuousAt.comp (e.continuousAt_symm hv₀t)
  have hPsrc : ∀ᶠ v in 𝓝 v₀, Point.map jZ (e.symm v) ∈ Φ.source ∧ v ∈ e.target := by
    filter_upwards [hPcont.preimage_mem_nhds (Φ.open_source.mem_nhds (by rw [hPx]; exact hxΦ)),
      e.open_target.mem_nhds hv₀t] with v hv hvt
    exact ⟨hv, hvt⟩
  -- injectivity of the derivative of `Pfun`
  have hPinj : Function.Injective (fderiv ℂ Pfun v₀) := by
    let Fc : ((Fin (r + 1) → ℂ) × (Fin c → ℂ)) → (Fin N → ℂ) := fun w l =>
      Point.evaluate (X := X) U' (F l) (Φ.symm w)
    have hΦx : Φ x ∈ Φ.target := Φ.map_source hxΦ
    have hFcan : AnalyticAt ℂ Fc (Φ x) := by
      rw [analyticAt_pi_iff]
      intro l
      exact a3b4a_classHolomorphicChart_function_analytic X Φ hΦ _ (isOpen_overOpen (X := X) U')
        (fun z => Point.evaluate (X := X) U' (F l) z) (f4_isHolFun_evaluate X U' (F l)) (Φ x) hΦx
        (by rw [Φ.left_inv hxΦ]; exact hxU')
    have hFcan' : AnalyticAt ℂ Fc (Pfun v₀) := by
      change AnalyticAt ℂ Fc (Φ (Point.map jZ (e.symm v₀)))
      rw [hPx]
      exact hFcan
    have hcomp := hFcan'.differentiableAt.hasFDerivAt.comp v₀ hPan.differentiableAt.hasFDerivAt
    have heq : (fun v l => Point.evaluate (X := X) U' (F l) (Point.map jZ (e.symm v))) =ᶠ[𝓝 v₀]
        Fc ∘ Pfun := by
      filter_upwards [hPsrc] with v hv
      funext l
      change _ = Point.evaluate (X := X) U' (F l) (Φ.symm (Φ (Point.map jZ (e.symm v))))
      rw [Φ.left_inv hv.1]
    have huniq := hFD.unique (hcomp.congr_of_eventuallyEq heq)
    intro a b hab
    apply hD
    rw [huniq]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hab]
  -- the slice equation and its solution
  let R : (Fin (r + 1) → ℂ) →L[ℂ] (Fin r → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.castSucc
  let G₂ : ((Fin r → ℂ) × (Fin c → ℂ)) → (Fin r → ℂ) := fun v => R (Pfun v).1
  have hG₂an : AnalyticAt ℂ G₂ v₀ :=
    (R.analyticAt _).comp (analyticAt_fst.comp hPan)
  let Ψ : ((Fin r → ℂ) × (Fin c → ℂ)) → ((Fin r → ℂ) × (Fin c → ℂ)) := fun v => (G₂ v, v.2)
  have hΨan : AnalyticAt ℂ Ψ v₀ := hG₂an.prod analyticAt_snd
  have hΨD : fderiv ℂ Ψ v₀ = (fderiv ℂ G₂ v₀).prod (ContinuousLinearMap.snd ℂ _ _) :=
    (hG₂an.differentiableAt.hasFDerivAt.prodMk
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin c → ℂ)).hasFDerivAt).fderiv
  let inl0 : (Fin r → ℂ) → (Fin r → ℂ) × (Fin c → ℂ) := fun u => (u, 0)
  have hinl : inl0 v₀.1 = v₀ := hey'.symm
  have hG₂inl : fderiv ℂ (fun u (k : Fin r) => (Φ (Point.map jZ (e.symm (u, 0)))).1 k.castSucc)
      v₀.1 = (fderiv ℂ G₂ v₀).comp (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)) := by
    have h1 : HasFDerivAt G₂ (fderiv ℂ G₂ v₀) (inl0 v₀.1) := by
      rw [hinl]
      exact hG₂an.differentiableAt.hasFDerivAt
    exact (h1.comp v₀.1 (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)).hasFDerivAt).fderiv
  have hΨinj : Function.Injective (fderiv ℂ Ψ v₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ξ, ω⟩ h0
    rw [hΨD] at h0
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h0
    obtain ⟨h1, h2⟩ := h0
    subst h2
    have h3 : fderiv ℂ (fun u (k : Fin r) => (Φ (Point.map jZ (e.symm (u, 0)))).1 k.castSucc)
        v₀.1 ξ = 0 := by
      rw [hG₂inl]
      exact h1
    have := hG' (h3.trans (map_zero _).symm)
    rw [this]
    rfl
  have hΨsurj : Function.Surjective (fderiv ℂ Ψ v₀) :=
    LinearMap.injective_iff_surjective.mp hΨinj
  let EΨ : ((Fin r → ℂ) × (Fin c → ℂ)) ≃L[ℂ] ((Fin r → ℂ) × (Fin c → ℂ)) :=
    (LinearEquiv.ofBijective (fderiv ℂ Ψ v₀ : _ →ₗ[ℂ] _) ⟨hΨinj, hΨsurj⟩).toContinuousLinearEquiv
  have hEΨ : (EΨ : _ →L[ℂ] _) = fderiv ℂ Ψ v₀ := by
    ext p <;> rfl
  have hΨs : HasStrictFDerivAt Ψ (EΨ : _ →L[ℂ] _) v₀ := by
    rw [hEΨ]
    exact hΨan.hasStrictFDerivAt
  let Ψe := hΨs.toOpenPartialHomeomorph Ψ
  have hv₀Ψ : v₀ ∈ Ψe.source := hΨs.mem_toOpenPartialHomeomorph_source
  have hΨ0 : Ψ v₀ = 0 := by
    have hP0 : Pfun v₀ = 0 := by
      change Φ (Point.map jZ (e.symm v₀)) = 0
      rw [hPx]
      exact hΦ0
    change (R (Pfun v₀).1, v₀.2) = 0
    rw [hP0, hey]
    simp
  have hΨinv : AnalyticAt ℂ Ψe.symm (Ψe v₀) :=
    Ψe.analyticAt_symm' hv₀Ψ hΨan (by exact hΨs.hasFDerivAt.fderiv)
  have hΨt : Ψe v₀ ∈ Ψe.target := Ψe.map_source hv₀Ψ
  let Λ : (Fin c → ℂ) → ((Fin r → ℂ) × (Fin c → ℂ)) := fun w => Ψe.symm (0, w)
  have hΨe0 : Ψe v₀ = (0, 0) := hΨ0
  have hΛan : AnalyticAt ℂ Λ 0 := by
    have h1 : AnalyticAt ℂ Ψe.symm ((0 : Fin r → ℂ), (0 : Fin c → ℂ)) := by
      rw [← hΨe0]
      exact hΨinv
    exact h1.comp ((ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin c → ℂ)).analyticAt 0)
  have hΛ0 : Λ 0 = v₀ := by
    change Ψe.symm (0, 0) = v₀
    rw [← hΨe0, Ψe.left_inv hv₀Ψ]
  have hΛt : ∀ᶠ w in 𝓝 (0 : Fin c → ℂ), ((0 : Fin r → ℂ), w) ∈ Ψe.target := by
    have hc : ContinuousAt (fun w : Fin c → ℂ => ((0 : Fin r → ℂ), w)) 0 :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hc.preimage_mem_nhds (Ψe.open_target.mem_nhds (by rw [← hΨe0]; exact hΨt))
  have hΛeq : ∀ w, ((0 : Fin r → ℂ), w) ∈ Ψe.target → G₂ (Λ w) = 0 ∧ (Λ w).2 = w := by
    intro w hw
    have := Ψe.right_inv hw
    change Ψ (Λ w) = (0, w) at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hΛc : ContinuousAt Λ 0 := hΛan.continuousAt
  have hΛsrc : ∀ᶠ w in 𝓝 (0 : Fin c → ℂ), Point.map jZ (e.symm (Λ w)) ∈ Φ.source ∧
      Λ w ∈ e.target := by
    have := hΛc.preimage_mem_nhds (by rw [hΛ0]; exact hPsrc)
    exact this
  -- the normal coordinate along the slice
  let κ : (Fin c → ℂ) → (Fin c → ℂ) := fun w => (Pfun (Λ w)).2
  have hPan' : AnalyticAt ℂ Pfun (Λ 0) := by rw [hΛ0]; exact hPan
  have hκan : AnalyticAt ℂ κ 0 := analyticAt_snd.comp (hPan'.comp hΛan)
  have hκ0 : κ 0 = 0 := by
    change (Pfun (Λ 0)).2 = 0
    rw [hΛ0]
    change (Φ (Point.map jZ (e.symm v₀))).2 = 0
    rw [hPx, hΦ0]
    rfl
  have hfst0 : ∀ᶠ w in 𝓝 (0 : Fin c → ℂ), (Pfun (Λ w)).1 = 0 := by
    filter_upwards [hΛt, hΛsrc] with w hw hws
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact hlast _ hws.1
    · have := congrFun (hΛeq w hw).1 k
      exact this
  have hκinj : Function.Injective (fderiv ℂ κ 0) := by
    have hPΛ : HasFDerivAt (fun w => Pfun (Λ w))
        ((fderiv ℂ Pfun v₀).comp (fderiv ℂ Λ 0)) 0 := by
      have h1 : HasFDerivAt Pfun (fderiv ℂ Pfun v₀) (Λ 0) := by
        rw [hΛ0]
        exact hPan.differentiableAt.hasFDerivAt
      exact h1.comp 0 hΛan.differentiableAt.hasFDerivAt
    have hfstD : (ContinuousLinearMap.fst ℂ _ _).comp
        ((fderiv ℂ Pfun v₀).comp (fderiv ℂ Λ 0)) = 0 := by
      have h1 := hPΛ.fst
      have h2 : HasFDerivAt (fun w => (Pfun (Λ w)).1)
          (0 : (Fin c → ℂ) →L[ℂ] (Fin (r + 1) → ℂ)) 0 :=
        (hasFDerivAt_const 0 0).congr_of_eventuallyEq hfst0
      exact h1.unique h2
    have hsndD : (ContinuousLinearMap.snd ℂ _ _).comp
        ((fderiv ℂ Pfun v₀).comp (fderiv ℂ Λ 0)) = fderiv ℂ κ 0 :=
      (hPΛ.snd.unique hκan.differentiableAt.hasFDerivAt)
    have hΛinj : Function.Injective (fderiv ℂ Λ 0) := by
      have h1 : HasFDerivAt (fun w => (Λ w).2)
          ((ContinuousLinearMap.snd ℂ _ _).comp (fderiv ℂ Λ 0)) 0 :=
        hΛan.differentiableAt.hasFDerivAt.snd
      have h2 : HasFDerivAt (fun w => (Λ w).2) (ContinuousLinearMap.id ℂ (Fin c → ℂ)) 0 :=
        (hasFDerivAt_id (0 : Fin c → ℂ)).congr_of_eventuallyEq
          (hΛt.mono fun w hw => (hΛeq w hw).2)
      have h3 := h1.unique h2
      intro a b hab
      have ha := congrArg (fun L : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ) => L a) h3
      have hb := congrArg (fun L : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ) => L b) h3
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.id_apply] at ha hb
      calc a = (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin c → ℂ)) (fderiv ℂ Λ 0 a) := ha.symm
        _ = (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin c → ℂ)) (fderiv ℂ Λ 0 b) := by rw [hab]
        _ = b := hb
    rw [injective_iff_map_eq_zero]
    intro ω hω
    apply hΛinj
    rw [map_zero]
    apply hPinj
    rw [map_zero]
    apply Prod.ext
    · have := congrArg (fun L : (Fin c → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) => L ω) hfstD
      simpa using this
    · have := congrArg (fun L : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ) => L ω) hsndD
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.coe_snd'] at this
      rw [this, hω]
      rfl
  have hκsurj : Function.Surjective (fderiv ℂ κ 0) :=
    LinearMap.injective_iff_surjective.mp hκinj
  let Eκ : (Fin c → ℂ) ≃L[ℂ] (Fin c → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ κ 0 : _ →ₗ[ℂ] _) ⟨hκinj, hκsurj⟩).toContinuousLinearEquiv
  have hEκ : (Eκ : _ →L[ℂ] _) = fderiv ℂ κ 0 := by
    ext p <;> rfl
  have hκs : HasStrictFDerivAt κ (Eκ : _ →L[ℂ] _) 0 := by
    rw [hEκ]
    exact hκan.hasStrictFDerivAt
  let κe := hκs.toOpenPartialHomeomorph κ
  let lam : (Fin c → ℂ) → (Fin c → ℂ) := κe.symm
  have h0κ : (0 : Fin c → ℂ) ∈ κe.source := hκs.mem_toOpenPartialHomeomorph_source
  have hκet : (0 : Fin c → ℂ) ∈ κe.target := by
    have := κe.map_source h0κ
    change κ 0 ∈ κe.target at this
    rwa [hκ0] at this
  have hlam0 : lam 0 = 0 := by
    have := κe.left_inv h0κ
    change κe.symm (κ 0) = 0 at this
    rwa [hκ0] at this
  have hlamD : HasFDerivAt lam (Eκ.symm : _ →L[ℂ] _) 0 := by
    have := hκs.to_localInverse.hasFDerivAt
    rw [hκ0] at this
    exact this
  have hlamc : ContinuousAt lam 0 := hlamD.continuousAt
  -- the good neighbourhood
  have hgood : ∀ᶠ v in 𝓝 (0 : Fin c → ℂ), v ∈ κe.target ∧
      ((0 : Fin r → ℂ), lam v) ∈ Ψe.target ∧
      (Point.map jZ (e.symm (Λ (lam v))) ∈ Φ.source ∧ Λ (lam v) ∈ e.target) := by
    have h1 : ∀ᶠ v in 𝓝 (0 : Fin c → ℂ), v ∈ κe.target := κe.open_target.mem_nhds hκet
    have h2 := hlamc.preimage_mem_nhds (by rw [hlam0]; exact hΛt.and hΛsrc)
    filter_upwards [h1, h2] with v hv1 hv2
    exact ⟨hv1, hv2⟩
  obtain ⟨V, hVsub, hVopen, h0V⟩ := mem_nhds_iff.mp hgood
  let g₀ : (Fin c → ℂ) → ComplexPoint Xs := fun v => e.symm (Λ (lam v))
  refine ⟨g₀, V, hVopen, h0V, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h2, h3, h4⟩ := hVsub hv
    have hc1 : ContinuousAt lam v := κe.continuousAt_symm h1
    have hc2 : ContinuousAt Λ (lam v) :=
      (Ψe.continuousAt_symm h2).comp (continuous_const.prodMk continuous_id).continuousAt
    have hc3 : ContinuousAt e.symm (Λ (lam v)) := e.continuousAt_symm h4
    exact (ContinuousAt.comp (g := e.symm) (f := fun w => Λ (lam w)) hc3
      (hc2.comp hc1)).continuousWithinAt
  · change e.symm (Λ (lam 0)) = y
    rw [hlam0, hΛ0, hv₀, e.left_inv hy]
  · intro v hv
    obtain ⟨h1, h2, h3, h4⟩ := hVsub hv
    have hΦz : Φ (Point.map jZ (g₀ v)) = (0, v) := by
      apply Prod.ext
      · change (Pfun (Λ (lam v))).1 = 0
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact hlast _ h3
        · exact congrFun (hΛeq _ h2).1 k
      · change κ (lam v) = v
        exact κe.right_inv h1
    refine ⟨hΦz ▸ Φ.map_source h3, ?_⟩
    rw [← hΦz, Φ.left_inv h3]
  · refine ⟨LinearMap.toMatrix' (Eκ.symm : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)).toLinearMap, ?_, ?_⟩
    · rw [LinearMap.det_toMatrix']
      exact (LinearEquiv.isUnit_det' (Eκ.symm : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ))).ne_zero
    · have hmat : ((LinearMap.toMatrix' (Eκ.symm : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)).toLinearMap
          ).mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) =
          (Eκ.symm : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) := by
        apply ContinuousLinearMap.coe_injective
        change (LinearMap.toMatrix' (Eκ.symm : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)).toLinearMap).mulVecLin =
          ((Eκ.symm : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)).toLinearMap)
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [hmat]
      refine hlamD.congr_of_eventuallyEq ?_
      filter_upwards [hVopen.mem_nhds h0V] with v hv
      obtain ⟨h1, h2, h3, h4⟩ := hVsub hv
      change (e (e.symm (Λ (lam v)))).2 = lam v
      rw [e.right_inv h4, (hΛeq _ h2).2]

end HodgeLean.Adapters
