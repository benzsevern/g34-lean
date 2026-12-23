module

public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmertSteinPart1

@[expose] public section

noncomputable section

open Set Filter Topology Polynomial

namespace HodgeLean.Foundations.Analytic

open HodgeLean.Foundations
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6

/-! ### Local sheets over the base off the projected exceptional set -/

/-- Finite parameters along a linear map at a point isolated in its fibre, in the form used by
the local sheet construction. -/
theorem anr_finpar (N d : ℕ) (C : Set (Fin (N + 1) → ℂ)) (y : Fin (N + 1) → ℂ) (hy : y ∈ C)
    (U : Set (Fin (N + 1) → ℂ)) (hU : IsOpen U) (hyU : y ∈ U) (m : ℕ)
    (f : Fin m → (Fin (N + 1) → ℂ) → ℂ) (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hUC : ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hiso : ∀ᶠ y' in 𝓝 y, y' ∈ C → L y' = L y → y' = y) :
    ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (N + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (N + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b := by
  intro Q hQ
  have hfin := adim9_local_finite_all N d C y hy U hU hyU m f hf hUC L hiso Q hQ
  refine ⟨_, hfin, fun a h _ ha b hb ↦ ?_⟩
  have hb' : Germ.ofFun (fun z ↦ h (L z)) = b.val := by simpa [map_add] using hb
  change Ideal.Quotient.mk Q (adim9_pb L a) = Ideal.Quotient.mk Q b
  rw [show adim9_pb L a = b from Subtype.ext ((adim9_pb_rep L a h ha).symm.trans hb')]

/-- Over a neighbourhood of a parameter whose whole fibre in the box consists of points of a
pure set, the fibres are enumerated by finitely many analytic sheets off a nowhere locally zero
hypersurface. -/
theorem anr_good_base (N d : ℕ) (B K : Set (Fin (N + 1) → ℂ)) (hKc : IsClosed K)
    (hBK : B ⊆ K)
    (hBloc : ∀ y ∈ B, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0))
    (hpure : ∀ y ∈ B, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) B y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (ξ : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) (a : Fin (N + 1) → ℂ) (R r : ℝ)
    (hsph : ∀ z ∈ K, ‖z - a‖ = R → r ≤ ‖ξ z - ξ a‖)
    (G : Set (Fin (d + 1) → ℂ)) (hGo : IsOpen G) (hGball : G ⊆ Metric.ball (ξ a) r)
    (hKB : ∀ z ∈ K, ‖z - a‖ < R → ξ z ∈ G → z ∈ B)
    (w : Fin (d + 1) → ℂ) (hw : w ∈ G) :
    ∃ (U : Set (Fin (d + 1) → ℂ)) (δ : (Fin (d + 1) → ℂ) → ℂ) (M : ℕ),
      IsOpen U ∧ w ∈ U ∧ U ⊆ G ∧ AnalyticOnNhd ℂ δ U ∧
      (∀ v ∈ U, ¬ (δ =ᶠ[𝓝 v] fun _ ↦ 0)) ∧
      ∀ v ∈ U, δ v ≠ 0 → ∃ k, k ≤ M ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r' : Fin k → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ)),
        IsOpen W ∧ v ∈ W ∧ W ⊆ U ∧ (∀ j, AnalyticOnNhd ℂ (r' j) W) ∧
        ∀ v' ∈ W, Function.Injective (fun j ↦ r' j v') ∧
          ∀ z, (z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = v') ↔ ∃ j, r' j v' = z := by
  classical
  have hw' : ‖w - ξ a‖ < r := by
    have := hGball hw
    rwa [Metric.mem_ball, dist_eq_norm] at this
  have hballR : IsOpen {z : Fin (N + 1) → ℂ | ‖z - a‖ < R} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  set Fw := {z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = w}
  have hFw : Fw = {z | z ∈ K ∧ ‖z - a‖ < R ∧ ξ z = w} := by
    ext z
    constructor
    · rintro ⟨hz, hzR, hzw⟩
      exact ⟨hBK hz, hzR, hzw⟩
    · rintro ⟨hz, hzR, hzw⟩
      exact ⟨hKB z hz hzR (hzw ▸ hw), hzR, hzw⟩
  have hFwc : IsCompact Fw := by
    rw [hFw]; exact anr_box_fibre_compact K hKc ξ a R r hsph w hw'
  have hFwf : Fw.Finite := adim9_compact_analytic_finite (N + 1) Fw hFwc fun z hz ↦
    anr_fibre_loc B z (hBloc z hz.1) ξ w a R hz.2.1
  have hiso : ∀ y ∈ Fw, ∀ᶠ y' in 𝓝 y, y' ∈ B → ξ y' = ξ y → y' = y := by
    intro y hy
    have hcl : IsClosed (Fw \ {y}) := (hFwf.subset sdiff_subset).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl),
      hballR.mem_nhds hy.2.1] with y' hy' hy'R hy'B hξ
    by_contra hne
    exact hy' ⟨⟨hy'B, hy'R, hξ.trans hy.2.2⟩, hne⟩
  obtain ⟨Us, hUs, hdisj⟩ := hFwf.t2_separation
  have hdata : ∀ y ∈ Fw, ∃ (O : Set (Fin (N + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K' : ℕ), IsOpen O ∧ y ∈ O ∧
      O ⊆ Us y ∩ {z | ‖z - a‖ < R} ∧ IsOpen V ∧
      ξ y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K' ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ B ∧ z ∈ O ∧ ξ z = v) ↔ ∃ j, r j v = z := by
    intro y hy
    obtain ⟨U, hU, hyU, m, f, hf, hUB⟩ := hBloc y hy.1
    exact adim9_local_sheets_at N d B ξ y hy.1 ⟨U, hU, hyU, m, f, hf, hUB⟩ (hpure y hy.1)
      (anr_finpar N d B y hy.1 U hU hyU m f hf hUB ξ (hiso y hy)) _
      (((hUs y).2.inter hballR).mem_nhds ⟨(hUs y).1, hy.2.1⟩)
  choose! O V δ K' hOo hyO hOU hVo hyV hδ hnz hsh using hdata
  set Fs := hFwf.toFinset
  have hFs : ∀ y, y ∈ Fs ↔ y ∈ Fw := fun y ↦ Set.Finite.mem_toFinset _
  have hOUn : IsOpen (⋃ y ∈ Fs, O y) := isOpen_biUnion fun y hy ↦ hOo y ((hFs y).mp hy)
  have htube := anr_box_tube K hKc ξ a R r hsph w hw' _ hOUn fun z hz hzR hzw ↦ by
    have hzF : z ∈ Fw := ⟨hKB z hz hzR (hzw ▸ hw), hzR, hzw⟩
    exact mem_biUnion ((hFs z).mpr hzF) (hyO z hzF)
  set U := G ∩ (⋂ y ∈ Fs, V y) ∩
    interior {v | ∀ z ∈ K, ‖z - a‖ < R → ξ z = v → z ∈ ⋃ y ∈ Fs, O y}
  have hUo : IsOpen U := (hGo.inter (isOpen_biInter_finset fun y hy ↦
    hVo y ((hFs y).mp hy))).inter isOpen_interior
  have hUV : ∀ v ∈ U, ∀ y ∈ Fs, v ∈ V y := fun v hv y hy ↦ mem_iInter₂.mp hv.1.2 y hy
  have hcover : ∀ v ∈ U, ∀ z, z ∈ B → ‖z - a‖ < R → ξ z = v → ∃ y ∈ Fs, z ∈ O y := by
    intro v hv z hz hzR hzv
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (interior_subset hv.2 z (hBK hz) hzR hzv)
    exact ⟨y, hy, hzy⟩
  have hwU : w ∈ U := by
    refine ⟨⟨hw, mem_iInter₂.mpr fun y hy ↦ ?_⟩, mem_interior_iff_mem_nhds.mpr htube⟩
    have := hyV y ((hFs y).mp hy)
    rwa [((hFs y).mp hy).2.2] at this
  refine ⟨U, fun v ↦ ∏ y ∈ Fs, δ y v, ∑ y ∈ Fs, K' y, hUo, hwU, fun v hv ↦ hv.1.1,
    fun v hv ↦ Finset.analyticAt_fun_prod _ fun y hy ↦
      hδ y ((hFs y).mp hy) v (hUV v hv y hy), ?_, ?_⟩
  · intro v hv hev
    have hfr := adim9_frequently_ne_zero_finset Fs V (fun y hy ↦ hVo y ((hFs y).mp hy)) δ
      (fun y hy ↦ (hδ y ((hFs y).mp hy)).continuousOn)
      (fun y hy ↦ hnz y ((hFs y).mp hy)) v fun y hy ↦ hUV v hv y hy
    obtain ⟨u, hu, hu0⟩ := (hfr.and_eventually hev).exists
    exact (Finset.prod_ne_zero_iff.mpr fun y hy ↦ (hu y hy).2) hu0
  · intro v hv hδv
    have hδy : ∀ y ∈ Fs, δ y v ≠ 0 := fun y hy ↦ Finset.prod_ne_zero_iff.mp hδv y hy
    choose! k hkK W r hWo hvW hra hr using fun y (hy : y ∈ Fs) ↦
      hsh y ((hFs y).mp hy) v (hUV v hv y hy) (hδy y hy)
    let σ := Σ y : Fs, Fin (k y)
    let e := Fintype.equivFin σ
    let R' : Fin (Fintype.card σ) → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ) := fun j ↦
      r (e.symm j).1 (e.symm j).2
    set W' := U ∩ ⋂ y ∈ Fs, W y
    have hW'o : IsOpen W' := hUo.inter (isOpen_biInter_finset fun y hy ↦ hWo y hy)
    have hW'W : ∀ v' ∈ W', ∀ y ∈ Fs, v' ∈ W y := fun v' hv' y hy ↦ mem_iInter₂.mp hv'.2 y hy
    refine ⟨Fintype.card σ, ?_, W', R', hW'o, ⟨hv, mem_iInter₂.mpr fun y hy ↦ hvW y hy⟩,
      inter_subset_left, fun j ↦ ?_, fun v' hv' ↦ ⟨?_, fun z ↦ ?_⟩⟩
    · rw [Fintype.card_sigma, ← Finset.sum_coe_sort Fs K']
      exact Finset.sum_le_sum fun y _ ↦ by simpa using hkK y y.2
    · exact (hra _ (e.symm j).1.2 _).mono fun v' hv' ↦ hW'W v' hv' _ (e.symm j).1.2
    · have key : ∀ a b : σ, r a.1 a.2 v' = r b.1 b.2 v' → a = b := by
        rintro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h
        have hz₁ := ((hr y₁ y₁.2 v' (hW'W v' hv' _ y₁.2)).2 _).mpr ⟨j₁, rfl⟩
        have hz₂ := ((hr y₂ y₂.2 v' (hW'W v' hv' _ y₂.2)).2 _).mpr ⟨j₂, h.symm⟩
        have hy : y₁ = y₂ := by
          by_contra hne
          have hne' : y₁.val ≠ y₂.val := fun h ↦ hne (Subtype.ext h)
          have hd := hdisj ((hFs _).mp y₁.2) ((hFs _).mp y₂.2) hne'
          exact Set.disjoint_left.mp hd (hOU _ ((hFs _).mp y₁.2) hz₁.2.1).1
            (hOU _ ((hFs _).mp y₂.2) hz₂.2.1).1
        subst hy
        have := (hr y₁ y₁.2 v' (hW'W v' hv' _ y₁.2)).1 h
        simp only at this
        subst this
        rfl
      intro i j hij
      exact e.symm.injective (key _ _ hij)
    · constructor
      · rintro ⟨hzB, hzR, hzv⟩
        obtain ⟨y, hy, hzy⟩ := hcover v' hv'.1 z hzB hzR hzv
        obtain ⟨j, hj⟩ := ((hr y hy v' (hW'W v' hv' y hy)).2 z).mp ⟨hzB, hzy, hzv⟩
        refine ⟨e ⟨⟨y, hy⟩, j⟩, ?_⟩
        change (fun x : σ ↦ r x.1 x.2 v') (e.symm (e _)) = z
        rw [e.symm_apply_apply]
        exact hj
      · rintro ⟨j, rfl⟩
        obtain ⟨hzB, hzO, hzv⟩ := ((hr _ (e.symm j).1.2 v'
          (hW'W v' hv' _ (e.symm j).1.2)).2 _).mpr ⟨(e.symm j).2, rfl⟩
        exact ⟨hzB, (hOU _ ((hFs _).mp (e.symm j).1.2) hzO).2, hzv⟩

/-- No neighbourhood of a point of a pure set that is isolated in its fibre lies over a
hypersurface that is not locally zero at its parameter. -/
theorem anr_thin_at (N d : ℕ) (B : Set (Fin (N + 1) → ℂ)) (y : Fin (N + 1) → ℂ) (hy : y ∈ B)
    (hBloc : ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0))
    (hpure : ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) B y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (ξ : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hiso : ∀ᶠ y' in 𝓝 y, y' ∈ B → ξ y' = ξ y → y' = y)
    (V : Set (Fin (d + 1) → ℂ)) (hV : IsOpen V) (hyV : ξ y ∈ V)
    (h : (Fin (d + 1) → ℂ) → ℂ) (hh : AnalyticAt ℂ h (ξ y))
    (hnz : ¬ (h =ᶠ[𝓝 (ξ y)] fun _ ↦ 0)) :
    y ∈ closure (B ∩ ξ ⁻¹' {w | w ∈ V ∧ h w ≠ 0}) := by
  obtain ⟨U, hU, hyU, m, f, hf, hUB⟩ := hBloc
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes (adim9b_germ_ideal_ne_top (N + 1) B y hy)
  have : Q.IsPrime := hQ.1.1
  obtain ⟨θ, hθ, hcomp⟩ := anr_finpar N d B y hy U hU hyU m f hf hUB ξ hiso Q hQ
  have hinj := adim9_injective_of_finite_of_dim d θ hθ (hpure Q hQ)
  refine adim9_thin_of_injective_parameters N d B ξ y Q hQ θ hinj (fun a h' ha' hra b hb ↦
    hcomp a h' ha' hra b ?_) V hV hyV h hh hnz
  simpa [map_add] using hb

/-- A point of the closure of a set lying in an open set is in the closure of the part of the
set inside the open set. -/
theorem anr_mem_closure_inter_open {X : Type*} [TopologicalSpace X] {S O : Set X} {y : X}
    (hy : y ∈ closure S) (hO : IsOpen O) (hyO : y ∈ O) : y ∈ closure (S ∩ O) := by
  rw [mem_closure_iff_frequently] at hy ⊢
  exact (hy.and_eventually (hO.mem_nhds hyO)).mono fun z hz ↦ hz

/-- Fibres in the box over a parameter whose fibre avoids the exceptional set are finite. -/
theorem anr_fib_finite {n p : ℕ} (B K : Set (Fin n → ℂ)) (hKc : IsClosed K) (hBK : B ⊆ K)
    (hBloc : ∀ y ∈ B, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin n → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0))
    (ξ : (Fin n → ℂ) →L[ℂ] (Fin p → ℂ)) (a : Fin n → ℂ) (R r : ℝ)
    (hsph : ∀ z ∈ K, ‖z - a‖ = R → r ≤ ‖ξ z - ξ a‖) (w : Fin p → ℂ) (hw : ‖w - ξ a‖ < r)
    (hKB : ∀ z ∈ K, ‖z - a‖ < R → ξ z = w → z ∈ B) :
    {z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = w}.Finite := by
  have hFw : {z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = w} = {z | z ∈ K ∧ ‖z - a‖ < R ∧ ξ z = w} := by
    ext z
    constructor
    · rintro ⟨hz, hzR, hzw⟩
      exact ⟨hBK hz, hzR, hzw⟩
    · rintro ⟨hz, hzR, hzw⟩
      exact ⟨hKB z hz hzR hzw, hzR, hzw⟩
  have hc : IsCompact {z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = w} := by
    rw [hFw]; exact anr_box_fibre_compact K hKc ξ a R r hsph w hw
  exact adim9_compact_analytic_finite n _ hc fun z hz ↦
    anr_fibre_loc B z (hBloc z hz.1) ξ w a R hz.2.1

/-- A point of a finite fibre in the box is isolated in its fibre. -/
theorem anr_fib_iso {n p : ℕ} (B : Set (Fin n → ℂ)) (ξ : (Fin n → ℂ) →L[ℂ] (Fin p → ℂ))
    (a : Fin n → ℂ) (R : ℝ) (y : Fin n → ℂ) (hyR : ‖y - a‖ < R)
    (hfin : {z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = ξ y}.Finite) :
    ∀ᶠ y' in 𝓝 y, y' ∈ B → ξ y' = ξ y → y' = y := by
  have hballR : IsOpen {z : Fin n → ℂ | ‖z - a‖ < R} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hcl : IsClosed ({z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = ξ y} \ {y}) :=
    (hfin.subset sdiff_subset).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl), hballR.mem_nhds hyR]
    with y' hy' hy'R hy'B hξ
  by_contra hne
  exact hy' ⟨⟨hy'B, hy'R, hξ⟩, hne⟩

/-! ### Equations on the box -/

/-- On a box over which the projection is proper, and given a dense set of points of the pure
set isolated in their fibres, the closure of the pure set is cut out by finitely many analytic
equations: monic polynomials in moment observables whose coefficients are the bounded
symmetric functions of the sheets, continued across the projected exceptional set. -/
theorem anr_box_equations (N d : ℕ) (T B : Set (Fin (N + 1) → ℂ)) (hTc : IsClosed T)
    (hTloc : ∀ y ∈ T, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ T ↔ ∀ j, f j z = 0))
    (hdimT : ∀ y ∈ T, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) T y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) ≤ (d : WithBot ℕ∞))
    (hBloc : ∀ y ∈ B, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0))
    (hpure : ∀ y ∈ B, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) B y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hclB : closure B ⊆ B ∪ T)
    (ξ : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) (a : Fin (N + 1) → ℂ) (R r : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hsph : ∀ z ∈ closure B ∪ T, ‖z - a‖ = R → r ≤ ‖ξ z - ξ a‖)
    (DB : Set (Fin (N + 1) → ℂ)) (hDB : DB ⊆ B) (hDBd : B ⊆ closure DB)
    (hDBiso : ∀ y ∈ DB, ∀ᶠ z in 𝓝 y, z ∈ B → ξ z = ξ y → z = y) :
    ∃ (m : ℕ) (f : Fin m → (Fin (N + 1) → ℂ) → ℂ),
      (∀ j, AnalyticOnNhd ℂ (f j) {z | ‖ξ z - ξ a‖ < r ∧ ‖z - a‖ < R}) ∧
      ∀ z ∈ {z | ‖ξ z - ξ a‖ < r ∧ ‖z - a‖ < R}, (z ∈ closure B ↔ ∀ j, f j z = 0) := by
  classical
  set K := closure B ∪ T
  have hKc : IsClosed K := isClosed_closure.union hTc
  have hBK : B ⊆ K := subset_closure.trans subset_union_left
  set V' := Metric.ball (ξ a) r
  set A' := ξ '' {z | z ∈ T ∧ ‖z - a‖ < R ∧ ‖ξ z - ξ a‖ < r}
  obtain ⟨hA'thin, hGo⟩ := anr_image_thin N d T hTc hTloc hdimT ξ a R r
    (fun z hz ↦ hsph z (Or.inr hz))
  set G := V' \ A'
  have hmemV : ∀ v, v ∈ V' ↔ ‖v - ξ a‖ < r := fun v ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
  have hKB : ∀ z ∈ K, ‖z - a‖ < R → ξ z ∈ G → z ∈ B := by
    intro z hz hzR hzG
    have hzr : ‖ξ z - ξ a‖ < r := (hmemV _).mp hzG.1
    rcases hz with hz | hz
    · rcases hclB hz with h | h
      · exact h
      · exact absurd ⟨z, ⟨h, hzR, hzr⟩, rfl⟩ hzG.2
    · exact absurd ⟨z, ⟨hz, hzR, hzr⟩, rfl⟩ hzG.2
  set fib : (Fin (d + 1) → ℂ) → Set (Fin (N + 1) → ℂ) := fun v ↦
    {z | z ∈ B ∧ ‖z - a‖ < R ∧ ξ z = v}
  have hfibfin : ∀ v ∈ G, (fib v).Finite := fun v hv ↦
    anr_fib_finite B K hKc hBK hBloc ξ a R r hsph v ((hmemV v).mp hv.1)
      fun z hz hzR hzv ↦ hKB z hz hzR (hzv ▸ hv)
  -- good parameters and the bad set
  let Good : (Fin (d + 1) → ℂ) → Prop := fun v ↦ ∃ (k : ℕ) (W : Set (Fin (d + 1) → ℂ))
    (r' : Fin k → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ)),
    IsOpen W ∧ v ∈ W ∧ W ⊆ G ∧ (∀ j, AnalyticOnNhd ℂ (r' j) W) ∧
    ∀ v' ∈ W, Function.Injective (fun j ↦ r' j v') ∧ ∀ z, z ∈ fib v' ↔ ∃ j, r' j v' = z
  set E := {v | v ∈ G ∧ ¬ Good v}
  have hEthin : ∀ x ∈ G, ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ G ∧
      ∃ δ : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ δ W ∧
        (∀ y ∈ W, ¬ (δ =ᶠ[𝓝 y] fun _ ↦ 0)) ∧ E ∩ W ⊆ {y | δ y = 0} := by
    intro x hx
    obtain ⟨U, δ, M, hUo, hxU, hUG, hδ, hnz, hsh⟩ := anr_good_base N d B K hKc hBK hBloc
      hpure ξ a R r hsph G hGo sdiff_subset hKB x hx
    refine ⟨U, hUo, hxU, hUG, δ, hδ, hnz, ?_⟩
    rintro v ⟨⟨-, hvgood⟩, hvU⟩
    by_contra hδv
    obtain ⟨k, -, W, r', hWo, hvW, hWU, hra, hr⟩ := hsh v hvU hδv
    exact hvgood ⟨k, W, r', hWo, hvW, hWU.trans hUG, hra, hr⟩
  set D := G \ E
  have hDG : ∀ v ∈ D, Good v := by
    rintro v ⟨hvG, hvE⟩
    by_contra h
    exact hvE ⟨hvG, h⟩
  have hGoodW : ∀ v, Good v → ∃ (k : ℕ) (W : Set (Fin (d + 1) → ℂ))
      (r' : Fin k → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ)),
      IsOpen W ∧ v ∈ W ∧ W ⊆ D ∧ (∀ j, AnalyticOnNhd ℂ (r' j) W) ∧
      ∀ v' ∈ W, Function.Injective (fun j ↦ r' j v') ∧ ∀ z, z ∈ fib v' ↔ ∃ j, r' j v' = z := by
    rintro v ⟨k, W, r', hWo, hvW, hWG, hra, hr⟩
    refine ⟨k, W, r', hWo, hvW, fun v' hv' ↦ ⟨hWG hv', fun hE ↦ hE.2 ?_⟩, hra, hr⟩
    exact ⟨k, W, r', hWo, hv', hWG, hra, hr⟩
  have hDo : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    obtain ⟨k, W, r', hWo, hvW, hWD, -, -⟩ := hGoodW v (hDG v hv)
    exact Filter.mem_of_superset (hWo.mem_nhds hvW) hWD
  have hDconn : IsPreconnected D :=
    anr_thin2_preconnected V' A' E (convex_ball _ _).isPreconnected hA'thin hEthin hDo
  have hDdense : V' ⊆ closure D := anr_thin2_dense V' A' E hA'thin hEthin
  -- the sheet count is constant on the good set
  set sf : (Fin (d + 1) → ℂ) → Finset (Fin (N + 1) → ℂ) := fun v ↦
    if h : (fib v).Finite then h.toFinset else ∅
  have hsf : ∀ v, (fib v).Finite → ∀ z, z ∈ sf v ↔ z ∈ fib v := by
    intro v hv z
    simp only [sf, hv, ↓reduceDIte, Set.Finite.mem_toFinset]
  have hsheetfin : ∀ (k : ℕ) (r' : Fin k → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ)) v',
      (∀ z, z ∈ fib v' ↔ ∃ j, r' j v' = z) → (fib v').Finite := by
    intro k r' v' h
    refine (Set.finite_range fun j ↦ r' j v').subset fun z hz ↦ ?_
    obtain ⟨j, hj⟩ := (h z).mp hz
    exact ⟨j, hj⟩
  have hcardloc : ∀ v ∈ D, ∃ k : ℕ, ∀ᶠ v' in 𝓝 v, (sf v').card = k := by
    intro v hv
    obtain ⟨k, W, r', hWo, hvW, -, -, hr⟩ := hGoodW v (hDG v hv)
    refine ⟨k, Filter.mem_of_superset (hWo.mem_nhds hvW) fun v' hv' ↦ ?_⟩
    have hfin := hsheetfin k r' v' (hr v' hv').2
    exact adim9_fibre_card_of_sheets sf r' v'
      ⟨(hr v' hv').1, fun z ↦ (hsf v' hfin z).trans ((hr v' hv').2 z)⟩
  obtain ⟨v₀, hv₀⟩ : D.Nonempty := by
    have h := hDdense (Metric.mem_ball_self hr)
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at h
    exact h
  set M := (sf v₀).card
  have hcardM : ∀ v ∈ D, (sf v).card = M := by
    intro v hv
    have hcont : ContinuousOn (fun v ↦ (sf v).card) D := by
      intro x hx
      obtain ⟨k, hk⟩ := hcardloc x hx
      exact (continuousAt_const.congr (hk.mono fun v hv ↦ hv.symm)).continuousWithinAt
    exact hDconn.constant_of_mapsTo (T := univ)
      (isDiscrete_iff_discreteTopology.mpr inferInstance) hcont (mapsTo_univ _ _) hv hv₀
  have hsheetsM : ∀ x ∈ D, ∃ (W : Set (Fin (d + 1) → ℂ))
      (r' : Fin M → (Fin (d + 1) → ℂ) → (Fin (N + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ (∀ j, AnalyticOnNhd ℂ (r' j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r' j y) ∧
        ∀ z, z ∈ sf y ↔ ∃ j, r' j y = z := by
    intro x hx
    obtain ⟨k, W, r', hWo, hxW, hWD, hra, hr⟩ := hGoodW x (hDG x hx)
    have hr' : ∀ y ∈ W, Function.Injective (fun j ↦ r' j y) ∧
        ∀ z, z ∈ sf y ↔ ∃ j, r' j y = z := fun y hy ↦
      ⟨(hr y hy).1, fun z ↦ (hsf y (hsheetfin k r' y (hr y hy).2) z).trans ((hr y hy).2 z)⟩
    have hk : k = M := by
      rw [← hcardM x hx, adim9_fibre_card_of_sheets sf r' x (hr' x hxW)]
    subst hk
    exact ⟨W, r', hWo, hxW, hWD, hra, hr'⟩
  -- bounded symmetric coefficients, continued to the base ball
  have hbnd : ∀ x ∈ D, ∀ z ∈ sf x, ‖z‖ ≤ ‖a‖ + R := by
    intro x hx z hz
    have hz' := (hsf x (hfibfin x hx.1) z).mp hz
    calc ‖z‖ = ‖a + (z - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖z - a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + R := by linarith [hz'.2.1]
  have hcoefs : ∀ obs : (Fin (N + 1) → ℂ) →L[ℂ] ℂ, ∃ b : Fin M → (Fin (d + 1) → ℂ) → ℂ,
      (∀ i, AnalyticOnNhd ℂ (b i) V') ∧ ∀ w ∈ D, ∀ t : ℂ,
        (adim9_fibrePolynomial (N + 1) (sf w) obs).eval t =
          t ^ M + ∑ i : Fin M, b i w * t ^ (i : ℕ) := by
    intro obs
    have hRb : 0 ≤ ‖obs‖ * (‖a‖ + R) := by positivity
    have hobs : ∀ x ∈ D, ∀ z ∈ sf x, ‖obs z‖ ≤ ‖obs‖ * (‖a‖ + R) := fun x hx z hz ↦
      (obs.le_opNorm z).trans (mul_le_mul_of_nonneg_left (hbnd x hx z hz) (norm_nonneg _))
    obtain ⟨hcoef, hmon⟩ := adim9_sheet_coefficients_aux (N + 1) (d + 1) M D sf hsheetsM obs
      _ hRb hobs
    have hext : ∀ i : Fin M, ∃ b : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ b V' ∧
        EqOn b (fun w ↦ (adim9_fibrePolynomial (N + 1) (sf w) obs).coeff i) D := by
      intro i
      obtain ⟨F, hF, hFf, -⟩ := anr_thin2_extension V' A' E hA'thin hEthin
        (fun w ↦ (adim9_fibrePolynomial (N + 1) (sf w) obs).coeff i) (hcoef i) _
        (fun x hx ↦ (hmon x hx).2.2.1 i)
      exact ⟨F, hF, hFf⟩
    choose b hb hbeq using hext
    refine ⟨b, hb, fun w hw t ↦ ?_⟩
    obtain ⟨hm, hdeg, -, -⟩ := hmon w hw
    conv_lhs => rw [hm.as_sum, hdeg]
    simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_range (fun i ↦ (adim9_fibrePolynomial (N + 1) (sf w) obs).coeff i *
      t ^ i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbeq i hw]
  -- moment observables and the equations
  let ℓ : Fin (N * M + 1) → (Fin (N + 1) → ℂ) →L[ℂ] ℂ := fun t ↦
    ∑ i : Fin (N + 1), (((t : ℕ) : ℂ) ^ (i : ℕ)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) ↦ ℂ) i
  have hℓ : ∀ t z, ℓ t z = ∑ i : Fin (N + 1), ((t : ℕ) : ℂ) ^ (i : ℕ) * z i := by
    intro t z
    simp [ℓ, sum_apply]
  choose b hb heq using fun t ↦ hcoefs (ℓ t)
  let f : Fin (N * M + 1) → (Fin (N + 1) → ℂ) → ℂ := fun t z ↦
    ℓ t z ^ M + ∑ i : Fin M, b t i (ξ z) * ℓ t z ^ (i : ℕ)
  set Box := {z : Fin (N + 1) → ℂ | ‖ξ z - ξ a‖ < r ∧ ‖z - a‖ < R}
  have hBoxo : IsOpen Box :=
    (isOpen_lt (ξ.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hBoxV : ∀ z ∈ Box, ξ z ∈ V' := fun z hz ↦ (hmemV _).mpr hz.1
  have hfa : ∀ t, AnalyticOnNhd ℂ (f t) Box := by
    intro t z hz
    have hℓa : AnalyticAt ℂ (ℓ t) z := (ℓ t).analyticAt z
    refine (hℓa.pow M).add (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
    exact ((hb t i (ξ z) (hBoxV z hz)).comp (ξ.analyticAt z)).mul (hℓa.pow _)
  set Gs := B ∩ Box ∩ ξ ⁻¹' D
  have hfG : ∀ t, ∀ y ∈ Gs, f t y = 0 := by
    intro t y hy
    have h := heq t (ξ y) hy.2 (ℓ t y)
    simp only [f, ← h, adim9_fibrePolynomial, eval_prod, eval_sub, eval_X, eval_C]
    refine Finset.prod_eq_zero (i := y) ?_ (sub_self _)
    exact (hsf (ξ y) (hfibfin (ξ y) hy.2.1) y).mpr ⟨hy.1.1, hy.1.2.2, rfl⟩
  -- density of the good part
  have hstepG : ∀ y ∈ B, y ∈ Box → ξ y ∈ G → y ∈ closure Gs := by
    intro y hyB hyBox hyG
    obtain ⟨W, hWo, hyW, hWG, δ, hδ, hnz, hEW⟩ := hEthin (ξ y) hyG
    have hiso := anr_fib_iso B ξ a R y hyBox.2 (hfibfin (ξ y) hyG)
    have h1 := anr_thin_at N d B y hyB (hBloc y hyB) (hpure y hyB) ξ hiso W hWo hyW δ
      (hδ _ hyW) (hnz _ hyW)
    refine closure_mono ?_ (anr_mem_closure_inter_open h1 hBoxo hyBox)
    rintro z ⟨⟨hzB, hzW, hδz⟩, hzBox⟩
    exact ⟨⟨hzB, hzBox⟩, hWG hzW, fun hzE ↦ hδz (hEW ⟨hzE, hzW⟩)⟩
  have hstepDB : ∀ y ∈ DB, y ∈ Box → y ∈ closure Gs := by
    intro y hyD hyBox
    have hyB := hDB hyD
    obtain ⟨W, hWo, hyW, hWV, δ, hδ, hnz, hAW⟩ := hA'thin (ξ y) (hBoxV y hyBox)
    have h1 := anr_thin_at N d B y hyB (hBloc y hyB) (hpure y hyB) ξ (hDBiso y hyD) W hWo
      hyW δ (hδ _ hyW) (hnz _ hyW)
    have h2 := anr_mem_closure_inter_open h1 hBoxo hyBox
    rw [← closure_closure (s := Gs)]
    refine closure_mono ?_ h2
    rintro z ⟨⟨hzB, hzW, hδz⟩, hzBox⟩
    exact hstepG z hzB hzBox ⟨hWV hzW, fun hzA ↦ hδz (hAW ⟨hzA, hzW⟩)⟩
  have hdense : ∀ z ∈ closure B, z ∈ Box → z ∈ closure Gs := by
    intro z hz hzBox
    have h1 : closure (B ∩ Box) ⊆ closure Gs := by
      rw [← closure_closure (s := Gs)]
      refine closure_mono fun y hy ↦ ?_
      have hy' := anr_mem_closure_inter_open (hDBd hy.1) hBoxo hy.2
      rw [← closure_closure (s := Gs)]
      have hsubset : DB ∩ Box ⊆ closure Gs :=
        fun x hx ↦ hstepDB x hx.1 hx.2
      exact closure_mono hsubset hy'
    exact h1 (anr_mem_closure_inter_open hz hBoxo hzBox)
  have hfwd : ∀ t, ∀ z ∈ Box, z ∈ closure Gs → f t z = 0 := by
    intro t z hz hzG
    exact ((hfa t z hz).continuousAt.continuousWithinAt).eq_const_of_mem_closure hzG (hfG t)
  -- the converse, by limits of whole fibres over good parameters
  have hbwd : ∀ z ∈ Box, (∀ t, f t z = 0) → z ∈ closure B := by
    intro z hz hf0
    obtain ⟨ws, hwsD, hws⟩ := mem_closure_iff_seq_limit.mp (hDdense (hBoxV z hz))
    let Ep : ℕ → Fin M → Fin (N + 1) → ℂ := fun m j ↦
      ((sf (ws m)).equivFin.symm (Fin.cast (hcardM _ (hwsD m)).symm j) : _)
    have hEmem : ∀ m j, Ep m j ∈ sf (ws m) := fun m j ↦ Finset.coe_mem _
    have hEimg : ∀ m, sf (ws m) = Finset.univ.image (Ep m) := by
      intro m
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hy
        refine ⟨Fin.cast (hcardM _ (hwsD m)) ((sf (ws m)).equivFin ⟨y, hy⟩), ?_⟩
        simp [Ep]
      · rintro ⟨j, rfl⟩
        exact hEmem m j
    have hEinj : ∀ m, Function.Injective (Ep m) := by
      intro m i j hij
      have := Subtype.ext hij
      simpa using (sf (ws m)).equivFin.symm.injective this
    have hEB : ∀ m j, Ep m j ∈ B ∧ ‖Ep m j‖ ≤ ‖a‖ + R := fun m j ↦
      ⟨((hsf _ (hfibfin _ (hwsD m).1) _).mp (hEmem m j)).1, hbnd _ (hwsD m) _ (hEmem m j)⟩
    have hEb : ∀ m, Ep m ∈ Metric.closedBall (0 : Fin M → Fin (N + 1) → ℂ) (‖a‖ + R) := by
      intro m
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ (hEB m j).2
    obtain ⟨Y, -, φ, hφ, hY⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hEb
    have hYj : ∀ j, Tendsto (fun m ↦ Ep (φ m) j) atTop (𝓝 (Y j)) :=
      fun j ↦ ((continuous_apply j).tendsto Y).comp hY
    have hYmem : ∀ j, Y j ∈ closure B := fun j ↦
      isClosed_closure.mem_of_tendsto (hYj j)
        (Eventually.of_forall fun m ↦ subset_closure (hEB (φ m) j).1)
    have hwφ : Tendsto (fun m ↦ ws (φ m)) atTop (𝓝 (ξ z)) := hws.comp hφ.tendsto_atTop
    have hroot : ∀ t, ∃ j, ℓ t z = ℓ t (Y j) := by
      intro t
      set x := ℓ t z
      have hlhs : Tendsto (fun m ↦ x ^ M + ∑ i : Fin M, b t i (ws (φ m)) * x ^ (i : ℕ))
          atTop (𝓝 (f t z)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
        exact (((hb t i (ξ z) (hBoxV z hz)).continuousAt.tendsto).comp hwφ).mul
          tendsto_const_nhds
      have hrhs : Tendsto (fun m ↦ ∏ j, (x - ℓ t (Ep (φ m) j))) atTop
          (𝓝 (∏ j, (x - ℓ t (Y j)))) :=
        tendsto_finsetProd _ fun j _ ↦
          tendsto_const_nhds.sub (((ℓ t).continuous.tendsto _).comp (hYj j))
      have hEq : ∀ m, x ^ M + ∑ i : Fin M, b t i (ws (φ m)) * x ^ (i : ℕ) =
          ∏ j, (x - ℓ t (Ep (φ m) j)) := by
        intro m
        rw [← heq t (ws (φ m)) (hwsD (φ m)) x, hEimg, adim9_fibrePolynomial,
          Finset.prod_image fun a _ b _ h ↦ hEinj (φ m) h]
        simp [eval_prod]
      have hlim := tendsto_nhds_unique (hlhs.congr hEq) hrhs
      rw [hf0 t] at hlim
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hlim.symm
      exact ⟨j, sub_eq_zero.mp hj⟩
    obtain ⟨j, hj⟩ := adim9_moment_observables_separate N M z Y fun t ↦ by
      obtain ⟨j, hj⟩ := hroot t
      exact ⟨j, by rw [← hℓ, ← hℓ, hj]⟩
    exact hj ▸ hYmem j
  exact ⟨N * M + 1, f, hfa, fun z hz ↦ ⟨fun h t ↦ hfwd t z hz (hdense z h hz),
    hbwd z hz⟩⟩

/-! ### Choice of the projection and of the box -/

/-- A set all of whose points are isolated is countable. -/
theorem anr_countable_of_isolated {n : ℕ} (S : Set (Fin n → ℂ))
    (h : ∀ y ∈ S, ∀ᶠ z in 𝓝 y, z ∈ S → z = y) : S.Countable := by
  have : DiscreteTopology S := discreteTopology_of_noAccPts fun x hx hacc ↦ by
    rw [accPt_iff_frequently] at hacc
    obtain ⟨z, ⟨hzx, hzS⟩, hz⟩ := (hacc.and_eventually (h x hx)).exists
    exact hzx (hz hzS)
  have : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Set.countable_coe_iff.mp this

/-- A projection to `ℂ^(d+1)` whose fibre through `a` meets `T` only at `a` near `a` and meets
the pure set in a countable set, and whose fibres through the points of a countable subset of the
pure set are isolated there. -/
theorem anr_choose_projection (N d : ℕ) (T B : Set (Fin (N + 1) → ℂ))
    (hTloc : ∀ y ∈ T, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ T ↔ ∀ j, f j z = 0))
    (hdimT : ∀ y ∈ T, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) T y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) ≤ (d : WithBot ℕ∞))
    (hBloc : ∀ y ∈ B, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0))
    (hdimB : ∀ y ∈ B, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) B y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (a : Fin (N + 1) → ℂ) (ha : a ∈ T) (DB : Set (Fin (N + 1) → ℂ)) (hDBc : DB.Countable)
    (hDB : DB ⊆ B) :
    ∃ ξ : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ),
      (∀ᶠ z in 𝓝 a, z ∈ T → ξ z = ξ a → z = a) ∧
      (B ∩ {z | ξ z = ξ a}).Countable ∧
      ∀ y ∈ DB, ∀ᶠ z in 𝓝 y, z ∈ B → ξ z = ξ y → z = y := by
  have : Countable DB := hDBc.to_subtype
  let S : Option (Option DB) → Set (Fin (N + 1) → ℂ) := fun i ↦ match i with
    | none => T
    | some _ => B
  let bp : Option (Option DB) → Fin (N + 1) → ℂ := fun i ↦ match i with
    | none => a
    | some none => a
    | some (some y) => y
  let e : Option (Option DB) → ℕ := fun i ↦ match i with
    | none => d
    | some _ => d + 1
  have hloc : ∀ i, ∀ y ∈ S i, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ S i ↔ ∀ j, f j z = 0) := by
    rintro (_ | _) y hy
    · exact hTloc y hy
    · exact hBloc y hy
  have hdim : ∀ i, ∀ y ∈ S i, ∀ Q ∈ (adim2_ideal (N + 1)
      (adim2_germ (N + 1) (S i) y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) ≤ (e i : WithBot ℕ∞) := by
    rintro (_ | _) y hy
    · exact hdimT y hy
    · exact hdimB y hy
  obtain ⟨ξ, hξ⟩ := anr_slice S bp e hloc hdim (d + 1)
  have hiso : ∀ i, ∀ y ∈ S i ∩ {z | ξ z = ξ (bp i)},
      ∀ᶠ z in 𝓝 y, z ∈ S i ∩ {z | ξ z = ξ (bp i)} → z = y := by
    intro i y hy
    refine anr_isolated_of_dims _ y hy fun Q hQ ↦ ?_
    have := hξ i y hy Q hQ
    have he : e i - (d + 1) = 0 := by rcases i with _ | _ <;> simp [e]
    rw [he] at this
    exact_mod_cast this
  refine ⟨ξ, ?_, ?_, ?_⟩
  · filter_upwards [hiso none a ⟨ha, rfl⟩] with z hz hzT hzξ
    exact hz ⟨hzT, hzξ⟩
  · exact anr_countable_of_isolated _ fun y hy ↦ hiso (some none) y hy
  · intro y hy
    filter_upwards [hiso (some (some ⟨y, hy⟩)) y ⟨hDB hy, rfl⟩] with z hz hzB hzξ
    exact hz ⟨hzB, hzξ⟩

/-- Radii of a box around a point of the exceptional set on which the projection is proper. -/
theorem anr_choose_radii {n p : ℕ} (T B : Set (Fin n → ℂ)) (hTc : IsClosed T)
    (hclB : closure B ⊆ B ∪ T) (ξ : (Fin n → ℂ) →L[ℂ] (Fin p → ℂ)) (a : Fin n → ℂ)
    (hT : ∀ᶠ z in 𝓝 a, z ∈ T → ξ z = ξ a → z = a) (hB : (B ∩ {z | ξ z = ξ a}).Countable) :
    ∃ R : ℝ, 0 < R ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ closure B ∪ T, ‖z - a‖ = R → r ≤ ‖ξ z - ξ a‖ := by
  obtain ⟨R₀, hR₀, hball⟩ := Metric.eventually_nhds_iff.mp hT
  set Cn := (fun z ↦ ‖z - a‖) '' (B ∩ {z | ξ z = ξ a})
  have hCn : Cn.Countable := hB.image _
  obtain ⟨R, hR, hRC⟩ : ∃ R ∈ Ioo 0 R₀, R ∉ Cn := by
    by_contra h
    push Not at h
    have h0 := hCn.measure_zero MeasureTheory.volume
    have h1 : MeasureTheory.volume (Ioo 0 R₀) = 0 :=
      MeasureTheory.measure_mono_null (fun x hx ↦ h x hx) h0
    rw [Real.volume_Ioo] at h1
    have : (0 : ℝ) < R₀ - 0 := by linarith
    exact absurd h1 (by simpa using this)
  have hsph : ∀ z ∈ closure B ∪ T, ξ z = ξ a → ‖z - a‖ ≠ R := by
    intro z hz hzξ hzR
    have hzT : z ∈ T → False := fun hzT ↦ by
      have hza := hball (show dist z a < R₀ by rw [dist_eq_norm, hzR]; exact hR.2) hzT hzξ
      rw [hza, sub_self, norm_zero] at hzR
      linarith [hR.1]
    rcases hz with hz | hz
    · rcases hclB hz with h | h
      · exact hRC ⟨z, ⟨h, hzξ⟩, hzR⟩
      · exact hzT h
    · exact hzT hz
  obtain ⟨r, hr, hr'⟩ := anr_box_radius (closure B ∪ T) (isClosed_closure.union hTc) ξ a R hsph
  exact ⟨R, hR.1, r, hr, hr'⟩

/-- Local equations of the closure of the pure set at a point of the exceptional set. -/
theorem anr_rs_local (N d : ℕ) (T B : Set (Fin (N + 1) → ℂ)) (hTc : IsClosed T)
    (hTloc : ∀ y ∈ T, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ T ↔ ∀ j, f j z = 0))
    (hdimT : ∀ y ∈ T, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) T y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) ≤ (d : WithBot ℕ∞))
    (hBloc : ∀ y ∈ B, ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0))
    (hpure : ∀ y ∈ B, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) B y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hclB : closure B ⊆ B ∪ T) (a : Fin (N + 1) → ℂ) (ha : a ∈ T) :
    ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ a ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin (N + 1) → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ closure B ↔ ∀ j, f j z = 0) := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense B
  set DB : Set (Fin (N + 1) → ℂ) := Subtype.val '' s
  have hDB : DB ⊆ B := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hDBd : B ⊆ closure DB := by
    intro y hy
    have h1 : (⟨y, hy⟩ : B) ∈ closure s := hsd.closure_eq ▸ mem_univ _
    exact mem_closure_image continuous_subtype_val.continuousAt h1
  obtain ⟨ξ, hξT, hξB, hξD⟩ := anr_choose_projection N d T B hTloc hdimT hBloc
    (fun y hy Q hQ ↦ (hpure y hy Q hQ).le) a ha DB (hsc.image _) hDB
  obtain ⟨R, hR, r, hr, hsph⟩ := anr_choose_radii T B hTc hclB ξ a hξT hξB
  obtain ⟨m, f, hf, hfeq⟩ := anr_box_equations N d T B hTc hTloc hdimT hBloc hpure hclB ξ a R
    r hR hr hsph DB hDB hDBd hξD
  refine ⟨{z | ‖ξ z - ξ a‖ < r ∧ ‖z - a‖ < R},
    (isOpen_lt (ξ.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const),
    ⟨by simp [hr], by simp [hR]⟩, m, f, hf, hfeq⟩

/-! ### The Remmert–Stein extension theorem -/

/-- Closed analyticity in `ℂⁿ` from local equations at each point. -/
theorem anr_isClosedAnalytic_of_local {n : ℕ} (Z : Set (Fin n → ℂ)) (hZ : IsClosed Z)
    (h : ∀ x ∈ Z, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin n → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ Z ↔ ∀ j, f j z = 0)) :
    IsClosedAnalytic (Fin n → ℂ) Z := by
  refine ⟨hZ, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hxU, m, f, hf, hUZ⟩ := h x hx
  refine ⟨U, hU, ?_, ?_, m, f, hf, ?_⟩
  · simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using hxU
  · simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_target, subset_univ]
  · intro z hz
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] using hUZ z hz

/-- Local equations at each point of a closed analytic subset of `ℂⁿ`. -/
theorem anr_loc_of_isClosedAnalytic {n : ℕ} (Z : Set (Fin n → ℂ))
    (hZ : IsClosedAnalytic (Fin n → ℂ) Z) :
    ∀ y ∈ Z, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin n → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ Z ↔ ∀ j, f j z = 0) := by
  intro y hy
  obtain ⟨U, hU, hyU, -, m, f, hf, hUZ⟩ := hZ.2 y hy
  refine ⟨U, hU, ?_, m, f, hf, fun z hz ↦ ?_⟩
  · simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using hyU
  · simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] using hUZ z hz

/-- **Remmert–Stein.** Let `T ⊆ ℂⁿ` be closed analytic of dimension `< p` at each of its points,
and `B ⊆ ℂⁿ \ T` closed analytic in `ℂⁿ \ T` and of pure dimension `p`. Then the closure of `B`
is closed analytic in `ℂⁿ`.
Source: Remmert–Stein, Math. Ann. 126 (1953), 263–306, Satz 13; Demailly, Complex Analytic and
Differential Geometry (2012), II, Theorem 8.7 and its proof, step 2. -/
theorem anr_remmert_stein (n p : ℕ) (T B : Set (Fin n → ℂ))
    (hT : IsClosedAnalytic (Fin n → ℂ) T) (hBT : Disjoint B T)
    (hB : ∀ z ∉ T, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ z ∈ V ∧ Disjoint V T ∧
      ∃ (k : ℕ) (F : (Fin n → ℂ) → (Fin k → ℂ)), AnalyticOnNhd ℂ F V ∧
        ∀ y ∈ V, (y ∈ B ↔ F y = 0))
    (hpure : ∀ z ∈ B, adim2_dimension n (adim2_germ n B z) = ((p : ℕ∞) : WithBot ℕ∞))
    (hdimT : ∀ z ∈ T, adim2_dimension n (adim2_germ n T z) < ((p : ℕ∞) : WithBot ℕ∞)) :
    IsClosedAnalytic (Fin n → ℂ) (closure B) := by
  have hTloc := anr_loc_of_isClosedAnalytic T hT
  -- away from `T` the closure is the set itself, with its own local equations
  have hout : ∀ x ∉ T, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin n → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        (∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0)) ∧
        ∀ z ∈ U, (z ∈ closure B ↔ ∀ j, f j z = 0) := by
    intro x hx
    obtain ⟨V, hV, hxV, -, k, F, hF, hVB⟩ := hB x hx
    have hBV : ∀ z ∈ V, (z ∈ B ↔ ∀ j, F z j = 0) := fun z hz ↦
      (hVB z hz).trans funext_iff
    have hFa : ∀ j, AnalyticOnNhd ℂ (fun z ↦ F z j) V := fun j z hz ↦
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j).analyticAt _).comp
        (hF z hz)
    refine ⟨V, hV, hxV, k, fun j z ↦ F z j, hFa, hBV, fun z hz ↦ ⟨fun hzc ↦ ?_,
      fun h ↦ subset_closure ((hBV z hz).mpr h)⟩⟩
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hc : ContinuousAt (fun w ↦ F w j) z := (hFa j z hz).continuousAt
    rw [mem_closure_iff_frequently] at hzc
    have hVz : ∀ᶠ w in 𝓝 z, w ∈ V := hV.mem_nhds hz
    obtain ⟨w, ⟨hwB, hwV⟩, hwj⟩ :=
      ((hzc.and_eventually hVz).and_eventually (hc.eventually_ne hj)).exists
    exact hwj ((hBV w hwV).mp hwB j)
  have hclB : closure B ⊆ B ∪ T := by
    intro x hx
    by_cases hxT : x ∈ T
    · exact Or.inr hxT
    · obtain ⟨U, -, hxU, m, f, -, hUB, hUc⟩ := hout x hxT
      exact Or.inl ((hUB x hxU).mpr ((hUc x hxU).mp hx))
  have hBloc : ∀ y ∈ B, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ (m : ℕ)
      (f : Fin m → (Fin n → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ B ↔ ∀ j, f j z = 0) := by
    intro y hy
    obtain ⟨U, hU, hyU, m, f, hf, hUB, -⟩ :=
      hout y (fun hyT ↦ Set.disjoint_left.mp hBT hy hyT)
    exact ⟨U, hU, hyU, m, f, hf, hUB⟩
  refine anr_isClosedAnalytic_of_local (closure B) isClosed_closure fun x hx ↦ ?_
  by_cases hxT : x ∈ T
  swap
  · obtain ⟨U, hU, hxU, m, f, hf, -, hUc⟩ := hout x hxT
    exact ⟨U, hU, hxU, m, f, hf, hUc⟩
  -- at a point of `T`: the dimensions are positive and the ambient space is not a point
  obtain ⟨y, hyB⟩ : B.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  have hp : p ≠ 0 := by
    rintro rfl
    have hlt := hdimT x hxT
    have : Nontrivial (AnalyticGerm n ⧸ adim2_ideal n (adim2_germ n T x)) :=
      Ideal.Quotient.nontrivial_iff.mpr (adim9b_germ_ideal_ne_top n T x hxT)
    have h0 := ringKrullDim_nonneg_of_nontrivial
      (R := AnalyticGerm n ⧸ adim2_ideal n (adim2_germ n T x))
    have h0' : ((0 : ℕ∞) : WithBot ℕ∞) ≤ adim2_dimension n (adim2_germ n T x) := h0
    exact absurd hlt (not_lt.mpr h0')
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hpure y hyB
    have h2 : adim2_dimension 0 (adim2_germ 0 B y) ≤ ringKrullDim (AnalyticGerm 0) :=
      ringKrullDim_quotient_le _
    rw [h1, adim6_parameter_dimension 0] at h2
    have : p ≤ 0 := by exact_mod_cast h2
    omega
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have hdimT' : ∀ y ∈ T, ∀ Q ∈ (adim2_ideal (N + 1) (adim2_germ (N + 1) T y)).minimalPrimes,
      ringKrullDim (AnalyticGerm (N + 1) ⧸ Q) ≤ (d : WithBot ℕ∞) := by
    intro y hy Q hQ
    refine anr_le_of_lt_succ _ d ((anr_minimal_le_dim _ Q hQ).trans_lt ?_)
    simpa using hdimT y hy
  have hpure' := anr_pure_of_dim B hBloc (d + 1) fun z hz ↦ by simpa using hpure z hz
  exact anr_rs_local N d T B hT.1 hTloc hdimT' hBloc hpure' hclB x hxT

end HodgeLean.Foundations.Analytic
