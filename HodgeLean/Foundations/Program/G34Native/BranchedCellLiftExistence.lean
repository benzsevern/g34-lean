module

public import HodgeLean.Foundations.Program.G34Native.BranchedCellLift

@[expose] public section

/-! # Existence of triangle lifts for arbitrary retained covers -/
set_option maxHeartbeats 400000
noncomputable section
open Topology Convexity Filter
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A triangle avoiding the branch values except possibly at vertex one has a unique lift
through any specified point over vertex zero. The compact extension argument uses finite
fibres and connected punctured neighborhoods of the exceptional vertex.
Source: Hatcher, Algebraic Topology, §1.3; `hg5_lift_existsUnique_proof`, with an arbitrary
base triangle and the retained punctured covering in place of the thirteen-puncture data. -/
theorem GaloisCurveCover.triangle_lift_existsUnique {G : Type} [Group G] [Finite G]
    {r : ℕ} (D : GaloisCurveCover G r)
    (β : C(StdSimplex ℝ (Fin 3), OnePoint ℂ))
    (hmem : ∀ a ∈ hg5_P, β a ∉ Set.range D.branch)
    (ux : D.puncturedSurface)
    (hβ0 : β (StdSimplex.single 0) = D.map ux) :
    ∃! σ : C(StdSimplex ℝ (Fin 3), D.C),
      (∀ a, D.map (σ a) = β a) ∧ σ (StdSimplex.single 0) = (ux : D.C) := by
  classical
  let f := D.map
  let π := D.puncturedMap
  let ι : D.puncturedSurface → D.C := Subtype.val
  have hf : Continuous f := D.holomorphic_map.continuous
  have hfι : ∀ u, f (ι u) = (π u : OnePoint ℂ) := fun _ => rfl
  let hπ := D.puncturedMap_isQuotientCoveringMap
  let H : C(unitInterval × hg5_P, D.puncturedBase) :=
    ⟨fun q ↦ ⟨β (hg5_toward q.1 q.2.1), hmem _ (hg5_toward_mem_P q.1 q.2.1 q.2.2)⟩, by
      apply Continuous.subtype_mk
      exact β.continuous.comp (hg5_toward_continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  have H0 : ∀ p, H (0, p) = π (ContinuousMap.const hg5_P ux p) := by
    intro p
    apply Subtype.ext
    show β (hg5_toward 0 p.1) = (π ux : OnePoint ℂ)
    rw [hg5_toward_zero, hβ0]
    rfl
  set Λ := hπ.isCoveringMap.liftHomotopy H (ContinuousMap.const hg5_P ux) H0
  have hΛ := hπ.isCoveringMap.liftHomotopy_lifts H (ContinuousMap.const hg5_P ux) H0
  let σ0 : hg5_P → D.C := fun p ↦ ι (Λ (1, p))
  have hσ0c : Continuous σ0 :=
    continuous_subtype_val.comp (Λ.continuous.comp (continuous_const.prodMk continuous_id))
  have hσ0f : ∀ p, f (σ0 p) = β p.1 := by
    intro p
    have hh := congrArg Subtype.val (congrFun hΛ (1, p))
    change f (σ0 p) = β (hg5_toward 1 p.1) at hh
    simpa only [hg5_toward_one] using hh
  set e0 : hg5_P := ⟨_, hg5_single0_mem_P⟩
  have hσ0e : σ0 e0 = (ux : D.C) := by
    have hc : Continuous (fun t : unitInterval ↦ Λ (t, e0)) :=
      Λ.continuous.comp (continuous_id.prodMk continuous_const)
    have hpath := hπ.isCoveringMap.eq_of_comp_eq hc (continuous_const (y := ux)) (by
      funext t
      have := congrFun hΛ (t, e0)
      simp only [Function.comp_apply] at this ⊢
      rw [this]
      apply Subtype.ext
      show β (hg5_toward t (StdSimplex.single 0)) = (π ux : OnePoint ℂ)
      rw [show hg5_toward t (StdSimplex.single 0) = StdSimplex.single 0 by
        apply hg5_simplex_ext <;> simp [hg5_toward_w], hβ0]
      rfl) 0
      (hπ.isCoveringMap.liftHomotopy_zero H _ H0 e0)
    show ι (Λ (1, e0)) = _
    exact congrArg Subtype.val (congrFun hpath 1)
  -- the extension at the vertex `1`
  let g0 : StdSimplex ℝ (Fin 3) → D.C := fun a ↦ if h : a ∈ hg5_P then σ0 ⟨a, h⟩ else (ux : D.C)
  have hg0P : ∀ a (h : a ∈ hg5_P), g0 a = σ0 ⟨a, h⟩ := fun a h ↦ dite_eq_left h
  have hg0c : ContinuousOn g0 hg5_P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : hg5_P.domRestrict g0 = σ0 := funext fun p ↦ hg0P p.1 p.2
    rw [this]; exact hσ0c
  set M : ℝ → Set (StdSimplex ℝ (Fin 3)) :=
    fun δ ↦ {a : StdSimplex ℝ (Fin 3) | 1 - δ < a.weights 1} ∩ hg5_P with hM
  have hne : (𝓝[hg5_P] (StdSimplex.single 1 : StdSimplex ℝ (Fin 3))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hg5_P_dense _)
  obtain ⟨cs, -, hcs⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map g0 (𝓝[hg5_P] (StdSimplex.single 1))) (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hMmem : ∀ δ > 0, M δ ∈ 𝓝[hg5_P] (StdSimplex.single 1 : StdSimplex ℝ (Fin 3)) := by
    intro δ hδ
    show {a : StdSimplex ℝ (Fin 3) | 1 - δ < a.weights 1} ∩ hg5_P ∈ _
    rw [Set.inter_comm]
    apply inter_mem_nhdsWithin
    apply (isOpen_lt continuous_const
      (StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin 3) 1)).mem_nhds
    show 1 - δ < (StdSimplex.single 1 : StdSimplex ℝ (Fin 3)).weights 1
    rw [hg5_single_w]; simp; linarith
  have hmeet : ∀ W ∈ 𝓝 cs, ∀ δ > 0, (W ∩ g0 '' M δ).Nonempty := fun W hW δ hδ ↦
    clusterPt_iff_nonempty.mp hcs hW (Filter.image_mem_map (hMmem δ hδ))
  have hfcs : f cs = β (StdSimplex.single 1) := by
    by_contra hne'
    obtain ⟨Wq, D, hWq, hD, hcsW, hpD, hdisj⟩ := t2_separation hne'
    obtain ⟨δ, hδ, hsub⟩ := hg5_basis (β ⁻¹' D)
      (β.continuous.continuousAt.preimage_mem_nhds (hD.mem_nhds hpD))
    obtain ⟨c, hcW, a, ha, rfl⟩ :=
      hmeet (f ⁻¹' Wq) (hf.continuousAt.preimage_mem_nhds (hWq.mem_nhds hcsW)) δ hδ
    have h1 : f (g0 a) = β a := by rw [hg0P a ha.2, hσ0f]
    have h2 : f (g0 a) ∈ D := by rw [h1]; exact hsub ha.1
    exact Set.disjoint_left.mp hdisj hcW h2
  have hconv : ∀ W, IsOpen W → cs ∈ W → ∃ δ > 0, g0 '' M δ ⊆ W := by
    intro W hW hcsW
    set Fm := f ⁻¹' {β (StdSimplex.single 1)}
    have hFm : Fm.Finite := (Set.finite_range (fun h : G ↦ h • cs)).subset (fun c hc ↦ by
      obtain ⟨h, hh⟩ := D.galois.2 cs c (by
        change f cs = f c
        rw [hfcs]
        exact (Set.mem_preimage.mp hc).symm)
      exact ⟨h, hh⟩)
    obtain ⟨V, V', hV, hV', hcsV, hFV', hVV'⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := cs)) (hFm.sdiff (t := {cs})).isCompact
      (Set.disjoint_singleton_left.mpr (fun h ↦ h.2 rfl))
    have hV₁ : IsOpen (V ∩ W) := hV.inter hW
    have hK : IsCompact ((V ∩ W) ∪ V')ᶜ := (hV₁.union hV').isClosed_compl.isCompact
    have hD : IsOpen (f '' ((V ∩ W) ∪ V')ᶜ)ᶜ := (hK.image hf).isClosed.isOpen_compl
    have hpD : β (StdSimplex.single 1) ∈ (f '' ((V ∩ W) ∪ V')ᶜ)ᶜ := by
      rintro ⟨c, hc, hfc⟩
      apply hc
      by_cases hcc : c = cs
      · left; rw [hcc]; exact ⟨hcsV rfl, hcsW⟩
      · right; exact hFV' ⟨hfc, hcc⟩
    obtain ⟨δ, hδ, hsub⟩ := hg5_basis _ (β.continuous.continuousAt.preimage_mem_nhds
      (hD.mem_nhds hpD))
    refine ⟨δ, hδ, ?_⟩
    have himg : g0 '' M δ ⊆ (V ∩ W) ∪ V' := by
      rintro _ ⟨a, ha, rfl⟩
      by_contra hc
      exact hsub ha.1 ⟨g0 a, hc, by rw [hg0P a ha.2, hσ0f]⟩
    have hpc : IsPreconnected (g0 '' M δ) :=
      (hg5_M_preconnected δ).image g0 (hg0c.mono Set.inter_subset_right)
    have hmV : (g0 '' M δ ∩ (V ∩ W)).Nonempty := by
      obtain ⟨c, hc1, hc2⟩ := hmeet (V ∩ W) (hV₁.mem_nhds ⟨hcsV rfl, hcsW⟩) δ hδ
      exact ⟨c, hc2, hc1⟩
    exact (hpc.subset_left_of_subset_union hV₁ hV' (hVV'.mono_left Set.inter_subset_left)
      himg hmV).trans Set.inter_subset_right
  let σf : StdSimplex ℝ (Fin 3) → D.C := fun a ↦ if h : a ∈ hg5_P then σ0 ⟨a, h⟩ else cs
  have h1P : (StdSimplex.single 1 : StdSimplex ℝ (Fin 3)) ∉ hg5_P := by
    rw [hg5_mem_P_iff, not_not]
  have hσfc : Continuous σf := by
    rw [continuous_iff_continuousAt]
    intro a
    by_cases ha : a ∈ hg5_P
    · have hon : ContinuousOn σf hg5_P := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : hg5_P.domRestrict σf = σ0 := funext fun p ↦ dite_eq_left p.2
        rw [this]; exact hσ0c
      exact hon.continuousAt (hg5_P_isOpen.mem_nhds ha)
    · have ha1 : a = StdSimplex.single 1 := by rwa [hg5_mem_P_iff, not_not] at ha
      subst ha1
      rw [ContinuousAt, show σf (StdSimplex.single 1) = cs from dite_eq_right h1P,
        (nhds_basis_opens cs).tendsto_right_iff]
      rintro W ⟨hcsW, hW⟩
      obtain ⟨δ, hδ, hsub⟩ := hconv W hW hcsW
      have hN : {a : StdSimplex ℝ (Fin 3) | 1 - δ < a.weights 1} ∈
          𝓝 (StdSimplex.single 1 : StdSimplex ℝ (Fin 3)) := by
        apply (isOpen_lt continuous_const
          (StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin 3) 1)).mem_nhds
        show 1 - δ < (StdSimplex.single 1 : StdSimplex ℝ (Fin 3)).weights 1
        rw [hg5_single_w]; simp; linarith
      filter_upwards [hN] with b hb
      by_cases hbP : b ∈ hg5_P
      · show σf b ∈ W
        rw [show σf b = σ0 ⟨b, hbP⟩ from dite_eq_left hbP]
        exact hsub ⟨b, ⟨hb, hbP⟩, hg0P b hbP⟩
      · show σf b ∈ W
        rw [show σf b = cs from dite_eq_right hbP]
        exact hcsW
  have hσf : ∀ a, f (σf a) = β a := by
    intro a
    by_cases ha : a ∈ hg5_P
    · rw [show σf a = σ0 ⟨a, ha⟩ from dite_eq_left ha, hσ0f]
    · have ha1 : a = StdSimplex.single 1 := by rwa [hg5_mem_P_iff, not_not] at ha
      subst ha1
      rw [show σf (StdSimplex.single 1) = cs from dite_eq_right h1P]
      exact hfcs
  have hσf0 : σf (StdSimplex.single 0) = (ux : D.C) := by
    rw [show σf (StdSimplex.single 0) = σ0 e0 from dite_eq_left hg5_single0_mem_P]
    exact hσ0e
  refine ⟨⟨σf, hσfc⟩, ⟨hσf, hσf0⟩, fun σ' hσ' ↦ ?_⟩
  apply D.lift_unique_dense hg5_P hg5_P_preconnected hg5_P_dense σ' ⟨σf, hσfc⟩
    (fun a => (hσ'.1 a).trans (hσf a).symm)
    (fun a ha => by rw [hσ'.1]; exact hmem a ha)
    (StdSimplex.single 0) hg5_single0_mem_P
  exact hσ'.2.trans hσf0.symm

#print axioms GaloisCurveCover.triangle_lift_existsUnique
end HodgeLean.Foundations.Program.G34Native
