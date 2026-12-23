module

public import HodgeLean.Foundations.Program.CycleSpreadingDefs
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpace
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! # Relative cycle parameter spaces and spreading: proof obligations -/

noncomputable section

open scoped ContDiff Manifold
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Set
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Papers HodgeLean.Adapters
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

theorem f1_classLocus_isClosedAnalytic_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P : Type*} [TopologicalSpace P] [ChartedSpace E P] {V : Type*}
    (cls : P → V) (hcls : IsLocallyConstant cls) (T : Set V) :
    IsClosedAnalytic E (cls ⁻¹' T) := by
  have hT : IsClosed (cls ⁻¹' T) := by
    rw [← isOpen_compl_iff, ← preimage_compl]
    exact hcls _
  refine ⟨hT, fun x hx ↦ ⟨(chartAt E x).target ∩ (chartAt E x).symm ⁻¹' (cls ⁻¹' T),
    (chartAt E x).isOpen_inter_preimage_symm (hcls T), ⟨mem_chart_target E x,
      ?_⟩, inter_subset_left, 0, Fin.elim0, fun i ↦ i.elim0, fun z hz ↦ ?_⟩⟩
  · simpa [(chartAt E x).left_inv (mem_chart_source E x)] using hx
  · simpa using hz.2

theorem f1_remmert_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] {d : ℕ} {P : Type*} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (Fin d → ℂ) P] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω P] (π : P → M)
    (hπ : IsProperMap π) (hhol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ω π) {Z : Set P}
    (hZ : IsClosedAnalytic (Fin d → ℂ) Z) : IsClosedAnalytic E (π '' Z) :=
  HodgeLean.Foundations.Analytic.an_remmert_manifold π hπ hhol hZ

theorem f1_image_classLocus_isClosedAnalytic_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] {V : Type*} {Cl : M → Set V}
    (H : f1_CycleParametrization E M Cl) (i : H.ι) (T : Set V) :
    IsClosedAnalytic E (H.π i '' (H.cls i ⁻¹' T)) :=
  f1_remmert_aux (H.π i) (H.proper i) (H.holomorphic i)
    (f1_classLocus_isClosedAnalytic_aux (H.cls i) (H.cls_locallyConstant i) T)

theorem f1_classSet_eq_iUnion_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {V : Type*} {Cl : M → Set V}
    (H : f1_CycleParametrization E M Cl) (v : V) :
    {m | v ∈ Cl m} = ⋃ i, H.π i '' (H.cls i ⁻¹' {v}) := by
  ext m
  simp only [mem_ofPred_eq, H.incidence, mem_iUnion, mem_image, mem_preimage,
    mem_singleton_iff]
  exact exists_congr fun i ↦ ⟨fun ⟨p, hm, hv⟩ ↦ ⟨p, hv, hm⟩, fun ⟨p, hv, hm⟩ ↦ ⟨p, hm, hv⟩⟩

theorem f1_spanLocus_eq_iUnion_aux {M : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Cl : M → Set V) (W : Submodule ℚ V) :
    {m | W ≤ Submodule.span ℚ (Cl m)} =
      ⋃ (s : Finset V) (_ : W ≤ Submodule.span ℚ (s : Set V)), ⋂ v ∈ s, {m | v ∈ Cl m} := by
  classical
  ext m
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  constructor
  · intro hW
    obtain ⟨t, ht⟩ := IsNoetherian.noetherian W
    have hT : ∀ v ∈ t, ∃ T : Finset V, (T : Set V) ⊆ Cl m ∧ v ∈ Submodule.span ℚ (T : Set V) :=
      fun v hv ↦ Submodule.mem_span_finite_of_mem_span
        (hW (ht ▸ Submodule.subset_span (Finset.mem_coe.2 hv)))
    choose! T hTCl hvT using hT
    refine ⟨t.biUnion T, ?_, fun v hv ↦ ?_⟩
    · rw [← ht, Submodule.span_le]
      intro v hv
      exact Submodule.span_mono (fun w hw ↦ Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨v, hv, hw⟩)) (hvT v hv)
    · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.1 hv
      exact hTCl u hu hvu
  · rintro ⟨s, hWs, hs⟩
    exact hWs.trans (Submodule.span_mono fun v hv ↦ hs v hv)

theorem f1_iUnion_countable_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {ι : Type*} [Countable ι]
    (S : ι → Set M)
    (hS : ∀ i, ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      S i = ⋃₀ C) :
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧ ⋃ i, S i = ⋃₀ C := by
  choose C hC hCZ hSC using hS
  refine ⟨⋃ i, C i, countable_iUnion hC, fun Z hZ ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hZ
    exact hCZ i Z hi
  · rw [sUnion_iUnion]
    exact iUnion_congr hSC

theorem f1_biInter_finset_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {κ : Type*} (s : Finset κ)
    (S : κ → Set M)
    (hS : ∀ k ∈ s, ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      S k = ⋃₀ C) :
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      ⋂ k ∈ s, S k = ⋃₀ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{univ}, countable_singleton _, fun Z hZ ↦ (mem_singleton_iff.1 hZ) ▸
      isClosedAnalytic_univ, by simp⟩
  | insert a t _ ih =>
    obtain ⟨Ca, hCa, hCaZ, hSa⟩ := hS a (Finset.mem_insert_self a t)
    obtain ⟨Ct, hCt, hCtZ, hSt⟩ := ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
    refine ⟨image2 (· ∩ ·) Ca Ct, hCa.image2 hCt _, ?_, ?_⟩
    · rintro _ ⟨Z₁, hZ₁, Z₂, hZ₂, rfl⟩
      exact (hCaZ Z₁ hZ₁).inter (hCtZ Z₂ hZ₂)
    · rw [Finset.set_biInter_insert, hSt, hSa]
      ext x
      simp only [mem_inter_iff, mem_sUnion, mem_image2]
      constructor
      · rintro ⟨⟨Z₁, hZ₁, hx₁⟩, ⟨Z₂, hZ₂, hx₂⟩⟩
        exact ⟨_, ⟨Z₁, hZ₁, Z₂, hZ₂, rfl⟩, hx₁, hx₂⟩
      · rintro ⟨_, ⟨Z₁, hZ₁, Z₂, hZ₂, rfl⟩, hx₁, hx₂⟩
        exact ⟨⟨Z₁, hZ₁, hx₁⟩, ⟨Z₂, hZ₂, hx₂⟩⟩

theorem f1_spread_of_parametrization_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {Cl : M → Set V} (H : f1_CycleParametrization E M Cl)
    (W : Submodule ℚ V) :
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      {m | W ≤ Submodule.span ℚ (Cl m)} = ⋃₀ C := by
  have : Countable V := Finsupp.Countable.of_moduleFinite (R := ℚ)
  rw [f1_spanLocus_eq_iUnion_aux Cl W]
  have key := f1_iUnion_countable_aux (E := E)
    (ι := {s : Finset V // W ≤ Submodule.span ℚ (s : Set V)})
    (fun s ↦ ⋂ v ∈ s.1, {m | v ∈ Cl m}) fun s ↦ f1_biInter_finset_aux (E := E) _ _
      fun v _ ↦ ?_
  · rwa [iUnion_subtype] at key
  · refine ⟨range fun i ↦ H.π i '' (H.cls i ⁻¹' {v}), countable_range _, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact f1_image_classLocus_isClosedAnalytic_aux H i {v}
    · rw [sUnion_range]
      exact f1_classSet_eq_iUnion_aux H v

/-- The rational span of the effective classes is the span of the fundamental classes of the
integral subvarieties, `algebraicCycleClassSpan`. -/
theorem f1e_span_effectiveClasses (P : g32t_Sixfold) (k : ℕ) :
    Submodule.span ℚ (f1_effectiveClasses P k : Set (HQ P.X (2 * k))) =
      algebraicCycleClassSpan P.X k := by
  apply le_antisymm
  · refine Submodule.span_le.2 fun c hc ↦ ?_
    induction hc using AddSubmonoid.closure_induction with
    | mem c hc =>
      obtain ⟨x, hx, rfl⟩ := hc
      exact (le_sSup (s := {Submodule.span ℚ {cycleComponentSheafClass P.X x hx} |
        (x : P.X.left) (hx : Order.coheight x = k)}) ⟨x, hx, rfl⟩)
        (Submodule.mem_span_singleton_self (R := ℚ) (M := HQ P.X (2 * k)) _)
    | zero => exact (algebraicCycleClassSpan P.X k).zero_mem
    | add a b _ _ ha hb => exact (algebraicCycleClassSpan P.X k).add_mem ha hb
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.span_singleton_le_iff_mem (R := ℚ) (M := HQ P.X (2 * k)) _ _).2
      (Submodule.subset_span (AddSubmonoid.subset_closure ⟨x, hx, rfl⟩))

theorem f1_span_fibreClasses_aux {M : Type*} (univ : M → g32t_Sixfold) {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V) (m : M) :
    Submodule.span ℚ (f1_fibreClasses univ φ m) =
      (algebraicCycleClassSpan (univ m).X (f1_weilDegree (univ m))).map (φ m).toLinearMap := by
  exact (Submodule.span_image (φ m).toLinearMap).trans
    (congrArg _ (f1e_span_effectiveClasses (univ m) (f1_weilDegree (univ m))))

theorem f1_weilAlg_iff_aux {M : Type*} (univ : M → g32t_Sixfold) {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (univ m).X).finite
        (univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (univ m).X) (spec_bettiDeRhamIso_abelian (univ m).X)
        (hodgeDecomposition_of_abelian (univ m).X) (torusCohomology_cupProductOf (univ m).X)
        (univ m).W hW).map (φ m).toLinearMap = W)
    (hWeil : ∀ m, letI := (torusCohomology_cupProductOf (univ m).X).finite
      (univ m).W.IsWeilType)
    (m : M) :
    g32t_WeilAlg (univ m) ↔ W ≤ Submodule.span ℚ (f1_fibreClasses univ φ m) := by
  rw [f1_span_fibreClasses_aux]
  constructor
  · intro h
    rw [← hφW m (hWeil m)]
    exact Submodule.map_mono (h (hWeil m))
  · intro h hW
    rw [← hφW m hW] at h
    exact (Submodule.map_le_map_iff_of_injective (φ m).injective _ _).1 h

theorem f1_weilAlgLocus_eq_aux {M : Type*} (univ : M → g32t_Sixfold) {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (univ m).X).finite
        (univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (univ m).X) (spec_bettiDeRhamIso_abelian (univ m).X)
        (hodgeDecomposition_of_abelian (univ m).X) (torusCohomology_cupProductOf (univ m).X)
        (univ m).W hW).map (φ m).toLinearMap = W)
    (hWeil : ∀ m, letI := (torusCohomology_cupProductOf (univ m).X).finite
      (univ m).W.IsWeilType) :
    {m | g32t_WeilAlg (univ m)} = {m | W ≤ Submodule.span ℚ (f1_fibreClasses univ φ m)} := by
  ext m
  exact f1_weilAlg_iff_aux univ φ W hφW hWeil m

end HodgeLean.Foundations.Program
