module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartInput

/-! # Analytic transitions on a smooth pullback

The inverse sheets and regular coordinate evaluations give analytic transitions on their
actual overlaps. Composing the sheets with the base charts gives the analytic atlas.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

section Evaluation

variable {K N : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace K N] [IsManifold 𝓘(ℂ, K) ω N]

/-- A holomorphic function pulled back along a map on an open part of a complex manifold
is analytic on the part of that open where the pullback is defined.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source), and analytic composition. -/
theorem contMDiffOn_pullback_holFun
    {Y : Type} [TopologicalSpace Y] (S : an_ReducedSpace Y)
    {U : Set N} (hU : IsOpen U) {f : N → Y}
    (hf : an_IsHom (anrem_openSpace (an_manifoldSpace K N) hU) S (fun x : U ↦ f x))
    {V : Set Y} (hV : IsOpen V) (g : Y → ℂ) (hg : S.IsHolFun (fun x : V ↦ g x)) :
    ContMDiffOn 𝓘(ℂ, K) 𝓘(ℂ, ℂ) ω (g ∘ f) (U ∩ f ⁻¹' V) := by
  let W : Set U := (fun x : U ↦ f x) ⁻¹' V
  have hW : IsOpen W := hV.preimage hf.1
  have hset : (Subtype.val '' W : Set N) = U ∩ f ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [← hset]
  apply (an_manifold_isHolFun_iff _ (hU.isOpenMap_subtype_val W hW)).mp
  have hh := anrem_isHolFun_of_openSpace (an_manifoldSpace K N) hU (hf.2 V hV _ hg)
  convert hh using 2 with x
  change g (f x.val) = g (f x.2.choose.val)
  rw [x.2.choose_spec.2]

end Evaluation

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
  {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {p : X ⟶ M} {q : B → ComplexPoint M} {r : ℕ}

local notation "P" => AnalyticPullback p q
local notation "V" => (Fin r → ℂ)
local notation "IB" => 𝓘(ℂ, E)
local notation "J" => 𝓘(ℂ, V)

namespace ChartInput

variable (D : ChartInput E p q r)

/-- Read a map into the pullback in one of its sheets, on the open where that sheet is
available. Analyticity of the base component and of the map to the total scheme suffice.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source), and analytic composition. -/
theorem read_contMDiffOn
    {K N : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace K N] [IsManifold 𝓘(ℂ, K) ω N]
    (i : P) (f : N → P) {U : Set N} (hU : IsOpen U)
    (hbase : ContMDiffOn 𝓘(ℂ, K) IB ω (fun x ↦ (f x).val.1) U)
    (hf : an_IsHom (anrem_openSpace (an_manifoldSpace K N) hU) (f4_analytification X)
      (fun x : U ↦ (f x).val.2)) :
    ContMDiffOn 𝓘(ℂ, K) ((IB).prod J) ω (D.sheet i ∘ f) (U ∩ f ⁻¹' (D.sheet i).source) := by
  have hvert : ContMDiffOn 𝓘(ℂ, K) J ω
      (fun x ↦ (D.sheet i (f x)).2) (U ∩ f ⁻¹' (D.sheet i).source) := by
    apply contMDiffOn_pi_module_iff.mpr
    intro j
    have h := contMDiffOn_pullback_holFun (K := K) (f := fun x ↦ (f x).val.2)
      (f4_analytification X) hU hf
      (Point.isOpen_overOpen (D.coordinateOpen i))
      (Point.evaluate (D.coordinateOpen i) (D.coordinate i j))
      (f4_isHolFun_evaluate X (D.coordinateOpen i) (D.coordinate i j))
    have hsub : U ∩ f ⁻¹' (D.sheet i).source ⊆
        U ∩ (fun x ↦ (f x).val.2) ⁻¹' Point.overOpen (D.coordinateOpen i) :=
      fun x hx ↦ ⟨hx.1, D.mem_coordinateOpen i (f x) hx.2⟩
    exact (h.mono hsub).congr fun x hx ↦ D.coordinate_eq i (f x) hx.2 j
  refine ((hbase.mono inter_subset_left).prodMk hvert).congr ?_
  exact fun x hx ↦ Prod.ext (D.over_base i (f x) hx.2) rfl

/-- A change of sheets is analytic on its overlap. Both directions follow by interchanging
the indices.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source). -/
theorem transition (i j : P) :
    ContMDiffOn ((IB).prod J) ((IB).prod J) ω (D.sheet j ∘ (D.sheet i).symm)
      ((D.sheet i).symm.trans (D.sheet j)).source := by
  letI : ChartedSpace (E × V) (B × V) := prodChartedSpace E B V V
  letI : IsManifold 𝓘(ℂ, E × V) ω (B × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B V
  rw [OpenPartialHomeomorph.trans_source, ← modelWithCornersSelf_prod]
  have hbase : ContMDiffOn ((IB).prod J) IB ω
      (fun z ↦ ((D.sheet i).symm z).val.1) (D.sheet i).target := by
    refine contMDiffOn_fst.congr fun z hz ↦ ?_
    exact ((D.over_base i _ ((D.sheet i).map_target hz)).symm.trans
      (congrArg Prod.fst ((D.sheet i).right_inv hz)))
  have hb : ContMDiffOn 𝓘(ℂ, E × V) IB ω
      (fun z ↦ ((D.sheet i).symm z).val.1) (D.sheet i).target := by
    rw [modelWithCornersSelf_prod]
    exact hbase
  have h := D.read_contMDiffOn j (D.sheet i).symm (D.sheet i).open_target hb
    (D.inverse_holomorphic i)
  rwa [modelWithCornersSelf_prod]

/-- A base chart extended by the identity on the vertical coordinate. -/
def baseChart (b : B) : OpenPartialHomeomorph (B × V) (E × V) :=
  (chartAt E b).prod (OpenPartialHomeomorph.refl V)

/-- The pullback atlas obtained by following the sheets with ordinary base charts.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source). -/
def chartedSpace : ChartedSpace (E × V) P where
  atlas := range fun i : P ↦ (D.sheet i).trans (baseChart i.val.1)
  chartAt i := (D.sheet i).trans (baseChart i.val.1)
  mem_chart_source i := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨D.mem_source i, ?_⟩
    change (D.sheet i i).1 ∈ (chartAt E i.val.1).source ∧ (D.sheet i i).2 ∈ univ
    rw [D.over_base i i (D.mem_source i)]
    exact ⟨mem_chart_source E i.val.1, mem_univ _⟩
  chart_mem_atlas i := ⟨i, rfl⟩

/-- The base chart extended by the identity is analytic on its source. -/
theorem baseChart_contMDiffOn (b : B) :
    ContMDiffOn ((IB).prod J) 𝓘(ℂ, E × V) ω (baseChart (E := E) (r := r) b)
      (baseChart (E := E) (r := r) b).source := by
  have h := (contMDiffOn_chart (I := IB) (n := ω) (x := b)).prodMap
    (contMDiffOn_id (I := J) (M := V) (s := (univ : Set V)))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

/-- The inverse of the extended base chart is analytic on its target. -/
theorem baseChart_symm_contMDiffOn (b : B) :
    ContMDiffOn 𝓘(ℂ, E × V) ((IB).prod J) ω (baseChart (E := E) (r := r) b).symm
      (baseChart (E := E) (r := r) b).target := by
  have h := (contMDiffOn_chart_symm (I := IB) (n := ω) (x := b)).prodMap
    (contMDiffOn_id (I := J) (M := V) (s := (univ : Set V)))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

/-- The constructed atlas is a complex manifold atlas.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source). -/
theorem isManifold : letI := D.chartedSpace; IsManifold 𝓘(ℂ, E × V) ω P := by
  letI := D.chartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  let a : OpenPartialHomeomorph (B × V) (E × V) := baseChart i.val.1
  let b : OpenPartialHomeomorph (B × V) (E × V) := baseChart j.val.1
  let e := D.sheet i
  let f := D.sheet j
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, inter_univ, Function.id_comp, Function.comp_id]
  change ContDiffOn ℂ ω ((f.trans b) ∘ (e.trans a).symm)
    (((e.trans a).symm).trans (f.trans b)).source
  apply ContMDiffOn.contDiffOn
  have hdom : ∀ z ∈ (((e.trans a).symm).trans (f.trans b)).source,
      z ∈ a.target ∧ a.symm z ∈ (e.symm.trans f).source ∧ f (e.symm (a.symm z)) ∈ b.source := by
    intro z hz
    change
      (z ∈ a.target ∧ a.symm z ∈ e.target) ∧
        (e.symm (a.symm z) ∈ f.source ∧ f (e.symm (a.symm z)) ∈ b.source) at hz
    exact ⟨hz.1.1, ⟨hz.1.2, hz.2.1⟩, hz.2.2⟩
  exact (baseChart_contMDiffOn j.val.1).comp
    ((D.transition i j).comp
      ((baseChart_symm_contMDiffOn i.val.1).mono fun z hz ↦ (hdom z hz).1)
      (fun z hz ↦ (hdom z hz).2.1))
    (fun z hz ↦ (hdom z hz).2.2)

end ChartInput

#print axioms contMDiffOn_pullback_holFun
#print axioms ChartInput.read_contMDiffOn
#print axioms ChartInput.transition
#print axioms ChartInput.isManifold

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
