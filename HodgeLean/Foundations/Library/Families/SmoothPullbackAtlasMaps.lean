module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAnalyticMaps

/-! # Maps to and from the constructed pullback atlas

Analyticity into the atlas can be tested on the base and the total-scheme components.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas.ChartInput

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
  {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {p : X ⟶ M} {q : B → ComplexPoint M} {r : ℕ}

local notation "P" => AnalyticPullback p q
local notation "V" => (Fin r → ℂ)
local notation "IB" => 𝓘(ℂ, E)
local notation "IV" => 𝓘(ℂ, V)
local notation "IP" => 𝓘(ℂ, E × V)

variable (D : ChartInput E p q r)

/-- A test map with analytic parameter component and holomorphic scheme component is
analytic for the constructed atlas.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source), and analytic composition. -/
theorem write_contMDiffOn
    {K N : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace K N] [IsManifold 𝓘(ℂ, K) ω N]
    (f : N → P) {U : Set N} (hU : IsOpen U)
    (hbase : ContMDiffOn 𝓘(ℂ, K) IB ω (fun x ↦ (f x).val.1) U)
    (hf : an_IsHom (anrem_openSpace (an_manifoldSpace K N) hU) (f4_analytification X)
      (fun x : U ↦ (f x).val.2)) :
    letI := D.chartedSpace
    ContMDiffOn 𝓘(ℂ, K) IP ω f U := by
  letI := D.chartedSpace
  have hcont : ContinuousOn f U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := (continuousOn_iff_continuous_domRestrict.mp hbase.continuousOn).prodMk hf.1
    exact hc.subtype_mk _
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target]
  have hcx := hcont.continuousAt (hU.mem_nhds hx)
  refine ⟨hcx, ?_⟩
  let i := f x
  let e := D.sheet i
  let a : OpenPartialHomeomorph (B × V) (E × V) := baseChart i.val.1
  have ha : ContMDiffOn ((IB).prod IV) IP ω a a.source := by
    rw [← modelWithCornersSelf_prod]
    exact baseChart_contMDiffOn i.val.1
  let W := U ∩ f ⁻¹' (e.trans a).source
  have hxW : W ∈ 𝓝 x := inter_mem (hU.mem_nhds hx)
    (hcx.preimage_mem_nhds ((e.trans a).open_source.mem_nhds (D.chartedSpace.mem_chart_source i)))
  have hr := D.read_contMDiffOn i f hU hbase hf
  have hs : W ⊆ U ∩ f ⁻¹' e.source := fun y hy ↦ ⟨hy.1, hy.2.1⟩
  have h := ha.comp (hr.mono hs) (fun y hy ↦ hy.2.2)
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  change ContMDiffAt 𝓘(ℂ, K) IP ω (a ∘ (D.sheet i ∘ f)) x
  exact h.contMDiffAt hxW

/-- Inverse sheets are analytic into the constructed manifold.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source). -/
theorem sheet_symm_contMDiffOn (i : P) :
    letI := D.chartedSpace
    ContMDiffOn ((IB).prod IV) IP ω (D.sheet i).symm (D.sheet i).target := by
  letI := D.chartedSpace
  letI : ChartedSpace (E × V) (B × V) := prodChartedSpace E B V V
  letI : IsManifold IP ω (B × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B V
  have hb : ContMDiffOn IP IB ω (fun z ↦ ((D.sheet i).symm z).val.1) (D.sheet i).target := by
    rw [modelWithCornersSelf_prod]
    refine contMDiffOn_fst.congr fun z hz ↦ ?_
    exact ((D.over_base i _ ((D.sheet i).map_target hz)).symm.trans
      (congrArg Prod.fst ((D.sheet i).right_inv hz)))
  have h := D.write_contMDiffOn (D.sheet i).symm (D.sheet i).open_target hb (D.inverse_holomorphic i)
  rwa [← modelWithCornersSelf_prod]

/-- Forward sheets are analytic for the constructed manifold.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source). -/
theorem sheet_contMDiffOn (i : P) :
    letI := D.chartedSpace
    ContMDiffOn IP ((IB).prod IV) ω (D.sheet i) (D.sheet i).source := by
  letI := D.chartedSpace
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source]
  let e := D.sheet x
  let a : OpenPartialHomeomorph (B × V) (E × V) := baseChart x.val.1
  let W := (e.trans a).target ∩ (e.trans a).symm ⁻¹' (D.sheet i).source
  have hW : IsOpen W := (e.trans a).continuousOn_symm.isOpen_inter_preimage
    (e.trans a).open_target (D.sheet i).open_source
  have hm : x ∈ (e.trans a).source := D.chartedSpace.mem_chart_source x
  have hmem : (e.trans a) x ∈ W :=
    ⟨(e.trans a).map_source hm, show (e.trans a).symm ((e.trans a) x) ∈ (D.sheet i).source by
      rw [(e.trans a).left_inv hm]
      exact hx⟩
  have h : ContMDiffOn IP ((IB).prod IV) ω (D.sheet i ∘ (e.trans a).symm) W := by
    apply (D.transition x i).comp
    · exact (baseChart_symm_contMDiffOn x.val.1).mono fun z hz ↦ hz.1.1
    · exact fun z hz ↦ ⟨hz.1.2, hz.2⟩
  have h' := (h.contMDiffAt (hW.mem_nhds hmem)).contMDiffWithinAt
    (s := range IP)
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  change ContMDiffWithinAt IP ((IB).prod IV) ω (D.sheet i ∘ (e.trans a).symm)
    (range id) ((e.trans a) x)
  exact h'

/-- An endomorphism over the algebraic base acts on its analytic pullback.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def mapEndomorphism (f : X ⟶ X) (h : f ≫ p = p) (x : P) : P :=
  ⟨(x.val.1, Point.map f x.val.2), by
    rw [← Point.map_comp_apply, h]
    exact x.property⟩

/-- Every endomorphism over the algebraic base is holomorphic on the pullback.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source), and analytic composition. -/
theorem endomorphism_contMDiff (f : X ⟶ X) (hf : f ≫ p = p) :
    letI := D.chartedSpace
    ContMDiff IP IP ω (mapEndomorphism (q := q) f hf) := by
  letI := D.chartedSpace
  letI : ChartedSpace (E × V) (B × V) := prodChartedSpace E B V V
  letI : IsManifold IP ω (B × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B V
  let m := mapEndomorphism (q := q) f hf
  intro x
  let e := D.sheet x
  have hx := D.mem_source x
  have hz := e.map_source hx
  have hg : an_IsHom (anrem_openSpace (manifoldProduct E V B V) e.open_target)
      (f4_analytification X) (fun z : e.target ↦ (m (e.symm z)).val.2) :=
    anrem_isHom_comp _ (f4_analytification X) _ (g := Point.map f)
      (D.inverse_holomorphic x) (f4_map_isHom f)
  have hb : ContMDiffOn IP IB ω (fun z ↦ (m (e.symm z)).val.1) e.target := by
    rw [modelWithCornersSelf_prod]
    refine contMDiffOn_fst.congr fun z hz' ↦ ?_
    exact (D.over_base x _ (e.map_target hz')).symm.trans (congrArg Prod.fst (e.right_inv hz'))
  have hm := D.write_contMDiffOn (m ∘ e.symm) e.open_target hb hg
  rw [modelWithCornersSelf_prod (E := E) (F := V)] at hm
  have h := (hm.contMDiffAt (e.open_target.mem_nhds hz)).comp x
    ((D.sheet_contMDiffOn x).contMDiffAt (e.open_source.mem_nhds hx))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with z hz'
  change m z = m (e.symm (e z))
  rw [e.left_inv hz']

/-- The projection from the constructed manifold to the total analytification is
holomorphic. On each sheet it is the total component of the inverse sheet.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
theorem totalPoint_isHom (D : ChartInput E p q r) :
    letI : ChartedSpace (E × V) P := D.chartedSpace
    letI : IsManifold IP ω P := D.isManifold
    letI : T2Space (ComplexPoint X) := (f4_analytification X).t2Space
    letI : SecondCountableTopology (ComplexPoint X) := (f4_analytification X).secondCountable
    letI : SecondCountableTopology P := by
      exact (Topology.IsInducing.subtypeVal
        (t := {x : B × ComplexPoint X | Point.map p x.2 = q x.1})).secondCountableTopology
    an_IsHom (an_manifoldSpace (E × V) P) (f4_analytification X) (fun x : P ↦ x.val.2) := by
  letI := D.chartedSpace
  letI := D.isManifold
  letI := (f4_analytification X).t2Space
  letI := (f4_analytification X).secondCountable
  letI : SecondCountableTopology P :=
    (Topology.IsInducing.subtypeVal
      (t := {x : B × ComplexPoint X | Point.map p x.2 = q x.1})).secondCountableTopology
  letI : ChartedSpace (E × V) (B × V) := prodChartedSpace E B V V
  letI : IsManifold IP ω (B × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B V
  let S := an_manifoldSpace (E × V) P
  let T := manifoldProduct E V B V
  apply isHom_of_open_cover S (f4_analytification X) _
    (continuous_snd.comp continuous_subtype_val)
  intro x
  let e := D.sheet x
  refine ⟨e.source, e.open_source, D.mem_source x, ?_⟩
  have h : ContMDiffOn IP IP ω e e.source := by
    rw [modelWithCornersSelf_prod (E := E) (F := V)]
    exact D.sheet_contMDiffOn x
  have he : an_IsHom (anrem_openSpace S e.open_source) T (fun z : e.source ↦ e z) :=
    open_isHom_of_contMDiffOn (K := E × V) (L := E × V) e.open_source e h
  have he' := anrem_isHom_corestrict _ T he e.open_target
    (fun z : e.source ↦ e.map_source z.2)
  have hcomp := anrem_isHom_comp _ _ _ he' (D.inverse_holomorphic x)
  have heq : (fun z : e.source ↦ (e.symm (e z)).val.2) = fun z : e.source ↦ z.val.val.2 :=
    funext fun z ↦ congrArg (fun w : P ↦ w.val.2) (e.left_inv z.2)
  change an_IsHom (anrem_openSpace S e.open_source) (f4_analytification X)
    (fun z : e.source ↦ z.val.val.2)
  rw [← heq]
  exact hcomp

#print axioms totalPoint_isHom
#print axioms write_contMDiffOn
#print axioms sheet_symm_contMDiffOn
#print axioms sheet_contMDiffOn
#print axioms endomorphism_contMDiff

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas.ChartInput
