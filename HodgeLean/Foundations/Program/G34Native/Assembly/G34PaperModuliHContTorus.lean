module

public import HodgeLean.Foundations.Topology.RationalSheafComparisonDefs
public import Mathlib.Topology.Instances.AddCircle.Real
import HodgeLean.Adapters.DegreeOneLatticeLoops
import HodgeLean.Foundations.Topology.RationalSheafComparison
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Closed degree-one pullback conditions for the marked torus (G34 HM-WIRE, HC2) -/

public section

noncomputable section

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology
open HodgeLean.Topology.RationalSheafComparison
  (sheafPullback comparison_linearEquiv comparison_naturality)

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont

local notation "T" => Fin 16 → UnitAddCircle

private def centeredTorusChart : OpenPartialHomeomorph (Fin 16 → ℝ) T :=
  OpenPartialHomeomorph.pi fun _ : Fin 16 =>
    AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2 : ℝ))

private theorem centeredTorusChart_zero_mem : (0 : Fin 16 → ℝ) ∈ centeredTorusChart.source := by
  intro i _
  change (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  constructor <;> norm_num

private theorem centeredTorusChart_zero : centeredTorusChart 0 = 0 := by
  funext i
  exact AddCircle.coe_zero (1 : ℝ)

private theorem continuous_centeredTorusChart : Continuous centeredTorusChart :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

private theorem torus_contractibleOpenBasis (x : T) (U : Opens T) (hx : x ∈ U) :
    ∃ V : Opens T, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U := by
  let e := centeredTorusChart.trans (Homeomorph.addRight x).toOpenPartialHomeomorph
  have hsource : (0 : Fin 16 → ℝ) ∈ e.source := ⟨centeredTorusChart_zero_mem, mem_univ _⟩
  have he : e 0 = x := by
    change centeredTorusChart 0 + x = x
    rw [centeredTorusChart_zero, zero_add]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage U.isOpen) 0
    ⟨hsource, show e 0 ∈ U from he.symm ▸ hx⟩
  have hsub : Metric.ball (0 : Fin 16 → ℝ) ε ⊆ e.source := hball.trans inter_subset_left
  let V : Opens T := ⟨e '' Metric.ball 0 ε, e.isOpen_image_of_subset_source Metric.isOpen_ball hsub⟩
  let : ContractibleSpace (Metric.ball (0 : Fin 16 → ℝ) ε) :=
    (convex_ball (0 : Fin 16 → ℝ) ε).contractibleSpace ⟨0, Metric.mem_ball_self hε⟩
  refine ⟨V, ⟨0, Metric.mem_ball_self hε, he⟩,
    (e.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (hball hv).2

private theorem homotopic_of_difference_mem_chart (f g : C(T, T))
    (h : ∀ t, g t - f t ∈ centeredTorusChart.target) : f.Homotopic g := by
  let lift : T → (Fin 16 → ℝ) := fun t => centeredTorusChart.symm (g t - f t)
  have hlift : Continuous lift := centeredTorusChart.continuousOn_symm.comp_continuous
    (g.continuous.sub f.continuous) h
  have hcontract : Continuous (fun z : unitInterval × T => (z.1 : ℝ) • lift z.2) :=
    (continuous_subtype_val.comp continuous_fst).smul (hlift.comp continuous_snd)
  refine ⟨{
    toFun := fun z => f z.2 + centeredTorusChart ((z.1 : ℝ) • lift z.2)
    continuous_toFun := (f.continuous.comp continuous_snd).add
      (continuous_centeredTorusChart.comp hcontract)
    map_zero_left := fun t => by
      change f t + centeredTorusChart ((0 : ℝ) • lift t) = f t
      rw [zero_smul, centeredTorusChart_zero, add_zero]
    map_one_left := fun t => by
      change f t + centeredTorusChart ((1 : ℝ) • centeredTorusChart.symm (g t - f t)) = g t
      rw [one_smul, centeredTorusChart.right_inv (h t), add_comm, sub_add_cancel]
  }⟩

private def torusSlice {D : Type} [TopologicalSpace D] (f : C(D × T, T)) (d : D) : C(T, T) :=
  f.comp ((ContinuousMap.const T d).prodMk (ContinuousMap.id T))

private theorem eventually_homotopic_torusSlice {D : Type} [TopologicalSpace D]
    (f : C(D × T, T)) (d : D) : ∀ᶠ d' in 𝓝 d, (torusSlice f d).Homotopic (torusSlice f d') := by
  let diff : D × T → T := fun z => f z - f (d, z.2)
  have hdiff : Continuous diff := f.continuous.sub
    (f.continuous.comp (continuous_const.prodMk continuous_snd))
  have hzero : (0 : T) ∈ centeredTorusChart.target :=
    centeredTorusChart_zero ▸ centeredTorusChart.map_source centeredTorusChart_zero_mem
  have hsub : ({d} : Set D) ×ˢ (univ : Set T) ⊆ diff ⁻¹' centeredTorusChart.target := by
    rintro ⟨d', t⟩ ⟨hd, _⟩
    have he : d' = d := hd
    subst d'
    change f (d, t) - f (d, t) ∈ centeredTorusChart.target
    rwa [sub_self]
  obtain ⟨V, W, hV, _, hdV, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (centeredTorusChart.open_target.preimage hdiff) hsub
  filter_upwards [hV.mem_nhds (hdV (mem_singleton d))] with d' hd'
  exact homotopic_of_difference_mem_chart _ _ fun t => hVW ⟨hd', hW (mem_univ t)⟩

private theorem sheafPullback_eq_of_torus_homotopy {f g : C(T, T)} (h : f.Homotopic g) :
    sheafPullback (TopCat.ofHom f) 1 = sheafPullback (TopCat.ofHom g) 1 := by
  obtain ⟨H⟩ := h
  let X := TopCat.of T
  have hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U := torus_contractibleOpenBasis
  have hsing := HodgeLean.Adapters.cohomologyMap_eq_of_homotopy
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H 1
  apply AddMonoidHom.ext
  intro v
  obtain ⟨w, rfl⟩ := (comparison_linearEquiv X hX 1).1.surjective v
  rw [← comparison_naturality X hX X hX (TopCat.ofHom f),
    ← comparison_naturality X hX X hX (TopCat.ofHom g), hsing]

/-- Degree-one rational pullback in a continuous family of torus maps is locally constant.
Source: G34 v1.5, §6, Lemma `lem:locus` (checked against source, application to flat cohomology);
Mathlib v4.36.0, `AddCircle.openPartialHomeomorphCoe` and `generalized_tube_lemma`. -/
theorem isClosed_degreeOnePullback_eq_torus
    {D : Type} [TopologicalSpace D]
    (f : C(D × T, T)) (u : C(T, T)) :
    IsClosed {d : D |
      sheafPullback (TopCat.ofHom
        (f.comp ((ContinuousMap.const T d).prodMk (ContinuousMap.id T)))) 1 =
      sheafPullback (TopCat.ofHom u) 1} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun d hd => ?_
  filter_upwards [eventually_homotopic_torusSlice f d] with d' hd'
  change sheafPullback (TopCat.ofHom (torusSlice f d')) 1 ≠ sheafPullback (TopCat.ofHom u) 1
  rw [← sheafPullback_eq_of_torus_homotopy hd']
  exact hd

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont.isClosed_degreeOnePullback_eq_torus
