module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! # Continuous interpolation constant near finitely many coordinates -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- A finite injective real coordinate family has continuous interpolation with a
constant germ at every prescribed coordinate. -/
theorem peripheral_finite_plateau {ι : Type} [Fintype ι]
    (s : ι → ℝ) (hs : Function.Injective s) (v : ι → ℝ) :
    ∃ f : C(ℝ, ℝ), ∀ i, f =ᶠ[𝓝 (s i)] (fun _ => v i) := by
  classical
  have hcut (i : ι) : ∃ f : C(ℝ, ℝ), ∀ j,
      f =ᶠ[𝓝 (s j)] (fun _ => if j = i then (1 : ℝ) else 0) := by
    let S := s '' {j | j ≠ i}
    have hS : S.Finite := (Set.toFinite _).image s
    have hnot : s i ∉ S := by
      rintro ⟨j, hj, h⟩
      exact hj (hs h)
    obtain ⟨K, hK, _, hIK, hKV⟩ := exists_compact_closed_between
      (isCompact_singleton : IsCompact {s i}) hS.isClosed.isOpen_compl
      (Set.singleton_subset_iff.mpr hnot)
    obtain ⟨f, hf1, _, hfV, _⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hS.isClosed.isOpen_compl hKV
    refine ⟨f, ?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      have hn : K ∈ 𝓝 (s i) := mem_of_superset
        (isOpen_interior.mem_nhds (hIK (Set.mem_singleton _))) interior_subset
      filter_upwards [hn] with t ht
      simpa using hf1 ht
    · have hn : s j ∉ tsupport f := by
        intro hj
        exact hfV hj ⟨j, hji, rfl⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with t ht
      simpa [hji] using ht
  choose φ hφ using hcut
  let f : C(ℝ, ℝ) := ⟨fun t => ∑ i, v i * φ i t, by fun_prop⟩
  refine ⟨f, ?_⟩
  intro j
  have hh : ∀ᶠ t in 𝓝 (s j), ∀ i, φ i t = if j = i then (1 : ℝ) else 0 :=
    Filter.eventually_all.mpr (fun i => hφ i j)
  filter_upwards [hh] with t ht
  change ∑ i, v i * φ i t = v j
  simp only [ht, mul_ite, mul_one, mul_zero]
  simp

#print axioms peripheral_finite_plateau
end HodgeLean.Foundations.Program.G34Native
