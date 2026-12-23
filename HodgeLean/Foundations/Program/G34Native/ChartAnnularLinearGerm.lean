module

public import HodgeLean.Foundations.Program.G34Native.AnnularTriangleLinearInverse
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionLocalDegree

@[expose] public section

/-! # Local classes of chart inverses with annular linear coordinates -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- An inverse-chart germ with positive annular linear coordinates carries
exactly the chart's integral local generator.
Source: Hatcher, Algebraic Topology, §3.3, local degree and excision. -/
theorem chart_annular_linear_germ_class {T : Type} [TopologicalSpace T]
    (e : OpenPartialHomeomorph T ℂ) (y : T) (hy : y ∈ e.source)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (F : puncturedPair ℂ 1 ⟶ pointComplementPair y)
    (hF : ∀ᶠ z : Fin 1 → ℂ in 𝓝 0,
      TopPair.Hom.fst F z =
        e.symm (e y + annularTriangleLinearDeformation a b 1 (z 0))) :
    relativeHomologyMap ℤ 2 F (standardComplexLocalClass ℤ 1) =
      b6m_localClassOfChart ℤ 1 (hga_complexCoordinateChart e) y
        (by simpa only [hga_complexCoordinateChart_source] using hy) := by
  let E := e.trans (Homeomorph.subRight (e y)).toOpenPartialHomeomorph
  have hEy : y ∈ E.source := ⟨hy, Set.mem_univ _⟩
  have hE0 : E y = 0 := by change e y - e y = 0; exact sub_self _
  let Q := annularTriangleLinearInversePairMap a b ha hb ≫ F
  have hc : Continuous (fun z : Fin 1 → ℂ ↦
      fun i ↦ annularTriangleLinearInverse a b (z i)) := by
    apply continuous_pi
    intro i
    unfold annularTriangleLinearInverse
    fun_prop
  have h0 : (fun i : Fin 1 ↦ annularTriangleLinearInverse a b ((0 : Fin 1 → ℂ) i)) = 0 := by
    funext i
    simp [annularTriangleLinearInverse]
  have ht : Tendsto (fun z : Fin 1 → ℂ ↦
      fun i ↦ annularTriangleLinearInverse a b (z i)) (𝓝 0) (𝓝 0) := by
    simpa only [h0] using hc.tendsto (0 : Fin 1 → ℂ)
  have hQ : ∀ᶠ z : Fin 1 → ℂ in 𝓝 0,
      TopPair.Hom.fst Q z = (hga_complexCoordinateChart E).symm z := by
    filter_upwards [ht.eventually hF] with z hz
    change TopPair.Hom.fst F (fun i ↦ annularTriangleLinearInverse a b (z i)) = _
    rw [hz, (annularTriangleLinear_inverse_identities a b ha.ne' hb.ne' (z 0)).2]
    change e.symm (e y + z 0) = e.symm (z 0 + e y)
    rw [add_comm]
  have hq := hga_localClass_of_inverseChart_germ y (hga_complexCoordinateChart E)
    (by simpa only [hga_complexCoordinateChart_source] using hEy)
    (by funext i; exact hE0) Q hQ
  have hder : HasDerivAt (fun z : ℂ ↦ e (E.symm z)) 1 (E y) := by
    apply ((hasDerivAt_id (E y)).add_const (e y)).congr_of_eventuallyEq
    have hn : ∀ᶠ z : ℂ in 𝓝 (E y), z ∈ E.target := E.open_target.mem_nhds (E.map_source hEy)
    filter_upwards [hn] with z hz
    have h := E.right_inv hz
    change e (E.symm z) - e y = z at h
    exact sub_eq_iff_eq_add.mp h
  have hclass := hga_scalarChart_localClass_eq ℤ E e y hEy hy 1 one_ne_zero hder
  have hcomp : annularTriangleLinearPairMap a b ha hb 1 ≫ Q = F := by
    dsimp only [Q]
    rw [← Category.assoc, annularTriangleLinearPairMap_comp_inverse, Category.id_comp]
  rw [← hcomp, relativeHomologyMap_comp, LinearMap.comp_apply,
    annularTriangleLinearPairMap_standardClass, hq]
  exact hclass

end HodgeLean.Foundations.Program.G34Native
