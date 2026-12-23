module

public import HodgeLean.Foundations.Program.G34Native.AnnularTriangleLinearOrientation

@[expose] public section

/-! # The annular real linear coordinates preserve the integral local generator -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- The annular linear interpolation as a map of punctured planes. -/
def annularTriangleLinearPairMap (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (t : unitInterval) : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1 :=
  hga_complexScalarPairMap
    ⟨annularTriangleLinearDeformation a b t, by unfold annularTriangleLinearDeformation; fun_prop⟩
    (fun z hz h ↦ hz ((annularTriangleLinearDeformation_zero_iff a b ha hb t z).mp h))

/-- The whole annular interpolation respects the puncture.
Source: Hatcher, Algebraic Topology, §3.3, homotopy invariance of local degree. -/
def annularTriangleLinearPairHomotopy (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    TopPair.Homotopy (𝟙 (puncturedPair ℂ 1)) (annularTriangleLinearPairMap a b ha hb 1) where
  fst :=
    { toFun := fun p i ↦ annularTriangleLinearDeformation a b (p.1 : ℝ) (p.2 i)
      continuous_toFun := by
        apply continuous_pi
        intro i
        unfold annularTriangleLinearDeformation
        fun_prop
      map_zero_left := fun z ↦ by
        funext i
        change annularTriangleLinearDeformation a b 0 (z i) = z i
        apply Complex.ext <;> simp [annularTriangleLinearDeformation]
      map_one_left := fun z ↦ rfl }
  snd :=
    { toFun := fun p ↦ ⟨fun i ↦ annularTriangleLinearDeformation a b (p.1 : ℝ) (p.2.1 i), by
        intro h
        apply p.2.2
        funext i
        exact (annularTriangleLinearDeformation_zero_iff a b ha hb p.1 (p.2.1 i)).mp
          (congrFun h i)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        exact (continuous_annularTriangleLinearDeformation a b).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun z ↦ by
        apply Subtype.ext
        funext i
        change annularTriangleLinearDeformation a b 0 (z.1 i) = z.1 i
        apply Complex.ext <;> simp [annularTriangleLinearDeformation]
      map_one_left := fun z ↦ rfl }
  w := rfl

/-- Positive normal width and positive vertical period give local degree one
with integer coefficients, rather than a rational rescaling.
Source: Hatcher, Algebraic Topology, §3.3, local degree and homotopy invariance. -/
theorem annularTriangleLinearPairMap_standardClass (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    relativeHomologyMap ℤ 2 (annularTriangleLinearPairMap a b ha hb 1)
      (standardComplexLocalClass ℤ 1) = standardComplexLocalClass ℤ 1 := by
  have h := (annularTriangleLinearPairHomotopy a b ha hb).relativeHomologyMap_apply_eq
    (R := ℤ) 2 (standardComplexLocalClass ℤ 1)
  simpa only [relativeHomologyMap_id, LinearMap.id_apply] using h.symm

end HodgeLean.Foundations.Program.G34Native
