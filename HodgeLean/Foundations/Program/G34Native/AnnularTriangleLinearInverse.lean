module

public import HodgeLean.Foundations.Program.G34Native.AnnularTriangleLinearDegree

@[expose] public section

/-! # Inverse annular triangle coordinates -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Inverse to the centered annular coordinates `a*(re+im) - i*b*re`. -/
def annularTriangleLinearInverse (a b : ℝ) (z : ℂ) : ℂ :=
  ((-z.im / b : ℝ) : ℂ) + ((z.re / a + z.im / b : ℝ) : ℂ) * Complex.I

/-- Both inverse identities keep the actual normal and vertical scale factors.
Source: the explicit real matrix `[[a,a],[-b,0]]`. -/
theorem annularTriangleLinear_inverse_identities (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℂ) :
    annularTriangleLinearInverse a b (annularTriangleLinearDeformation a b 1 z) = z ∧
      annularTriangleLinearDeformation a b 1 (annularTriangleLinearInverse a b z) = z := by
  constructor <;> apply Complex.ext <;>
    simp [annularTriangleLinearInverse, annularTriangleLinearDeformation] <;>
    field_simp [ha, hb] <;> ring

/-- The actual inverse linear map on the punctured coordinate plane. -/
def annularTriangleLinearInversePairMap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1 :=
  hga_complexScalarPairMap
    ⟨annularTriangleLinearInverse a b, by unfold annularTriangleLinearInverse; fun_prop⟩
    (by
      intro z hz he
      have h := (annularTriangleLinear_inverse_identities a b ha.ne' hb.ne' z).2
      change annularTriangleLinearInverse a b z = 0 at he
      rw [he] at h
      have h0 : annularTriangleLinearDeformation a b 1 0 = 0 := by
        simp [annularTriangleLinearDeformation]
      exact hz (h.symm.trans h0))

/-- The annular linear map followed by its specified inverse is literally the
identity map of punctured pairs. -/
theorem annularTriangleLinearPairMap_comp_inverse (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    annularTriangleLinearPairMap a b ha hb 1 ≫ annularTriangleLinearInversePairMap a b ha hb =
      𝟙 (puncturedPair ℂ 1) := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext z
    apply Subtype.ext
    funext i
    exact (annularTriangleLinear_inverse_identities a b ha.ne' hb.ne' (z.1 i)).1
  · ext z
    funext i
    exact (annularTriangleLinear_inverse_identities a b ha.ne' hb.ne' (z i)).1

end HodgeLean.Foundations.Program.G34Native
