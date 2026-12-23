module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveTriangulation
public import HodgeLean.Foundations.Motives.CorrespondenceTopHomologyRank
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCapProduct
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.RationalHomologyManifold.Basic
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.QuotientDuality.LocalSmoothOrientation
public import HodgeLean.Foundations.Connected

@[expose] public section

/-! # Cap duality on the actual smooth projective complex-point space
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality HodgeLean.Foundations.RationalHomologyManifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every nonzero top class gives a bijective actual singular cap map.
Source: Hatcher, Algebraic Topology, Theorem 3.30; Bredon, Sheaf Theory,
second edition, V.9–10, V.16 and VI.12. -/
theorem projective_singular_cap_bijective (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = 2 * n)
    (w : Homology ℚ (TopCat.of (ComplexPoint X)) (p + q)) (hw : w ≠ 0) :
    Function.Bijective ((singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) p q).flip w) := by
  classical
  let Y := TopCat.of (ComplexPoint X)
  letI : SmoothOfRelativeDimension n X.hom := by
    rw [← hX]
    infer_instance
  letI := pathConnectedSpace_complexPoint X
  obtain ⟨t⟩ := projective_complex_finite_triangulation X
  let o : LocalRationalOrientation Y (p + q) := by
    rw [hd]
    exact smoothLocalRationalOrientation X n
  obtain ⟨c, hc⟩ := fundamental_exists Y t (p + q) o
  have hcne : c ≠ 0 := by
    intro hz
    let x : Y := Classical.choice inferInstance
    have hg : o.generator x = 0 := by
      simpa only [hz, map_zero, Pi.zero_apply] using (congrFun hc x).symm
    exact zero_ne_one ((o.generates x).1 (by simp [hg]))
  have hrank : Module.finrank ℚ (Homology ℚ Y (p + q)) = 1 := by
    rw [hd]
    exact top_singular_homology_finrank X n hX
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' c hcne).mp hrank w
  have hrne : r ≠ 0 := by
    intro hz
    apply hw
    rw [← hr, hz, zero_smul]
  change Function.Bijective (localTraceCap Y p q w)
  rw [← hr]
  let E := LinearEquiv.smulOfNeZero ℚ (Homology ℚ Y q) r hrne
  have he : (localTraceCap Y p q (r • c) : Cohomology ℚ Y p → Homology ℚ Y q) =
      (fun a => E (localTraceCap Y p q c a)) := by
    funext a
    exact (capCohomologyLinear ℚ Y p q ((cochainCohomologyEquiv ℚ Y p).symm a)).map_smul r c
  rw [he]
  exact E.bijective.comp (cap_duality Y t p q o c hc)

#print axioms projective_singular_cap_bijective
end HodgeLean.Foundations.Motives
