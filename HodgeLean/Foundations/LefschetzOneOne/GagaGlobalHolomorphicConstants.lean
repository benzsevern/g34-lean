module

public import HodgeLean.Foundations.LefschetzOneOne.RingedDefs
public import HodgeLean.Foundations.ComplexPointGroup
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Mathlib.Geometry.Manifold.Complex

@[expose] public section

/-! # Actual global holomorphic sections on smooth integral projective complex schemes -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Every actual global holomorphic scalar section has a single complex value. -/
theorem globalHolomorphicSection_constant (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (s : (f4_analytification X).atlas.holSubring
      ((⊤ : Opens (TopCat.of (ComplexPoint X))) : Set (ComplexPoint X))) :
    ∃ c : ℂ, ∀ z, s.1 z = c := by
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension X.hom
  letI := hd
  letI : ConnectedSpace (ComplexPoint X) := HodgeLean.Foundations.connectedSpace_complexPoint X
  let g : ComplexPoint X → ℂ := fun z ↦ s.1 ⟨z, trivial⟩
  have hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω g := by
    rw [← contMDiffOn_univ]
    exact (f4_isHolFun_iff_contMDiffOn X d g isOpen_univ).mp s.2
  have hm : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) g := hg.mdifferentiable (by simp)
  obtain ⟨c, hc⟩ := hm.exists_eq_const_of_compactSpace
  exact ⟨c, fun z ↦ congrFun hc z.1⟩

#print axioms globalHolomorphicSection_constant
end HodgeLean.Foundations.LefschetzOneOne
