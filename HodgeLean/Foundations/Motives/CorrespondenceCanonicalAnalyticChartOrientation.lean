module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalLocalOrientation
public import HodgeLean.Adapters.NormalConeB4aClassManifoldInverse

@[expose] public section

/-! # Canonical top-cycle orientation in arbitrary analytic charts
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every complex analytic chart computes the exact local orientation of the
original trace-normalized top cycle.
Source: Hatcher, Algebraic Topology, Theorem 3.26; Borel--Haefliger (1961), §2. -/
theorem canonicalTopCycle_analytic_chart_orientation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n)
    (e : OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ))
    (he : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e e.source)
    (x : ComplexPoint X) (hx : x ∈ e.source) :
    localOrientation (TopCat.of (ComplexPoint X)) (2 * n) (canonicalTopCycle X n hX) x =
      localClassOfChart n e x hx := by
  rw [canonicalTopCycle_localOrientation]
  change localClassOfChart n (localChart X n x) x _ = _
  let l := localChart X n x
  have hlx : x ∈ l.source := mem_localChart_source X n x
  have hli := (contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := x))
  have hl := (contMDiffOn_chart (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := x))
  have hei := a3b4a_classManifoldChart_inverse e he
  apply localClassOfChart_eq_of_analyticAt_transition
  · have hi : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l.symm (l x) :=
      (hli _ (l.map_source hlx)).contMDiffAt (l.open_target.mem_nhds (l.map_source hlx))
    have hf : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e (l.symm (l x)) := by
      rw [l.left_inv hlx]
      exact (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
    exact (hf.comp _ hi).contDiffAt.analyticAt
  · have hi : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e.symm (e x) :=
      (hei _ (e.map_source hx)).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
    have hf : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact (hl x hlx).contMDiffAt (l.open_source.mem_nhds hlx)
    exact (hf.comp _ hi).contDiffAt.analyticAt

end HodgeLean.Foundations.Motives
