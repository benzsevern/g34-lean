module

public import HodgeLean.Adapters.NormalConeB4aClassComponentDensity
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization
public import HodgeLean.Foundations.ChowCorrespondenceRat

@[expose] public section

/-! # Prime-support points outside an algebraic boundary in analytic opens
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An algebraic boundary omitting the prime generic point omits a point
in every actual analytic open meeting the original prime support.
Source: Serre, GAGA, §2, analytic density of a nonempty algebraic open;
Hartshorne, Algebraic Geometry, II.3, reduced component inclusions. -/
theorem prime_support_exists_off_boundary_in_open
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (z : X.left) (B : Closeds X.left) (hzB : z ∉ B)
    (V : Set (ComplexPoint X)) (hV : IsOpen V)
    (x : ComplexPoint X) (hxV : x ∈ V) (hxS : x ∈ cycleComponentSupport X z) :
    ∃ y : ComplexPoint X, y ∈ V ∧ y ∈ cycleComponentSupport X z ∧ y.underlying ∉ B := by
  let Y := Over.mk (cycleComponentι X.left z ≫ X.hom)
  let i : Y ⟶ X := Over.homMk (cycleComponentι X.left z) rfl
  letI : IsIntegral Y.left := inferInstanceAs (IsIntegral (cycleComponent X.left z))
  letI : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (cycleComponentι X.left z ≫ X.hom))
  let U : Opens Y.left := ⟨i.left ⁻¹' (B : Set X.left)ᶜ,
    B.isClosed.isOpen_compl.preimage i.left.continuous⟩
  letI : Nonempty U := ⟨⟨genericPoint Y.left, by
    change cycleComponentι X.left z (genericPoint (cycleComponent X.left z)) ∉ B
    rwa [a2r_cycleComponentι_genericPoint]⟩⟩
  have hxrange : x ∈ Set.range (Point.map i) := by
    change x ∈ Set.range (cycleComponentMap X z)
    rw [range_cycleComponentMap]
    exact hxS
  obtain ⟨a, ha⟩ := hxrange
  have hO : IsOpen (Point.map i ⁻¹' V) := hV.preimage (Point.continuous_map i)
  have haO : a ∈ Point.map i ⁻¹' V := by
    change Point.map i a ∈ V
    rwa [ha]
  have hd := HodgeLean.Foundations.AnalyticDivisorAlgebraic24.gaga24_dense_overOpen Y U
  obtain ⟨b, hbU, hbV⟩ := hd.inter_nhds_nonempty (hO.mem_nhds haO)
  refine ⟨Point.map i b, hbV, ?_, hbU⟩
  rw [← range_cycleComponentMap]
  exact ⟨b, rfl⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (z : X.left) (x : ComplexPoint X) (hxS : x ∈ cycleComponentSupport X z) :
    ∃ y : ComplexPoint X, y ∈ cycleComponentSupport X z := by
  obtain ⟨y, _, hy, _⟩ := prime_support_exists_off_boundary_in_open X z ⊥
    (by intro hz; exact hz) Set.univ isOpen_univ x (Set.mem_univ _) hxS
  exact ⟨y, hy⟩

-- Dropping generic-point avoidance allows a boundary that removes every point.
example (X : Over (Spec ↧ℂ)) :
    ¬ ∃ y : ComplexPoint X, y.underlying ∉ (⊤ : Closeds X.left) := by
  rintro ⟨y, hy⟩
  exact hy trivial

end HodgeLean.Foundations.Motives
