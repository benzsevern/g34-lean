module

public import HodgeLean.Foundations.Library.Families.LocalFrameWindingTriangleProofs

/-! # Local frame winding on a triangle

The deck law and the integer logarithmic factor defect determine the alternating
sum of frame winding values on the three faces of a simplex in a frame open.
-/

public section

open CategoryTheory Convexity HodgeLean.Adapters TopologicalSpace
open scoped Simplicial

namespace HodgeLean.Foundations.Library.Families

/-- The alternating face sum of the frame winding primitive is the negative
factor defect, with the winding of the `1→2` edge before that of the `0→1` edge.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 2.1.4
and Appendix B, Proposition B.1, Step I (checked against source). -/
theorem localFrameWindingPrimitive_triangle
    {J : Type} {L X Y : Type*} [AddMonoid L] [Add Y] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(UnitAddTorus J, X)) (cover : Y → X) (lift : C((J → ℝ), Y))
    (deck : (J → ℤ) →+ L) (period : L → Y)
    (hcover : ∀ a : J → ℝ, cover (lift a) = p (fun j ↦ (a j : UnitAddCircle)))
    (hdeck : ∀ (a : J → ℝ) (l : J → ℤ),
      lift (a + fun j ↦ (l j : ℝ)) = lift a + period (deck l))
    (e f : L → Y → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l)) {U : Opens X}
    (frame : C({z : Y // cover z ∈ U}, {c : ℂ // c ≠ 0}))
    (hframe : ∀ l z (hz : cover z ∈ U) (hz' : cover (z + period l) ∈ U),
      (frame ⟨z + period l, hz'⟩).val = e l z * (frame ⟨z, hz⟩).val)
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v z,
      f (deck v) (z + period (deck w)) + f (deck w) z - f (deck v + deck w) z =
        (K w v : ℂ))
    (σ : (TopCat.toSSet.obj (TopCat.of (UnitAddTorus J))) _⦋2⦌)
    (hσ : ∀ s, p ((TopCat.of (UnitAddTorus J)).toSSetObjEquiv _ σ s) ∈ U) :
    let T := TopCat.of (UnitAddTorus J)
    let P (i : Fin 3) := localFrameWindingPrimitive p cover lift deck hcover f frame
      (T.toSSetObjEquiv _ ((TopCat.toSSet.obj T).δ i σ)) (fun s ↦ by
        have hface := TopCat.toSSetObjEquiv_δ_apply (n := 1) σ i s
        exact (congrArg (fun t ↦ p t ∈ U) hface).mpr (hσ (StdSimplex.map i.succAbove s)))
    let wind (i : Fin 3) (j : J) :=
      let proj : C(UnitAddTorus J, UnitAddCircle) := ⟨fun t ↦ t j, continuous_apply j⟩
      circleWinding ((TopCat.toSSet.map (TopCat.ofHom proj)).app _
        ((TopCat.toSSet.obj T).δ i σ))
    P 0 - P 1 + P 2 = -(K (wind 0) (wind 2) : ℚ) := localFrameWindingPrimitive_triangle_aux p cover lift deck period hcover hdeck e f hlog hf frame hframe K hK σ hσ

#print axioms localFrameWindingPrimitive_triangle

end HodgeLean.Foundations.Library.Families
