module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedExponentialKernel
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerConstantPresheaf
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpace

@[expose] public section

/-! Actual local integer representatives of the fixed analytic exponential kernel. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A section in the actual normalized exponential kernel is locally a literal integer function.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem exponentialKernel_local_integer (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (U : Opens (TopCat.of (ComplexPoint X)))
    (f : (holomorphicSheaf X).obj.obj (Opposite.op U))
    (hf : (exponential X).hom.app (Opposite.op U) f = 0) (x : U) :
    ∃ (V : Opens (TopCat.of (ComplexPoint X))) (hVU : V ≤ U) (hxV : x.val ∈ V) (n : ℤ),
      (holomorphicSheaf X).obj.map (homOfLE hVU).op f =
        (integerConstantPresheafMap X).app (Opposite.op V) n := by
  have hexp (y : U) : Complex.exp ((2 * Real.pi * Complex.I) * f.val y) = 1 := by
    have hh := congrArg (fun u : Additive ((f4_analytification X).atlas.holSubring
      (U : Set (ComplexPoint X)))ˣ => u.toMul.val.val y) hf
    exact hh
  obtain ⟨n, hn, hfn⟩ := normalizedExp_kernel_integer_lift f.val
    (an_isHolFun_continuous (f4_analytification X) f.property) hexp
  let B : Set U := n ⁻¹' {n x}
  have hB : IsOpen B := (isOpen_discrete ({n x} : Set ℤ)).preimage hn
  let V : Opens (TopCat.of (ComplexPoint X)) :=
    ⟨Subtype.val '' B, U.isOpen.isOpenMap_subtype_val B hB⟩
  have hVU : V ≤ U := by rintro y ⟨z, hz, rfl⟩; exact z.property
  have hxV : x.val ∈ V := ⟨x, rfl, rfl⟩
  refine ⟨V, hVU, hxV, n x, ?_⟩
  apply Subtype.ext
  funext y
  obtain ⟨z, hz, hzy⟩ := y.property
  have he : (⟨y.val, hVU y.property⟩ : U) = z := Subtype.ext hzy.symm
  change f.val ⟨y.val, hVU y.property⟩ = (n x : ℂ)
  rw [he, hfn z]
  change n z = n x at hz
  exact congrArg (fun a : ℤ => (a : ℂ)) hz

#print axioms exponentialKernel_local_integer
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
