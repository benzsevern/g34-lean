module

public import HodgeLean.Foundations.Library.Families.LocalFrameWindingPrimitiveProofs

/-! # Local frame winding on a pulled-back overlap

The zero-shift frame relation gives an identity of logarithmic edge values.
-/

public section

open Convexity HodgeLean.Foundations.LefschetzOneOne.StageTwo TopologicalSpace

namespace HodgeLean.Foundations.Library.Families

/-- The difference of the two frame values on an overlap is the logarithmic value of the
transition from frame `V` to frame `U`. The hypotheses use the factor identity at zero shift.
Source: Hatcher, *Algebraic Topology* (2002), §1.1, proof of Theorem 1.7 for lifts,
and `rationalLogIncrement_product` for the additive law of logarithmic increments. -/
theorem localFrameWindingPrimitive_overlap
    {J L X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(UnitAddTorus J, X)) (cover : Y → X) (lift : C((J → ℝ), Y))
    (deck : (J → ℤ) → L)
    (hcover : ∀ v : J → ℝ, cover (lift v) = p (fun j ↦ (v j : UnitAddCircle)))
    (f : L → Y → ℂ) {U V : Opens X}
    (frameU : C({y : Y // cover y ∈ U}, {z : ℂ // z ≠ 0}))
    (frameV : C({y : Y // cover y ∈ V}, {z : ℂ // z ≠ 0}))
    (transition : C(↑(U ⊓ V), {z : ℂ // z ≠ 0}))
    (factorZero : Y → ℂ) (hne : ∀ y, factorZero y ≠ 0)
    (hcocycle : ∀ y, factorZero y = factorZero y * factorZero y)
    (htransition : ∀ y (hy : cover y ∈ U ⊓ V),
      (transition ⟨cover y, hy⟩).val * (frameV ⟨y, hy.2⟩).val =
        factorZero y * (frameU ⟨y, hy.1⟩).val)
    (σ : C(StdSimplex ℝ (Fin 2), UnitAddTorus J))
    (hσ : ∀ s, p (σ s) ∈ U ⊓ V) :
    localFrameWindingPrimitive p cover lift deck hcover f frameU σ (fun s ↦ (hσ s).1) -
        localFrameWindingPrimitive p cover lift deck hcover f frameV σ (fun s ↦ (hσ s).2) =
      logarithmicSimplexValue transition
        ⟨fun s ↦ ⟨p (σ s), hσ s⟩, (p.continuous.comp σ.continuous).subtype_mk _⟩ :=
  localFrameWindingPrimitive_overlap_aux p cover lift deck hcover f frameU frameV transition
    factorZero hne hcocycle htransition σ hσ

#print axioms localFrameWindingPrimitive_overlap

end HodgeLean.Foundations.Library.Families
