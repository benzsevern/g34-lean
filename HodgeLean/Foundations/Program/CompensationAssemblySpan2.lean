module

public import HodgeLean.Foundations.Program.CompensationAssemblySpan2Proofs
public import HodgeLean.Foundations.Program.CompensationAssemblyCrossExt

@[expose] public section

/-! # Compensation assembly amendment: span preservation for C7

Implication from the supported lift of a projected prime class, local purity at a regular
image point and the single-germ detection theorem to preservation of rational algebraic
cycle-class spans by the normalized surface projection `H¹⁰(A × Y) → H⁶(A)`.

What is claimed: a projected codimension-five prime class is a rational multiple of its
image component class when that image has codimension three; it lies in the algebraic span
in every case; the projection preserves the codimension-five to codimension-three algebraic
spans, for every rational top-degree isomorphism `I`; and the amended C7 bundle (normalized
`I`, a projection `P`, its `(6,4)` evaluation, vanishing in the other bidegrees and span
preservation) holds.

What is not claimed: no value of the rational multiple, and no identity between the
projection of a cycle class and the class of the proper pushforward cycle. The exact
pushforward clause of `cq_projection_pushforward` is set aside by this amendment.
-/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

variable (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- The surface projection of a codimension-five prime class is a rational multiple of the
class of its codimension-three image component. No value of the multiple is asserted.
Source: Fulton, Intersection Theory, second edition, Proposition 19.1.2; local purity of
cohomology with supports at a smooth point of the image, in the form of
`cq_component_relative_germ_injective`; `cq_surfaceProjection_prime_supported`. -/
theorem cq_span_prime_multiple
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (x : (A ⊗ Y).left) (hx : Order.coheight x = 5)
    (himage : Order.coheight ((fst A Y).left x) = 3) :
    ∃ r : ℚ, cq_surfaceProjection A Y hY I 6 (cycleComponentSheafClass (A ⊗ Y) x hx) =
      r • cycleComponentSheafClass A ((fst A Y).left x) himage :=
  cq_span_prime_multiple_aux A Y hA hY I x hx himage

example := @cq_span_prime_multiple

/-- The surface projection of a codimension-five prime class lies in the codimension-three
algebraic span, whatever the codimension of its image.
Source: `cq_span_prime_multiple`; `cq_projection_prime_zero` with
`cq_projectionMap_eq_surfaceProjection` for an image of codimension other than three. -/
theorem cq_span_prime_mem
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (x : (A ⊗ Y).left) (hx : Order.coheight x = 5) :
    cq_surfaceProjection A Y hY I 6 (cycleComponentSheafClass (A ⊗ Y) x hx) ∈
      algebraicCycleClassSpan A 3 :=
  cq_span_prime_mem_aux A Y hA hY I x hx

example := @cq_span_prime_mem

/-- The surface projection preserves rational algebraic cycle-class spans.
Source: `cq_span_prime_mem` and linear extension over the generators of
`algebraicCycleClassSpan`. -/
theorem cq_span_surfaceProjection_le
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) :
    (algebraicCycleClassSpan (A ⊗ Y) 5).map (cq_surfaceProjection A Y hY I 6) ≤
      algebraicCycleClassSpan A 3 :=
  cq_span_surfaceProjection_le_aux A Y hA hY I

example := @cq_span_surfaceProjection_le

/-- The exterior-contraction projection preserves rational algebraic cycle-class spans,
for every rational top-degree isomorphism of the surface.
Source: `cq_span_surfaceProjection_le`; `cq_projectionMap_eq_surfaceProjection`. -/
theorem cq_span_projection_le
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) :
    (algebraicCycleClassSpan (A ⊗ Y) 5).map (cq_span_projection A Y I) ≤
      algebraicCycleClassSpan A 3 :=
  cq_span_projection_le_aux A Y hA hY I

example := @cq_span_projection_le

/-- Amended C7: normalized integration, a projection with the normalized `(6,4)` formula,
vanishing in the other bidegrees, and preservation of algebraic spans. The exact cycle
pushforward clause of `cq_projection_pushforward` is not part of this bundle.
Source: `cq_projection_normalized_linear` for the first three clauses;
`cq_span_projection_le` for span preservation. -/
theorem cq_span_projection_pushforward
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2) :
    ∃ (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (P : HQ (A ⊗ Y) 10 →ₗ[ℚ] HQ A 6),
      (∀ (c : AlgebraicCycle Y.left ℚ),
        (∀ x, c x ≠ 0 → Order.coheight x = 2) →
        I (ccm3_cycleClass Y 2 c) = AlgebraicCycle.degree Y.hom c) ∧
      (∀ (a : HQ A 6) (b : HQ Y 4), P (cq_cross A Y 6 4 a b) = I b • a) ∧
      (∀ (i j : ℕ) (hij : i + j = 10), j ≠ 4 →
        ∀ (a : HQ A i) (b : HQ Y j),
          P (HQ.castEquiv (A ⊗ Y) hij (cq_cross A Y i j a b)) = 0) ∧
      (algebraicCycleClassSpan (A ⊗ Y) 5).map P ≤ algebraicCycleClassSpan A 3 :=
  cq_span_projection_pushforward_aux A Y hA hY

example := @cq_span_projection_pushforward

/-! ## The parts of C7 available now

The normalized `I`, the existence of `P`, the `(6,4)` evaluation and the vanishing in the
other bidegrees are the checked `cq_projection_normalized_linear`; they are cited, not
restated. -/

example (hY : TopologicalSpace.dim Y.left = 2) :
    ∃ (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (P : HQ (A ⊗ Y) 10 →ₗ[ℚ] HQ A 6),
      (∀ (c : AlgebraicCycle Y.left ℚ),
        (∀ x, c x ≠ 0 → Order.coheight x = 2) →
        I (ccm3_cycleClass Y 2 c) = AlgebraicCycle.degree Y.hom c) ∧
      (∀ (a : HQ A 6) (b : HQ Y 4), P (cq_cross A Y 6 4 a b) = I b • a) ∧
      (∀ (i j : ℕ) (hij : i + j = 10), j ≠ 4 →
        ∀ (a : HQ A i) (b : HQ Y j),
          P (HQ.castEquiv (A ⊗ Y) hij (cq_cross A Y i j a b)) = 0) :=
  cq_projection_normalized_linear A Y hY

/-! ## Rescaling check, independent of the proof

A nonzero rational rescaling of `I` rescales the projection by the same factor. Hence a
span, a rank and linear independence of projected classes do not depend on the choice of
rational top-degree isomorphism, which is the freedom used by `CompensationContraction`. -/

example (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (t : ℚ) (ht : t ≠ 0) :
    cq_span_projection A Y (I.trans (LinearEquiv.smulOfNeZero ℚ ℚ t ht)) =
      t • cq_span_projection A Y I := by
  apply cq_cross_linear_ext A Y 10
  intro i j hij a b
  by_cases hj : j = 4
  · subst j
    have hi : i = 6 := by omega
    subst i
    rw [HQ.castEquiv_apply_self, LinearMap.smul_apply, cq_span_projection_cross,
      cq_span_projection_cross, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      smul_eq_mul, mul_smul]
  · rw [LinearMap.smul_apply]
    simp only [cq_span_projection]
    rw [cq_projectionMap_cross_ne A Y _ _ (cq_span_productEquiv_fst A Y)
        (cq_span_productEquiv_snd A Y) i j hij hj,
      cq_projectionMap_cross_ne A Y _ _ (cq_span_productEquiv_fst A Y)
        (cq_span_productEquiv_snd A Y) i j hij hj, smul_zero]

/-- The rescaling is not degenerate: a nonzero class `a` in `H⁶(A)` is sent by the rescaled
projection to `t • a ≠ 0`. -/
example (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (t : ℚ) (ht : t ≠ 0) (a : HQ A 6) (ha : a ≠ 0) :
    cq_span_projection A Y (I.trans (LinearEquiv.smulOfNeZero ℚ ℚ t ht))
      (cq_cross A Y 6 4 a (I.symm 1)) ≠ 0 := by
  rw [cq_span_projection_cross, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.smulOfNeZero_apply, smul_eq_mul, mul_one]
  exact smul_ne_zero ht ha

/-! ## Chain checks toward `CompensationContraction` and the final span check

The final-span consumer (`CompensationEightfold`, the `hvalg`, `hv` and `hind` inputs) needs
algebraic-span membership of the two contracted classes; the contraction calculation needs
the `(6,4)` evaluation and vanishing in the other bidegrees. Both come from the amended
bundle, with no use of the set-aside exact pushforward identity. -/

/-- Span membership of projected algebraic classes, in the shape of `hvalg`. -/
example (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (z : Fin 2 → HQ (A ⊗ Y) 10) (hz : ∀ i, z i ∈ algebraicCycleClassSpan (A ⊗ Y) 5) :
    ∃ (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (P : HQ (A ⊗ Y) 10 →ₗ[ℚ] HQ A 6),
      (∀ (a : HQ A 6) (b : HQ Y 4), P (cq_cross A Y 6 4 a b) = I b • a) ∧
      (∀ (i j : ℕ) (hij : i + j = 10), j ≠ 4 →
        ∀ (a : HQ A i) (b : HQ Y j),
          P (HQ.castEquiv (A ⊗ Y) hij (cq_cross A Y i j a b)) = 0) ∧
      ∀ i, P (z i) ∈ algebraicCycleClassSpan A 3 := by
  obtain ⟨I, P, -, hcross, hne, hspan⟩ := cq_span_projection_pushforward A Y hA hY
  exact ⟨I, P, hcross, hne, fun i => hspan (Submodule.mem_map_of_mem (hz i))⟩

/-- The same membership for every rational top-degree isomorphism, together with the
preservation of independence under a common nonzero rescaling. -/
example (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (t : ℚ) (ht : t ≠ 0)
    (z : Fin 2 → HQ (A ⊗ Y) 10) (hz : ∀ i, z i ∈ algebraicCycleClassSpan (A ⊗ Y) 5)
    (hind : LinearIndependent ℚ (fun i => cq_span_projection A Y I (z i))) :
    (∀ i, t • cq_span_projection A Y I (z i) ∈ algebraicCycleClassSpan A 3) ∧
      LinearIndependent ℚ (fun i => t • cq_span_projection A Y I (z i)) := by
  refine ⟨fun i => Submodule.smul_mem _ t
    (cq_span_projection_le A Y hA hY I (Submodule.mem_map_of_mem (hz i))), ?_⟩
  exact hind.units_smul (fun _ => Units.mk0 t ht)

end HodgeLean.Foundations.Program
