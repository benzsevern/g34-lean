module

public import HodgeLean.Foundations.Program.CompensationAssemblyPullback

@[expose] public section

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

theorem cq_span_map_of_cycle_comparison {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (p q : ℕ) (P : HQ X (2*p) →ₗ[ℚ] HQ Z (2*q))
    (T : AlgebraicCycle X.left ℚ → AlgebraicCycle Z.left ℚ)
    (hcomp : ∀ c : AlgebraicCycle X.left ℚ,
      (∀ x, c x ≠ 0 → Order.coheight x = p) →
      P (ccm3_cycleClass X p c) = ccm3_cycleClass Z q (T c)) :
    (algebraicCycleClassSpan X p).map P ≤ algebraicCycleClassSpan Z q := by
  classical
  apply Submodule.map_le_iff_le_comap.mpr
  rw [algebraicCycleClassSpan]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  change P (cycleComponentSheafClass X x hx) ∈ algebraicCycleClassSpan Z q
  let c : AlgebraicCycle X.left ℚ :=
    (Function.locallyFinsuppWithin.single x 1).restrict (Set.subset_univ _)
  have hc : ∀ z, c z ≠ 0 → Order.coheight z = p := by
    intro z hz
    by_cases he : z = x
    · simpa only [he] using hx
    · exfalso
      apply hz
      simp only [c, Function.locallyFinsuppWithin.restrict_apply, Set.mem_univ,
        ↓reduceIte, Function.locallyFinsuppWithin.single_apply, if_neg he]
  have hclass : ccm3_cycleClass X p c = cycleComponentSheafClass X x hx := by
    simpa only [one_smul] using cq_cycle_single_eq p x hx 1
  have heq := (congrArg P hclass).symm.trans (hcomp c hc)
  exact heq.symm ▸ cq_cycleClass_mem_span Z q _

end HodgeLean.Foundations.Program
