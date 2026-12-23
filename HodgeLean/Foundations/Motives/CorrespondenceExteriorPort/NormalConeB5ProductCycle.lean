module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductScheme

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3b5_integral_imageCycle_eq_single {Y : Scheme.{0}} [IsNoetherian Y]
    (J : Y.IdealSheafData) [IsIntegral J.subscheme] :
    a3b3_imageCycle J.subschemeι inferInstance =
      (by
        classical
        exact Function.locallyFinsuppWithin.single
          (J.subschemeι (genericPoint J.subscheme)) (1 : ℚ)) := by
  classical
  unfold a3b3_imageCycle
  simp only [Scheme.IdealSheafData.ker_subschemeι]
  simp only [a3b2_idealCycle, a3b5_genericLength_eq_one, Nat.cast_one]
  rw [Finset.sum_eq_single ⟨genericPoint J.subscheme,
    (Set.Finite.mem_toFinset _).mpr (by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _)⟩]
  · intro b _ hne
    exfalso
    apply hne
    apply Subtype.ext
    have hb := (Set.Finite.mem_toFinset _).mp b.2
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hb
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

theorem a3b5_integral_imageCycle_multiplicity {Y : Scheme.{0}} [IsNoetherian Y]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p] [QuasiCompact p]
    (J : Y.IdealSheafData) [IsIntegral J.subscheme]
    (a : ComplexPoint (Over.mk p))
    (ha : a ∈ a3b4_cycleSupport p (a3b3_imageCycle J.subschemeι inferInstance)) :
    a3b4_multiplicity p (a3b3_imageCycle J.subschemeι inferInstance) a = 1 := by
  classical
  rw [a3b5_multiplicity_of_unique_component p _ a
    (J.subschemeι (genericPoint J.subscheme)) ha ?_, a3b5_integral_imageCycle_eq_single]
  · simp
  · intro z hz _
    by_contra hne
    simp [a3b5_integral_imageCycle_eq_single, Function.locallyFinsuppWithin.single_apply,
      hne] at hz

theorem a3b5_product_imageCycle_multiplicity {Y : Scheme.{0}} [IsNoetherian Y]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) [Smooth p] (u v : Y)
    (a : ComplexPoint (Over.mk (pullback.fst p p ≫ p)))
    (ha : a ∈ a3b4_cycleSupport (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance)) :
    a3b4_multiplicity (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) a = 1 := by
  haveI := a3b5_productIdeal_isIntegral p u v
  exact a3b5_integral_imageCycle_multiplicity (pullback.fst p p ≫ p)
    (a3b3_productIdeal p u v) a ha

#print axioms a3b5_product_imageCycle_multiplicity
#print axioms a3b5_integral_imageCycle_multiplicity
#print axioms a3b5_integral_imageCycle_eq_single
end HodgeLean.Adapters
