module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Image

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3b5_product_imageCycle_support
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Y] [Smooth p] [IsSeparated p] (u v : Y)
    (a : ComplexPoint (Over.mk (pullback.fst p p ≫ p))) :
    a ∈ a3b4_cycleSupport (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) ↔
      pullback.fst p p (Point.underlying a) ∈ closure {u} ∧
      pullback.snd p p (Point.underlying a) ∈ closure {v} := by
  change Point.underlying a ∈ ⋃ ξ ∈
    (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance).support,
      closure {ξ} ↔ _
  rw [a3b4b_imageCycle_support, Scheme.IdealSheafData.ker_subschemeι]
  exact a3b4b_mem_product_support u v (Point.underlying a)

theorem a3b5_exterior_support
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Y] [Smooth p] [IsSeparated p] (u v : Y)
    (SV SW : Closeds (a3b4_an p))
    (hSV : (SV : Set (a3b4_an p)) ⊆
      a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance))
    (hSW : (SW : Set (a3b4_an p)) ⊆
      a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y v).subschemeι inferInstance)) :
    (((SV.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p)
          rfl).hom.continuous) ⊓
        (SW.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
          pullback.condition.symm).hom.continuous) :
        Closeds (a3b4_an (pullback.fst p p ≫ p))) : Set (a3b4_an (pullback.fst p p ≫ p))) ⊆
      a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) := by
  intro a ha
  apply (a3b5_product_imageCycle_support u v a).2
  have hv := hSV ha.1
  have hw := hSW ha.2
  rw [a3b5_prime_imageCycle_support] at hv hw
  exact ⟨hv, hw⟩

#print axioms a3b5_exterior_support
#print axioms a3b5_product_imageCycle_support
end HodgeLean.Adapters
