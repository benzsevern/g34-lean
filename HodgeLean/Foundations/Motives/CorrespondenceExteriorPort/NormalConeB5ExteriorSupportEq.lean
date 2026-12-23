module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorSupport

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3b5_exterior_support_eq
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Y] [Smooth p] [IsSeparated p] (u v : Y)
    (SV SW : Closeds (a3b4_an p))
    (hSV : (SV : Set (a3b4_an p)) =
      a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance))
    (hSW : (SW : Set (a3b4_an p)) =
      a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y v).subschemeι inferInstance)) :
    (((SV.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p)
          rfl).hom.continuous) ⊓
        (SW.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
          pullback.condition.symm).hom.continuous) :
        Closeds (a3b4_an (pullback.fst p p ≫ p))) : Set (a3b4_an (pullback.fst p p ≫ p))) =
      a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) := by
  ext a
  rw [a3b5_product_imageCycle_support]
  change ((a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl) a ∈ (SV : Set _) ∧
    (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p) pullback.condition.symm) a ∈
      (SW : Set _)) ↔ _
  rw [hSV, hSW, a3b5_prime_imageCycle_support, a3b5_prime_imageCycle_support]
  rfl

#print axioms a3b5_exterior_support_eq
end HodgeLean.Adapters
