module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Multiplicity
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bImage
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCodim

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3b5_prime_imageCycle_support {Y : Scheme.{0}}
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) [IsNoetherian Y] [QuasiCompact p] (u : Y) :
    a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance) =
      (fun a : ComplexPoint (Over.mk p) => Point.underlying a) ⁻¹' closure {u} := by
  ext a
  change Point.underlying a ∈ ⋃ ξ ∈
    (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance).support, closure {ξ} ↔ _
  rw [a3b4b_imageCycle_support_of_isClosedImmersion, a3b4b_range_primeIdeal]
  rfl

theorem a3b5_genericLength_eq_one {Y : Scheme.{0}} (J : Y.IdealSheafData)
    [IsReduced J.subscheme]
    (hl : ∀ y ∈ genericPoints J.subscheme,
      Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y) ≠ ⊤)
    (y : genericPoints J.subscheme) : a3b2_genericLength J hl y = 1 := by
  have hfield := isField_stalk_of_closure_mem_irreducibleComponents J.subscheme y.1 y.2
  let _ := hfield.toField
  apply ENat.coe_inj.mp
  change (a3b2_genericLength J hl y : ℕ∞) = (1 : ℕ∞)
  rw [a3b2_genericLength, ENat.natCast_lift, Module.length_eq_one]

theorem a3b5_prime_imageCycle_eq_single {Y : Scheme.{0}} [IsNoetherian Y] (u : Y) :
    a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance =
      (by classical exact Function.locallyFinsuppWithin.single u (1 : ℚ)) := by
  classical
  have : IsIntegral (ccm3_primeIdeal Y u).subscheme :=
    inferInstanceAs (IsIntegral (cycleComponent Y u))
  have hg := (genericPoint_spec (ccm3_primeIdeal Y u).subscheme).image
    (ccm3_primeIdeal Y u).subschemeι.continuous
  simp only [Set.image_univ, a3b4b_range_primeIdeal, closure_closure] at hg
  have hpt := hg.eq (isGenericPoint_closure (x := u))
  unfold a3b3_imageCycle
  simp only [Scheme.IdealSheafData.ker_subschemeι]
  simp only [a3b2_idealCycle, a3b5_genericLength_eq_one, Nat.cast_one]
  rw [Finset.sum_eq_single ⟨genericPoint (ccm3_primeIdeal Y u).subscheme,
    (Set.Finite.mem_toFinset _).mpr (by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _)⟩]
  · exact congrArg (fun z : Y => Function.locallyFinsuppWithin.single z (1 : ℚ)) hpt
  · intro b _ hne
    exfalso
    apply hne
    apply Subtype.ext
    have hb := (Set.Finite.mem_toFinset _).mp b.2
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hb
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

theorem a3b5_prime_imageCycle_multiplicity {Y : Scheme.{0}} [IsNoetherian Y]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p] [QuasiCompact p]
    (u : Y) (a : ComplexPoint (Over.mk p)) (ha : Point.underlying a ∈ closure {u}) :
    a3b4_multiplicity p (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance) a = 1 := by
  classical
  have ha' : a ∈ a3b4_cycleSupport p
      (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance) := by
    rw [a3b5_prime_imageCycle_support]
    exact ha
  rw [a3b5_multiplicity_of_unique_component p _ a u ha' ?_, a3b5_prime_imageCycle_eq_single]
  · simp
  · intro z hz _
    by_contra hne
    simp [a3b5_prime_imageCycle_eq_single, Function.locallyFinsuppWithin.single_apply,
      hne] at hz

#print axioms a3b5_prime_imageCycle_multiplicity
#print axioms a3b5_prime_imageCycle_eq_single
#print axioms a3b5_genericLength_eq_one
#print axioms a3b5_prime_imageCycle_support
end HodgeLean.Adapters
