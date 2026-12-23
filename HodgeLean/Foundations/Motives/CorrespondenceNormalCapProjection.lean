module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalIntersectionPair
public import HodgeLean.Foundations.Motives.CorrespondenceNormalClassCoordinate
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCapLinear

@[expose] public section

/-! # Exact projection of actual cap in arbitrary normal coordinates
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The exact scalar of the original normal cap is the original appended
normal-coordinate evaluation, for every input relative homology class.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem normal_cap_projection_scalar (X : TopCat.{0}) (p q : ℕ)
    (f : C(X, Fin p → ℂ)) (g : C(X, Fin q → ℂ))
    (w : RelativeHomology ℚ (TopPair.ofSubset (X := X)
      ((ccm17_zeroSupport X p f ⊓ ccm17_zeroSupport X q g : Closeds X) : Set X)ᶜ)
        (2 * p + 2 * q)) :
    relativeHomologyMap ℚ (2 * q) (ccm17_normalPair X q g)
      (supportedCapCohomologyLinear X (ccm17_zeroSupport X p f) (ccm17_zeroSupport X q g)
        (2 * p) (2 * q) (ccm17_normalClass X p f) w) =
      (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ (p + q)) (2 * (p + q))
        (normalizedPointCoclass (p + q))
        (relativeHomologyMap ℚ (2 * (p + q)) (normalIntersectionPair X p q f g)
          ((show 2 * p + 2 * q = 2 * (p + q) by omega) ▸ w))) •
        standardComplexLocalClass ℚ q := by
  rw [normal_local_class_eq_evaluation_smul q
    (relativeHomologyMap ℚ (2 * q) (ccm17_normalPair X q g) _)]
  congr 1
  rw [← relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    supportedCapCohomologyLinear_evaluation]
  have hcast {P : TopPair.{0}} {m n : ℕ} (h : m = n)
      (α : RelativeCohomology ℚ P m) (v : RelativeHomology ℚ P m) :
      relativeCohomologyEquivDualHomology ℚ P n (h ▸ α) (h ▸ v) =
        relativeCohomologyEquivDualHomology ℚ P m α v := by
    subst n
    rfl
  rw [← hcast (show 2 * p + 2 * q = 2 * (p + q) by omega)]
  erw [normalIntersectionPair_cup X p q f g]
  exact relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ (2 * (p + q))
    (normalIntersectionPair X p q f g) (normalizedPointCoclass (p + q)) _

#print axioms normal_cap_projection_scalar

/-- An input with the original complex orientation under the appended normal
coordinates caps to the original complementary complex local class.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem normal_cap_projection_normalized (X : TopCat.{0}) (p q : ℕ)
    (f : C(X, Fin p → ℂ)) (g : C(X, Fin q → ℂ))
    (w : RelativeHomology ℚ (TopPair.ofSubset (X := X)
      ((ccm17_zeroSupport X p f ⊓ ccm17_zeroSupport X q g : Closeds X) : Set X)ᶜ)
        (2 * p + 2 * q))
    (hw : relativeHomologyMap ℚ (2 * (p + q)) (normalIntersectionPair X p q f g)
      ((show 2 * p + 2 * q = 2 * (p + q) by omega) ▸ w) =
        standardComplexLocalClass ℚ (p + q)) :
    relativeHomologyMap ℚ (2 * q) (ccm17_normalPair X q g)
      (supportedCapCohomologyLinear X (ccm17_zeroSupport X p f) (ccm17_zeroSupport X q g)
        (2 * p) (2 * q) (ccm17_normalClass X p f) w) =
      standardComplexLocalClass ℚ q := by
  rw [normal_cap_projection_scalar, hw, normalizedPointCoclass_standard_evaluation, one_smul]

#print axioms normal_cap_projection_normalized
end HodgeLean.Foundations.Motives
