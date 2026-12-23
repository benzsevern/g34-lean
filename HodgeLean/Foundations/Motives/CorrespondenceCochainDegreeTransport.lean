module

public import HodgeLean.Foundations.Library.Singular.Cup
public import HodgeLean.Foundations.Motives.CorrespondenceShortCochainEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceProductTensorEvaluation

@[expose] public section

/-! # Original cochain comparisons under explicit degree equality
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The actual short-cochain comparison retains explicit degree transport.
Source: Hatcher, Algebraic Topology, §3.1, graded singular cohomology. -/
theorem shortCochainComparison_degree_transport (X : TopCat.{0}) (m n : ℕ) (h : m = n)
    (β : ((rationalChains X).sc m).linearDual.homology) :
    cochainCohomologyEquiv ℚ X n (h ▸ β) = h ▸ cochainCohomologyEquiv ℚ X m β := by
  subst n
  rfl

/-- The actual product-tensor comparison retains explicit total-degree transport.
Source: Hatcher, Algebraic Topology, §3.2, graded Eilenberg--Zilber comparison. -/
theorem productTensorComparison_degree_transport (X Y : TopCat.{0}) (m n : ℕ) (h : m = n)
    (β : ((rationalChains (TopCat.of (X × Y))).sc m).linearDual.homology) :
    rationalProductTensorCohomologyEquiv X Y n (h ▸ β) =
      h ▸ rationalProductTensorCohomologyEquiv X Y m β := by
  subst n
  rfl

/-- Universal coefficients evaluate a transported represented cocycle on the
original chain with the inverse degree transport.
Source: Hatcher, Algebraic Topology, §3.1, graded universal coefficients. -/
theorem shortCochainClass_evaluation_degree_transport (K : ChainComplex (ModuleCat ℚ) ℕ)
    (m n : ℕ) (h : m = n) (φ : LinearMap.ker (K.sc m).f.hom.dualMap)
    (v : LinearMap.ker (K.sc n).g.hom) :
    (K.sc n).linearDualHomologyEquiv (h ▸ (K.sc m).linearDual.moduleCatHomologyClass φ)
        ((K.sc n).moduleCatHomologyClass v) = φ.1 (h.symm ▸ v.1) := by
  subst n
  exact ShortComplex.linearDualHomologyEquiv_class_apply_class (K.sc m) φ v

/-- An actual tensor bidegree inclusion retains inverse total-degree transport.
Source: Hatcher, Algebraic Topology, §3.2, graded tensor chains. -/
theorem tensorChainInclusion_degree_transport (X Y : TopCat.{0}) (d k m n : ℕ)
    (hd : d + k = n) (h : m = n)
    (c : (rationalChains X).X d) (v : (rationalChains Y).X k) :
    h.symm ▸ ((tensorChainInclusion X Y d k n hd).hom (TensorProduct.tmul ℚ c v)) =
      (tensorChainInclusion X Y d k m (hd.trans h.symm)).hom (TensorProduct.tmul ℚ c v) := by
  cases h
  rfl

/-- Explicit degree transport of the original cup is the original cup with
that specified equality of total degrees.
Source: Hatcher, Algebraic Topology, §3.2, graded cup products. -/
theorem singularCup_degree_transport (Y : TopCat.{0}) (r s n : ℕ) (h : r + s = n)
    (a : Cohomology ℚ Y r) (b : Cohomology ℚ Y s) :
    h ▸ cup Y rfl a b = cup Y h a b := by
  subst n
  rfl

end HodgeLean.Foundations.Motives
