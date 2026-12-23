module

public import HodgeLean.Foundations.Motives.CorrespondenceDimensions
public import HodgeLean.Foundations.Library.Singular.RationalProductCup
public import HodgeLean.Foundations.ComplexPointGroup
public import HodgeLean.RealDefs.FiniteBettiCompact

@[expose] public section

/-! # Product cohomology for correspondence integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The tensor-degree sum of the factors' singular cohomology identifies with product HQ. -/
def productCohomologyEquiv (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (n : ℕ) :
    (⨁ a : Singular.tensorDegreeIndex n,
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) a.1.1 ⊗[ℚ]
        AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) a.1.2) ≃ₗ[ℚ]
      HQ (gagam_product X Y) n := by
  have hfinite (r : ℕ) : Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) r) := by
    letI := (finbetti_finiteBetti X).finite r
    exact Module.Finite.of_surjective (cupComparison X r).toLinearMap
      (cupComparison X r).surjective
  exact (Singular.rationalProductCohomologyEquiv
    (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)) hfinite n).trans
      ((Singular.cohomologyHomeomorphEquiv (complexPointProdHomeomorph X Y) n).symm.trans
        (cupComparison (gagam_product X Y) n).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Pure tensors give the cup product of the two projection pullbacks. -/
theorem productCohomologyEquiv_tmul (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (p q : ℕ) (a : HQ X p) (b : HQ Y q) :
    productCohomologyEquiv X Y (p + q)
      (DirectSum.lof ℚ (Singular.tensorDegreeIndex (p + q))
        (fun t => AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) t.1.1 ⊗[ℚ]
          AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) t.1.2)
        ⟨(p, q), Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        (cupComparison X p a ⊗ₜ[ℚ] cupComparison Y q b)) =
      (cupProductOf (gagam_product X Y)).cup rfl
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) p a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) q b) := by
  change (cupComparison (gagam_product X Y) (p + q)).symm
    ((Singular.cohomologyHomeomorphEquiv (complexPointProdHomeomorph X Y) (p + q)).symm _) = _
  apply (cupComparison (gagam_product X Y) (p + q)).injective
  simp only [LinearEquiv.apply_symm_apply, cupComparison_cup, homPullback,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [Singular.rationalProductCohomologyEquiv_tmul]
  change AlgebraicTopology.Singular.cohomologyMap ℚ (p + q)
    (TopCat.ofHom ⟨complexPointProdHomeomorph X Y,
      (complexPointProdHomeomorph X Y).continuous⟩) _ = _
  let h : TopCat.of (ComplexPoint (gagam_product X Y)) ⟶
      TopCat.of (ComplexPoint X × ComplexPoint Y) :=
    TopCat.ofHom ⟨complexPointProdHomeomorph X Y, (complexPointProdHomeomorph X Y).continuous⟩
  have hf : h ≫ Singular.productFirst (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)) =
      TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.fst X Y)) := by
    ext z
    rfl
  have hs : h ≫ Singular.productSecond (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)) =
      TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.snd X Y)) := by
    ext z
    rfl
  have hfirst (u : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) p) :
      AlgebraicTopology.Singular.cohomologyMap ℚ p h
        (AlgebraicTopology.Singular.cohomologyMap ℚ p
          (Singular.productFirst (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y))) u) =
      AlgebraicTopology.Singular.cohomologyMap ℚ p
        (TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.fst X Y))) u := by
    rw [← LinearMap.comp_apply, ← AlgebraicTopology.Singular.cohomologyMap_comp, hf]
    rfl
  have hsecond (u : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) q) :
      AlgebraicTopology.Singular.cohomologyMap ℚ q h
        (AlgebraicTopology.Singular.cohomologyMap ℚ q
          (Singular.productSecond (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y))) u) =
      AlgebraicTopology.Singular.cohomologyMap ℚ q
        (TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.snd X Y))) u := by
    rw [← LinearMap.comp_apply, ← AlgebraicTopology.Singular.cohomologyMap_comp, hs]
    rfl
  rw [Singular.cohomologyMap_cup]
  exact congrArg₂ (fun u v => Singular.cup (TopCat.of (ComplexPoint (gagam_product X Y))) rfl u v)
    (hfirst (cupComparison X p a)) (hsecond (cupComparison Y q b))

set_option backward.isDefEq.respectTransparency false in
/-- Additive properties of product classes reduce to projection cups in all bidegrees. -/
theorem productCohomology_induction (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (P : HQ (gagam_product X Y) n → Prop)
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hcup : ∀ (p q : ℕ) (h : p + q = n) (a : HQ X p) (b : HQ Y q),
      P ((cupProductOf (gagam_product X Y)).cup h
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) p a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) q b)))
    (a : HQ (gagam_product X Y) n) : P a := by
  obtain ⟨v, rfl⟩ := (productCohomologyEquiv X Y n).surjective a
  induction v using DirectSum.induction_on with
  | zero => simpa only [map_zero] using hzero
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
  | of t v =>
    obtain ⟨⟨p, q⟩, ht⟩ := t
    have hn : p + q = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
    subst n
    induction v using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using hzero
    | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
    | tmul x y =>
      obtain ⟨a, rfl⟩ := (cupComparison X p).surjective x
      obtain ⟨b, rfl⟩ := (cupComparison Y q).surjective y
      exact Eq.mpr (congrArg P (productCohomologyEquiv_tmul X Y p q a b))
        (hcup p q rfl a b)

end HodgeLean.Foundations.Motives
