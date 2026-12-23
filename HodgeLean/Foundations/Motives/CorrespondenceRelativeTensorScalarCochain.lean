module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorFactorProjection

@[expose] public section

/-! # Scalar cochains on the original relative tensor quotient
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The scalar product of an actual absolute first-factor cochain and an
actual relative second-factor cochain on the original tensor quotient.
Source: Hatcher, Algebraic Topology, §3.2, relative cohomology cross products. -/
def rightRelativeTensorScalarCochain (X : TopCat.{0}) (P : TopPair.{0}) (p q : ℕ)
    (φ : Module.Dual ℚ ((rationalChains X).X p)) (ψ : RelativeCochain ℚ P q) :
    Module.Dual ℚ ((rightRelativeTensorChains X P).X (p + q)) :=
  (tensorScalarCochain (rationalChains X) ((relativeChainFunctor ℚ).obj P) p q φ ψ).comp
    ((rightRelativeTensorFactorProjection X P).f (p + q)).hom

/-- The scalar cochain evaluates the actual fixed-left relative tensor as the
product of the two original factor evaluations.
Source: Hatcher, Algebraic Topology, §3.2, relative cross evaluation. -/
theorem rightRelativeTensorScalarCochain_fixedLeft (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (φ : Module.Dual ℚ ((rationalChains X).X p)) (ψ : RelativeCochain ℚ P q)
    (c : (rationalChains X).X p) (v : RelativeChainGroup ℚ P q) :
    rightRelativeTensorScalarCochain X P p q φ ψ
      ((rightRelativeTensorFixedLeft X P p q c).hom v) = φ c * ψ v := by
  unfold rightRelativeTensorScalarCochain
  rw [LinearMap.comp_apply, rightRelativeTensorFactorProjection_fixedLeft]
  exact tensorScalarCochain_self (rationalChains X) ((relativeChainFunctor ℚ).obj P) p q φ ψ c v

/-- Actual factor cocycles give a cocycle on the original relative tensor
quotient, with its original differential.
Source: Hatcher, Algebraic Topology, §3.2, relative cohomology cross products. -/
theorem rightRelativeTensorScalarCochain_cocycle (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (φ : Module.Dual ℚ ((rationalChains X).X p)) (ψ : RelativeCochain ℚ P q)
    (hφ : φ.comp ((rationalChains X).d (p + 1) p).hom = 0)
    (hψ : ψ.comp (((relativeChainFunctor ℚ).obj P).d (q + 1) q).hom = 0) :
    (rightRelativeTensorScalarCochain X P p q φ ψ).comp
      ((rightRelativeTensorChains X P).d (p + q + 1) (p + q)).hom = 0 := by
  ext z
  let F := rightRelativeTensorFactorProjection X P
  let χ := tensorScalarCochain (rationalChains X) ((relativeChainFunctor ℚ).obj P) p q φ ψ
  have ht := LinearMap.congr_fun
    (tensorScalarCochain_cocycle (rationalChains X) ((relativeChainFunctor ℚ).obj P)
      p q φ ψ hφ hψ) ((F.f (p + q + 1)).hom z)
  have hm := congrArg (fun f => f.hom z) (F.comm (p + q + 1) (p + q))
  change ((HomologicalComplex.tensorObj (rationalChains X)
    ((relativeChainFunctor ℚ).obj P)).d (p + q + 1) (p + q)).hom
      ((F.f (p + q + 1)).hom z) =
    (F.f (p + q)).hom (((rightRelativeTensorChains X P).d
      (p + q + 1) (p + q)).hom z) at hm
  change χ ((F.f (p + q)).hom (((rightRelativeTensorChains X P).d
    (p + q + 1) (p + q)).hom z)) = 0
  exact (congrArg χ hm.symm).trans ht

end HodgeLean.Foundations.Motives
