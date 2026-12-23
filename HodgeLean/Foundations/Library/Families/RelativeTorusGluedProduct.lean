module

public import HodgeLean.Foundations.Library.Families.RelativeTorusGluedProductProofs

/-! # Gluing real quotient products

Implication from a cover by local full kernel frames with jointly continuous exponentials over
a contractible base. The product carries the periods of a prescribed integral frame to their
continuations and acts by group isomorphisms on each fibre.
-/

public section

open Set TopologicalSpace

namespace HodgeLean.Foundations.Library.Families

open RelativeTorusGluedProduct (KernelChart)

/-- Glue the local quotient products over a contractible base, extending the prescribed central
integral basis. The continued basis has locally constant integer coordinates in each chart.
The product is the identity on the central fibre and transports the one-parameter loops of
all central periods to those of their continuations.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1, Lemma 1.1.1
(checked against source) for the fibrewise quotient, and Hatcher, *Algebraic Topology*
(2002), §1.3, Proposition 1.30, via Mathlib's `IsCoveringMap.liftHomotopy`. -/
theorem relTorus_exists_gluedProduct
    {B T ι : Type*} [TopologicalSpace B] [ContractibleSpace B] [TopologicalSpace T]
    [T2Space T] [Fintype ι] {V G : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)]
    {pr : T → B} (hpr : Continuous pr) (incl : ∀ b, G b ≃ₜ pr ⁻¹' {b})
    (exp : ∀ b, V b →+ G b) (K : ∀ b, Submodule ℤ (V b))
    (hsurj : ∀ b, Function.Surjective (exp b))
    (hker : ∀ b v, exp b v = 0 ↔ v ∈ K b)
    (U : B → Opens B) (hU : ∀ b, b ∈ U b)
    (D : ∀ a, KernelChart (ι := ι) incl exp K (U a))
    (b₀ : B) (β₀ : Module.Basis ι ℤ (K b₀)) :
    ∃ (β : ∀ b, Module.Basis ι ℤ (K b))
      (φ : ∀ b, ContinuousAddEquiv (G b₀) (G b)) (Φ : B × G b₀ ≃ₜ T),
      β b₀ = β₀ ∧
      (∀ a i, IsLocallyConstant (fun b : U a ↦ ((D a).integral b).equivFun (β b i))) ∧
      (∀ y, φ b₀ y = y) ∧
      (∀ b y, Φ (b, y) = (incl b (φ b y) : T)) ∧
      ∀ b (w : K b₀) (t : ℝ),
        φ b (exp b₀ (t • (w : V b₀))) =
          exp b (t • (((β b).repr.symm (β₀.repr w) : K b) : V b)) :=
  relTorus_exists_gluedProduct_aux hpr incl exp K hsurj hker U hU D b₀ β₀

#print axioms relTorus_exists_gluedProduct

end HodgeLean.Foundations.Library.Families
