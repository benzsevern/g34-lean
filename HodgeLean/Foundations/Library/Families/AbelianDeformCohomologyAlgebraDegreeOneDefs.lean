module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs

/-! Iterated cups of degree-one Čech classes and the contraction of the
mixed `(1, n)` Künneth component of the addition pullback. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

open AbelianDeformCohomology (CechCup CechKunneth CechPullback structureCech)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- Iterated cup of degree-one classes, associated to the right.
Source: Milne, *Abelian Varieties* (v2.00, 2008), Ch. I, Lemma 12.2 (products of
degree-one generators, checked against source). -/
noncomputable def iteratedCup {A : Over B} {K : A.left.OrderedAffineCover} (c : CechCup A K) :
    (n : ℕ) → (Fin (n + 1) → H[A; K; 1]) → H[A; K; n + 1]
  | 0, x => x 0
  | n + 1, x => (show 1 + (n + 1) = n + 1 + 1 by omega) ▸
      c.cup 1 (n + 1) (x 0) (iteratedCup c n (Fin.tail x))

/-- Contraction of the `(1, n)` Künneth component of the addition pullback with a functional.
Source: Milne, *Abelian Varieties* (v2.00, 2008), Ch. I, §12, Eq. (3) (the addition coproduct,
checked against source). -/
noncomputable def cupContraction {A : Over B} [MonObj A] {K : A.left.OrderedAffineCover}
    {P : (A ⊗ A).left.OrderedAffineCover} (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (φ : H[A; K; 1] →ₗ[k] k) (n : ℕ) : H[A; K; n + 1] →ₗ[k] H[A; K; n] :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id ∘ₗ
    DirectSum.component k {p : ℕ × ℕ // p.1 + p.2 = n + 1}
      (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2]) ⟨(1, n), by omega⟩ ∘ₗ
      (D.equiv (n + 1)).symm.toLinearMap ∘ₗ
      m.onH (n + 1)

example {A : Over B} {K : A.left.OrderedAffineCover} (c : CechCup A K)
    (x : Fin 1 → H[A; K; 1]) : iteratedCup c 0 x = x 0 :=
  rfl

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
