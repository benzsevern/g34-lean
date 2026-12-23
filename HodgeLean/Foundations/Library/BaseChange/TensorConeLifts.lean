module

public import HodgeLean.Foundations.Library.BaseChange.ComparisonConeBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Tensor-product distribution over binary products transports exactness
of the scalar-extended literal cone to explicit cohomology-comparison lifts.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal comparison maps. -/
theorem tensor_cone_cycle_lifts
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (C P : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (e : ∀ i, P i →ₗ[R] P (i + 1))
    (v : ∀ i, P i →ₗ[R] C i)
    (hex :
      let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
      let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
        (((δ i).comp (LinearMap.fst R _ _)) -
          ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
          (-(e (i + 1)).comp (LinearMap.snd R _ _))
      ∀ i, LinearMap.range ((d i).baseChange A) =
        LinearMap.ker ((d (i + 1)).baseChange A)) :
    ∀ (q : ℕ) (u : A ⊗[R] C (q + 1)) (p : A ⊗[R] P (q + 2)),
      (δ (q + 1)).baseChange A u = (v (q + 2)).baseChange A p →
      (e (q + 2)).baseChange A p = 0 →
      ∃ (x : A ⊗[R] P (q + 1)) (t : A ⊗[R] C q),
        u = (v (q + 1)).baseChange A x + (δ q).baseChange A t ∧
        p = (e (q + 1)).baseChange A x := by
  let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
  let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
    (((δ i).comp (LinearMap.fst R _ _)) -
      ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
      (-(e (i + 1)).comp (LinearMap.snd R _ _))
  let T (i : ℕ) := TensorProduct.prodRight R A A (C i) (P (i + 1))
  have hT (i : ℕ) (z : A ⊗[R] D i) :
      T (i + 1) ((d i).baseChange A z) =
        ((δ i).baseChange A (T i z).1 - (v (i + 1)).baseChange A (T i z).2,
          -(e (i + 1)).baseChange A (T i z).2) := by
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, neg_zero]
      rfl
    | tmul a z =>
      change (a ⊗ₜ[R] (δ i z.1 - v (i + 1) z.2), a ⊗ₜ[R] (-e (i + 1) z.2)) =
        (a ⊗ₜ[R] δ i z.1 - a ⊗ₜ[R] v (i + 1) z.2, -(a ⊗ₜ[R] e (i + 1) z.2))
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_neg]
    | add x y hx hy =>
      simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add]
      apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> abel
  intro q u p hu hp
  let z := (T (q + 1)).symm (u, p)
  have hz : z ∈ LinearMap.ker ((d (q + 1)).baseChange A) := by
    change (d (q + 1)).baseChange A z = 0
    apply (T (q + 2)).injective
    rw [hT]
    simp only [z, LinearEquiv.apply_symm_apply]
    change ((δ (q + 1)).baseChange A u - (v (q + 2)).baseChange A p,
      -(e (q + 2)).baseChange A p) = T (q + 2) 0
    rw [hu, sub_self, hp, neg_zero, map_zero]
    rfl
  obtain ⟨y, hy⟩ := (show z ∈ LinearMap.range ((d q).baseChange A) by
    rw [hex q]; exact hz)
  have h := (hT q y).symm.trans (congrArg (T (q + 1)) hy)
  simp only [z, LinearEquiv.apply_symm_apply] at h
  have hu' : (δ q).baseChange A (T q y).1 -
      (v (q + 1)).baseChange A (T q y).2 = u := congrArg Prod.fst h
  have hp' : -(e (q + 1)).baseChange A (T q y).2 = p := congrArg Prod.snd h
  refine ⟨-(T q y).2, (T q y).1, ?_, ?_⟩
  · rw [map_neg]
    exact hu'.symm.trans (sub_eq_add_neg _ _ |>.trans (add_comm _ _))
  · rw [map_neg]
    exact hp'.symm

#print axioms tensor_cone_cycle_lifts
end HodgeLean.Foundations.Library.BaseChange
