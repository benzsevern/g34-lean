module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologySuppliers
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

theorem abelian_Cech_kunneth_aux
    (A : Over B) [IsSeparated A.hom]
    (K : A.left.OrderedAffineCover)
    (P : (A ⊗ A).left.OrderedAffineCover)
    (h₁ : ∀ i, ∃ j, P.U i ≤ (fst A A).left ⁻¹ᵁ K.U j)
    (h₂ : ∀ i, ∃ j, P.U i ≤ (snd A A).left ⁻¹ᵁ K.U j) :
    Nonempty (CechKunneth A K P) := by
  choose firstChart firstMapsTo using h₁
  choose secondChart secondMapsTo using h₂
  let first := cechPullbackOfCharts (fst A A) K P firstChart firstMapsTo
  let second := cechPullbackOfCharts (snd A A) K P secondChart secondMapsTo
  obtain ⟨baseCup⟩ := structureCech_cup_exists A K
  obtain ⟨productCup⟩ := structureCech_cup_exists (A ⊗ A) P
  refine ⟨⟨first, second, baseCup, productCup, fun n => LinearEquiv.ofBijective
    (structureCechOrderedExternalCup A K P first second productCup n)
    (structureCech_orderedExternalCup_bijective A K P first second productCup n), ?_⟩⟩
  exact structureCechOrderedExternalCup_on_tensor A K P first second productCup

theorem abelian_H2_eq_exteriorSquare_H1_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (K : A.left.OrderedAffineCover)
    (P : (A ⊗ A).left.OrderedAffineCover)
    (L : A.left.OrderedAffineCover)
    (D : CechKunneth A K P)
    (m : CechPullback μ[A] K P)
    (d : CechPullback (double A) K L)
    (r : CechPullback (𝟙 A) K L) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      (∀ x y : H[A; K; 1],
        e (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y ∧
        m.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) -
            D.first.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) -
            D.second.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) =
          D.equiv 2 (DirectSum.lof k _ _ ⟨(1, 1), rfl⟩
            (alternatingTensor (k := k) x y))) ∧
      (∀ z : H[A; K; 2], d.onH 2 z = (4 : k) • r.onH 2 z) := by
  obtain ⟨e, he⟩ := abelian_Cech_degreeTwo_cup_equiv A K D.baseCup
  obtain ⟨hm₁, hd₁⟩ := abelian_Cech_degreeOne_pullbacks A D m d r
  obtain ⟨refinedCup⟩ := structureCech_cup_exists A L
  have hm := (structureCech_cup_degreeOne_laws m D.baseCup D.productCup).1
  have hf := (structureCech_cup_degreeOne_laws D.first D.baseCup D.productCup).1
  have hs := (structureCech_cup_degreeOne_laws D.second D.baseCup D.productCup).1
  have hskew := (structureCech_cup_degreeOne_laws m D.baseCup D.productCup).2.2
  have hd := (structureCech_cup_degreeOne_laws d D.baseCup refinedCup).1
  have hr := (structureCech_cup_degreeOne_laws r D.baseCup refinedCup).1
  refine ⟨e, ?_, ?_⟩
  · intro x y
    refine ⟨he x y, ?_⟩
    have hcross (u v : H[A; K; 1]) :
        D.equiv 2 (DirectSum.lof k _ _ ⟨(1, 1), rfl⟩ (u ⊗ₜ[k] v)) =
          D.productCup.cup 1 1 (D.first.onH 1 u) (D.second.onH 1 v) :=
      D.on_tensor 2 ⟨(1, 1), rfl⟩ u v
    rw [he x y, hm x y, hf x y, hs x y, hm₁ x, hm₁ y, alternatingTensor, map_sub, map_sub,
      hcross x y, hcross y x]
    simp only [map_add, LinearMap.add_apply, hskew (D.second.onH 1 x) (D.first.onH 1 y)]
    abel
  · have heq : (d.onH 2).comp e.toLinearMap = (4 : k) • (r.onH 2).comp e.toLinearMap := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      have hv : v = ![v 0, v 1] := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        have : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
      have hpure (x y : H[A; K; 1]) :
          d.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) =
            (4 : k) • r.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) := by
        rw [he x y, hd x y, hr x y, hd₁ x, hd₁ y]
        simp only [map_smul, LinearMap.smul_apply, smul_smul]
        norm_num
      change d.onH 2 (e (exteriorPower.ιMulti k 2 v)) =
        (4 : k) • r.onH 2 (e (exteriorPower.ιMulti k 2 v))
      exact (congrArg (fun w => d.onH 2 (e (exteriorPower.ιMulti k 2 w))) hv).trans
        ((hpure (v 0) (v 1)).trans
          (congrArg (fun w => (4 : k) • r.onH 2 (e (exteriorPower.ιMulti k 2 w))) hv).symm)
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact DFunLike.congr_fun heq w

#print axioms abelian_Cech_kunneth_aux
#print axioms abelian_H2_eq_exteriorSquare_H1_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
