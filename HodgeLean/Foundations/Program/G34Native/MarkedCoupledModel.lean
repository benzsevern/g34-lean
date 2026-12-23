module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledTailDefs

/-!
# The coupled class as the marked cup of its exterior model

For a head `P`, ordered tail factors `Q`, a subspace `W ⊆ H¹(P; ℂ)` and complementary tail frames,
`coupledModel` is the exterior tensor `Γ(t) = t ⊠ ⊠_j Z_j` of `MarkedCoupledTail.coupledClass_fixed`,
extended linearly to every `t ∈ ⋀ⁿ W` (on `t = ιMulti a` it is that theorem's `model a`).
`coupledClass_eq_markedCup` says the coupled class of `t` is the cup realization of the
degree-`2c` part of `Γ(t)` through any degree-one marking `mark` of `P ⊗ B` that is the head
pullback along the first factor plus `orderedProduct_one Q` pulled back along the second.
`orderedProduct_headTailOne_eq_one` is the Künneth gluing of that marking with
`orderedProduct_one (Fin.cons P Q)`.

Claimed: the identity for every `t ∈ ⋀ⁿ W` and every such marking. Not claimed: any invariance.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The exterior model `Γ(t) = t ⊠ ⊠_j Z_j` of the coupled class with `Z_j` the wedge of the `j`-th
tail frame, linear in `t ∈ ⋀ⁿ W`, in the exterior algebra of the ordered factors `Fin.cons P Q`.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, the correspondence `Γ` (checked against
source). -/
@[expose] public def coupledModel {r : ℕ} (P : AbelianQuotient.Variety)
    (Q : Fin r → AbelianQuotient.Variety) (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n : ℕ)
    (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1) :
    ⋀[ℂ]^n W →ₗ[ℂ] ExteriorAlgebra ℂ (∀ j : Fin (r + 1),
      ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1) :=
  let V := fun j : Fin (r + 1) =>
    ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1
  let Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ) := fun j => complementWedge (frame j)
  (ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap).toLinearMap ∘ₗ
    LinearMap.mulRight ℂ (List.ofFn fun j => ExteriorAlgebra.map
      (LinearMap.inr ℂ (ℂ ⊗[ℚ] HQ P.X 1) (∀ i : Fin r, V i.succ) ∘ₗ
        LinearMap.single ℂ (fun i : Fin r => V i.succ) j) (Z j)).prod ∘ₗ
    (ExteriorAlgebra.map (LinearMap.inl ℂ (ℂ ⊗[ℚ] HQ P.X 1) (∀ i : Fin r, V i.succ))).toLinearMap ∘ₗ
    (ExteriorAlgebra.map W.subtype).toLinearMap ∘ₗ (⋀[ℂ]^n W).subtype

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- On a decomposable head tensor, `coupledModel` is the model `map cons (Γ (headW a) Z)` of
`MarkedCoupledTail.coupledClass_fixed`.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, the correspondence `Γ` (checked against
source). -/
public theorem coupledModel_ιMulti {r : ℕ} (P : AbelianQuotient.Variety)
    (Q : Fin r → AbelianQuotient.Variety) (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n : ℕ)
    (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1) (a : Fin n → W) :
    let V := fun j : Fin (r + 1) =>
      ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1
    let Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ) := fun j => complementWedge (frame j)
    coupledModel P Q W n d frame (exteriorPower.ιMulti ℂ n a) =
      ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap
        (g32c_gammaAbs (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)) Z) :=
  rfl

set_option maxRecDepth 4000 in
/-- The ordered marking evaluated coordinatewise. Source: Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §1.3 (citation not checked against the text); `orderedProduct_one`. -/
public theorem orderedProduct_one_apply {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    (v : ∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) :
    orderedProduct_one A v =
      ∑ j, (homPullback (cfd_proj r (fun i => (A i).X) j) 1).baseChange ℂ (v j) := by
  simp only [orderedProduct_one, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Künneth gluing in degree one: the head pullback along the first factor plus the ordered tail
marking pulled back along the second is the ordered marking of `Fin.cons P Q`. Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3 (citation not checked against the
text); `orderedProduct_one`, `cfd_proj`. -/
public theorem orderedProduct_headTailOne_eq_one {r : ℕ} (P : AbelianQuotient.Variety)
    (Q : Fin r → AbelianQuotient.Variety)
    (v : ∀ j : Fin (r + 1),
      ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1) :
    (homPullback (fst P.X (orderedProductVariety Q).X) 1).baseChange ℂ (v 0) +
        (homPullback (snd P.X (orderedProductVariety Q).X) 1).baseChange ℂ
          (orderedProduct_one Q (fun j => v j.succ)) =
      orderedProduct_one (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) v := by
  rw [orderedProduct_one_apply (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) v,
    Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) rfl ?_
  rw [orderedProduct_one_apply Q (fun j => v j.succ)]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  have key := (congrArg (LinearMap.baseChange ℂ)
    (spec_homPullback_comp (snd P.X (orderedProductVariety Q).X)
      (cfd_proj r (fun i => (Q i).X) j) 1)).trans (LinearMap.baseChange_comp _ _)
  exact (LinearMap.congr_fun key (v j.succ)).symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The ordered cup realization is additive and homogeneous in the exterior tensor. Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation not checked
against the text); `orderedProduct_class`. -/
public theorem orderedProduct_class_add_smul {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    (p : ℕ) (x y : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) (a : ℂ) :
    orderedProduct_class A p (x + y) = orderedProduct_class A p x + orderedProduct_class A p y ∧
      orderedProduct_class A p (a • x) = a • orderedProduct_class A p x := by
  letI := (torusCohomology_cupProductOf (orderedProductVariety A).X).finite
  let L := ((cupProductOf (orderedProductVariety A).X).cupWedgeMap (2 * p)).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * p)).symm.toLinearMap ∘ₗ
      exteriorPower.map (2 * p) (orderedProduct_one A)
  have hL : ∀ z, orderedProduct_class A p z =
      L (DirectSum.decompose (fun m : ℕ => ⋀[ℂ]^m (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) z (2 * p)) :=
    fun z => rfl
  constructor
  · rw [hL, hL, hL, DirectSum.decompose_add, DirectSum.add_apply, map_add]
  · rw [hL, hL, DirectSum.decompose_smul, DirectSum.smul_apply, map_smul]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The coupled class of every `t ∈ ⋀ⁿ W` is the cup realization, through a head-tail marking of
`P ⊗ B`, of the degree-`2c` part of the exterior model `coupledModel t`. Source: Weil classes on
abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5 (weil-qsqrt3-v1.5), §4.2,
Proposition 4.6, Step 2, `π^*Γ` through the cup realization (checked against source);
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation not checked
against the text); `orderedProduct_class_finCons_cross`. -/
public theorem coupledClass_eq_markedCup {r : ℕ} (P : AbelianQuotient.Variety)
    (Q : Fin r → AbelianQuotient.Variety) (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1))
    (n c k : ℕ) (hc : n + 2 * k = 2 * c)
    (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1)
    (mark : (∀ j : Fin (r + 1),
        ℂ ⊗[ℚ] HQ ((Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) j).X 1) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (orderedProductVariety
        (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety)).X 1)
    (hmark : ∀ v, mark v =
      (homPullback (fst P.X (orderedProductVariety Q).X) 1).baseChange ℂ (v 0) +
        (homPullback (snd P.X (orderedProductVariety Q).X) 1).baseChange ℂ
          (orderedProduct_one Q (fun j => v j.succ)))
    (t : ⋀[ℂ]^n W) :
    letI := (torusCohomology_cupProductOf (orderedProductVariety
      (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety)).X).finite
    coupledClass P Q W n c k hc d frame t =
      ((cupProductOf (orderedProductVariety
          (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety)).X).cupWedgeMap
            (2 * c)).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * c)).symm
          (exteriorPower.map (2 * c) mark
            (DirectSum.decompose (fun m : ℕ => ⋀[ℂ]^m _)
              (coupledModel P Q W n d frame t) (2 * c)))) := by
  have hm : mark = orderedProduct_one (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) :=
    LinearMap.ext fun v => (hmark v).trans (orderedProduct_headTailOne_eq_one P Q v)
  subst hm
  change coupledClass P Q W n c k hc d frame t =
    orderedProduct_class (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) c
      (coupledModel P Q W n d frame t)
  have ht : t ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ n (M := W))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [coupledModel_ιMulti]
    exact (orderedProduct_class_finCons_cross P Q W n c k hc a
      (fun j => complementWedge (frame j))).symm
  | zero =>
    have h0 := (orderedProduct_class_add_smul
      (Fin.cons P Q : Fin (r + 1) → AbelianQuotient.Variety) c 0 0 0).2
    simp only [zero_smul] at h0
    rw [map_zero, map_zero, h0]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, (orderedProduct_class_add_smul _ c _ _ 0).1, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, map_smul, (orderedProduct_class_add_smul _ c _ 0 a).2, hx]

#print axioms coupledModel
#print axioms coupledModel_ιMulti
#print axioms orderedProduct_one_apply
#print axioms orderedProduct_headTailOne_eq_one
#print axioms orderedProduct_class_add_smul
#print axioms coupledClass_eq_markedCup

end HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail
