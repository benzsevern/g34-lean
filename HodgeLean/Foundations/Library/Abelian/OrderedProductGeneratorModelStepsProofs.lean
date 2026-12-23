module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductFixedGenerators
public import HodgeLean.Foundations.Library.Algebra.OrderedExteriorProduct
public import HodgeLean.Foundations.Program.CompensationAssemblyContraction
public import HodgeLean.Foundations.Program.CompensationEightfoldDefs

import HodgeLean.Foundations.Library.Algebra.ExteriorMapGrading
import HodgeLean.Foundations.Program.PrymContractionProjectionInterfaces
import HodgeLean.Adapters.F1575Products
import HodgeLean.Foundations.Symplectic

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem marking_succ {r : ℕ} (A : Fin (r + 1) → AbelianQuotient.Variety)
    (x : ∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) :
    let B := orderedProductVariety (fun j => A j.succ)
    orderedProduct_one A x =
      (homPullback (fst (A 0).X B.X) 1).baseChange ℂ (x 0) +
        (homPullback (snd (A 0).X B.X) 1).baseChange ℂ
          (orderedProduct_one (fun j => A j.succ) (fun j => x j.succ)) := by
  intro B
  let F := fun j : Fin (r + 1) => (A j).X
  let p := (homPullback (fst (A 0).X B.X) 1).baseChange ℂ
  let q := (homPullback (snd (A 0).X B.X) 1).baseChange ℂ
  let a := fun j : Fin r => (homPullback (cfd_proj r (fun i => F i.succ) j) 1).baseChange ℂ (x j.succ)
  have ht : ∀ j : Fin r,
      (homPullback (cfd_proj (r + 1) F j.succ) 1).baseChange ℂ (x j.succ) =
        q (a j) := by
    intro j
    have h := spec_homPullback_comp (snd (A 0).X B.X)
      (cfd_proj r (fun i => F i.succ) j) 1
    have hC := congrArg (fun f => LinearMap.baseChange ℂ f) h
    rw [LinearMap.baseChange_comp] at hC
    exact LinearMap.congr_fun hC (x j.succ)
  have hleft : orderedProduct_one A x = p (x 0) + ∑ j, q (a j) := by
    simp only [orderedProduct_one, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Fin.sum_univ_succ]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ht j)
  have hright : orderedProduct_one (fun j => A j.succ) (fun j => x j.succ) = ∑ j, a j := by
    simp only [orderedProduct_one, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, a, F]
  change orderedProduct_one A x = p (x 0) + q (orderedProduct_one _ _)
  rw [hleft, hright]
  exact congrArg (fun u => p (x 0) + u) (map_sum q a Finset.univ).symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_finCons_marking_apply_aux
    {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety) :
    let A : Fin (r + 1) → AbelianQuotient.Variety := Fin.cons P Q
    let B := orderedProductVariety Q
    ∀ (x : ∀ j : Fin (r + 1), ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_one A x =
        (homPullback (fst P.X B.X) 1).baseChange ℂ (x 0) +
          (homPullback (snd P.X B.X) 1).baseChange ℂ
            (orderedProduct_one Q (fun j => x j.succ)) := by
  intro A B x
  exact marking_succ A x

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_finCons_selected_component_aux
    {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety)
    {n m d : ℕ} (hd : n + m = d)
    (x : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ P.X 1)) :
    let A : Fin (r + 1) → AbelianQuotient.Variety := Fin.cons P Q
    let B := orderedProductVariety Q
    let V := fun j : Fin (r + 1) => ℂ ⊗[ℚ] HQ (A j).X 1
    let H := ℂ ⊗[ℚ] HQ (P.X ⊗ B.X) 1
    let fP := (homPullback (fst P.X B.X) 1).baseChange ℂ
    let fB := (homPullback (snd P.X B.X) 1).baseChange ℂ
    (∀ y : ∀ j, V j, orderedProduct_one A y =
      fP (y 0) + fB (orderedProduct_one Q (fun j => y j.succ))) →
    ∀ (Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ)),
      let model := ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap
        (g32c_gammaAbs x.val Z)
      let tailW := (List.ofFn fun j : Fin r => ExteriorAlgebra.map
        (LinearMap.single ℂ (fun i : Fin r => ℂ ⊗[ℚ] HQ (Q i).X 1) j) (Z j)).prod
      let t := DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i _) tailW m
      let v := exteriorPower.map n fP x
      let w := exteriorPower.map m fB (exteriorPower.map m (orderedProduct_one Q) t)
      DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i H)
        (ExteriorAlgebra.map (orderedProduct_one A) model) d =
        ⟨v.val * w.val, hd ▸ SetLike.mul_mem_graded
          (A := fun i : ℕ => ⋀[ℂ]^i H) v.property w.property⟩ := by
  intro A B V H fP fB hmark Z model tailW t v w
  let f := (orderedProduct_one A).comp (Fin.consLinearEquiv ℂ V).toLinearMap
  have hl : f ∘ₗ LinearMap.inl ℂ _ _ = fP := by
    apply LinearMap.ext
    intro x
    change orderedProduct_one A (Fin.consLinearEquiv ℂ V (x, 0)) = fP x
    rw [hmark]
    change fP x + fB (orderedProduct_one Q 0) = fP x
    have hz : fB (orderedProduct_one Q 0) = 0 :=
      (congrArg fB (map_zero (orderedProduct_one Q))).trans (map_zero fB)
    exact (congrArg (fun z => fP x + z) hz).trans (add_zero _)
  have hr : f ∘ₗ LinearMap.inr ℂ _ _ = fB ∘ₗ orderedProduct_one Q := by
    apply LinearMap.ext
    intro x
    change orderedProduct_one A (Fin.consLinearEquiv ℂ V (0, x)) =
      fB (orderedProduct_one Q x)
    rw [hmark]
    change fP 0 + fB (orderedProduct_one Q x) = fB (orderedProduct_one Q x)
    rw [map_zero, zero_add]
  have hp : ExteriorAlgebra.map (orderedProduct_one A) model =
      (v : ExteriorAlgebra ℂ _) * ExteriorAlgebra.map (fB ∘ₗ orderedProduct_one Q) tailW := by
    dsimp only [model]
    rw [g32c_map_map]
    change ExteriorAlgebra.map f (g32c_gammaAbs x.val Z) = _
    let N := fun i : Fin r => V i.succ
    let inr := LinearMap.inr ℂ (V 0) (∀ i, N i)
    have htail : (List.ofFn fun j : Fin r => ExteriorAlgebra.map
        (inr ∘ₗ LinearMap.single ℂ N j) (Z j)).prod =
        ExteriorAlgebra.map inr tailW := by
      change _ = ExteriorAlgebra.map inr (List.ofFn fun j : Fin r =>
        ExteriorAlgebra.map (LinearMap.single ℂ N j) (Z j)).prod
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (fun a => (List.ofFn a).prod)
        (funext fun j => (g32c_map_map (LinearMap.single ℂ N j) inr (Z j)).symm)
    have hgamma : g32c_gammaAbs x.val Z =
        ExteriorAlgebra.map (LinearMap.inl ℂ (V 0) (∀ i, N i)) x.val *
          ExteriorAlgebra.map inr tailW := by
      exact congrArg (fun a =>
        ExteriorAlgebra.map (LinearMap.inl ℂ (V 0) (∀ i, N i)) x.val * a) htail
    have hhead := (g32c_map_map (LinearMap.inl ℂ (V 0) (∀ i, N i)) f x.val).trans
      (congrArg (fun g => ExteriorAlgebra.map g x.val) hl)
    have htailMap := (g32c_map_map inr f tailW).trans
      (congrArg (fun g => ExteriorAlgebra.map g tailW) hr)
    exact (congrArg (ExteriorAlgebra.map f) hgamma).trans
      ((map_mul (ExteriorAlgebra.map f) _ _).trans
        (congrArg₂ (· * ·) (hhead.trans (exteriorPower.coe_map fP x).symm) htailMap))
  rw [hp]
  apply Subtype.ext
  let G := fun i : ℕ => ⋀[ℂ]^i H
  let b := ExteriorAlgebra.map (fB ∘ₗ orderedProduct_one Q) tailW
  change (DirectSum.decompose G (v.val * b) d).val = v.val * w.val
  have hn : n ≤ d := by omega
  calc
    _ = v.val * (DirectSum.decompose G b (d - n)).val :=
      DirectSum.coe_decompose_mul_of_left_mem_of_le G v.property hn
    _ = v.val * w.val := by
      rw [show d - n = m by omega]
      have hmap : DirectSum.decompose G b m = w :=
        (g32c_decompose_map (fB ∘ₗ orderedProduct_one Q) m tailW).trans
          (LinearMap.congr_fun (exteriorPower.map_comp (n := m) (orderedProduct_one Q) fB) t)
      exact congrArg (fun z : ⋀[ℂ]^m H => v.val * z.val) hmap

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem product_cupRealization_cross_aux
    (P B : AbelianQuotient.Variety) {n m d : ℕ} (hd : n + m = d) :
    let X := P.X ⊗ B.X
    let H := ℂ ⊗[ℚ] HQ X 1
    letI := (torusCohomology_cupProductOf P.X).finite
    letI := (torusCohomology_cupProductOf B.X).finite
    letI := (torusCohomology_cupProductOf X).finite
    ∀ (x : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ P.X 1)) (y : ⋀[ℂ]^m (ℂ ⊗[ℚ] HQ B.X 1)),
      let v := exteriorPower.map n ((homPullback (fst P.X B.X) 1).baseChange ℂ) x
      let w := exteriorPower.map m ((homPullback (snd P.X B.X) 1).baseChange ℂ) y
      ((cupProductOf X).cupWedgeMap d).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv d).symm
          (⟨v.val * w.val, hd ▸ SetLike.mul_mem_graded
            (A := fun i : ℕ => ⋀[ℂ]^i H) v.property w.property⟩ : ⋀[ℂ]^d H)) =
        (HQ.castEquiv X hd).toLinearMap.baseChange ℂ
          (cq8_crossC P.X B.X n m
            (((cupProductOf P.X).cupWedgeMap n).baseChange ℂ
              ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm x))
            (((cupProductOf B.X).cupWedgeMap m).baseChange ℂ
              ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv m).symm y))) := by
  subst d
  intro X H x y v w
  have hwedge : exteriorPower.wedge ℂ H n m v w =
      ⟨v.val * w.val, SetLike.mul_mem_graded v.property w.property⟩ :=
    Subtype.ext (Symplectic.coe_wedge v w)
  rw [show (HQ.castEquiv X (rfl : n + m = n + m)).toLinearMap =
    LinearMap.id from rfl, LinearMap.baseChange_id, LinearMap.id_apply]
  simp only [cq8_crossC, LinearMap.compl₁₂_apply]
  rw [g32c_cupC_pullback (fst P.X B.X) n x, g32c_cupC_pullback (snd P.X B.X) m y]
  simpa only [f1575ExteriorCohomology_eq_baseChange, hwedge] using
    f1575ExteriorCohomology_wedge (torusCohomology_cupProductOf X) n m v w

#print axioms orderedProduct_finCons_marking_apply_aux
#print axioms orderedProduct_finCons_selected_component_aux
#print axioms product_cupRealization_cross_aux

end HodgeLean.Foundations
