module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductFixedGenerators
public import HodgeLean.Foundations.Library.Representation.ComplementaryProductOrderedFixed
public import HodgeLean.Foundations.Program.CompensationAssemblyContraction
public import HodgeLean.Foundations.Program.CompensationEightfoldDefs
import HodgeLean.Foundations.Library.Abelian.OrderedProductGeneratorModelSteps
import HodgeLean.Foundations.Library.Algebra.ExteriorMapGrading

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_hgen_of_head_tail_weights_aux
    (J : AbelianQuotient.Variety) (pol : HQ J.X 2)
    {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety)
    (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n : ℕ)
    (c v : ℕ) (hc : n + v = 2 * c)
    (z : ℂ ⊗[ℚ] HQ (orderedProductVariety Q).X v) :
    let B := orderedProductVariety Q
    let A : Fin (r + 1) → AbelianQuotient.Variety := Fin.cons P Q
    let V := fun j : Fin (r + 1) => ℂ ⊗[ℚ] HQ (A j).X 1
    let headW := fun a : Fin n → W =>
      ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)
    letI := (torusCohomology_cupProductOf P.X).finite
    let realize :=
      (((cupProductOf P.X).cupWedgeMap n).baseChange ℂ ∘ₗ
        (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap) ∘ₗ
          exteriorPower.map n W.subtype
    let C :=
      (HQ.castEquiv (P.X ⊗ B.X) hc).toLinearMap.baseChange ℂ ∘ₗ
        (cq8_crossC P.X B.X n v).flip z ∘ₗ realize
    ∀ (head : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → Module.End ℂ (V 0))
      (tail : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → ∀ j : Fin r, Module.End ℂ (V j.succ))
      (Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ)),
      (∀ u ∈ g32p_lefschetz J.X pol, ∃ (α : ℂˣ) (β : Fin r → ℂˣ),
        α = ∏ j, β j ∧
        (∀ a, ExteriorAlgebra.map (head u) (headW a) = (α : ℂ) • headW a) ∧
        (∀ j, ExteriorAlgebra.map (tail u j) (Z j) = ((β j : ℂ)⁻¹) • Z j)) →
      (∀ (a : Fin n → W) (w : ⋀[ℂ]^(2 * c) (∀ j, V j)),
        orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n a) →
        (w : ExteriorAlgebra ℂ (∀ j, V j)) =
          ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap (g32c_gammaAbs (headW a) Z)) →
      ∀ u ∈ g32p_lefschetz J.X pol, ∀ (a : Fin n → W)
        (w : ⋀[ℂ]^(2 * c) (∀ j, V j)),
        orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n a) →
        orderedProduct_class A c
          (exteriorPower.map (2 * c)
            (LinearMap.pi fun j =>
              Fin.cons (α := fun i => Module.End ℂ (V i)) (head u) (tail u) j ∘ₗ
                LinearMap.proj j) w : ExteriorAlgebra ℂ (∀ j, V j)) =
          C (exteriorPower.ιMulti ℂ n a) := by
  intro B A V headW realize C head tail Z hweights hmodel u hu a w hw
  obtain ⟨α, β, hbalance, hx, hZ⟩ := hweights u hu
  have hfixed := finCons_complementaryProduct_fixed V (head u) (tail u) (headW a) Z
    α β hbalance (hx a) hZ
  have hwmodel := hmodel a w hw
  rw [cq_exteriorPower_map_coe, hwmodel, hfixed]
  exact (congrArg (orderedProduct_class A c) hwmodel).symm.trans hw

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_class_finCons_cross_aux
    {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety)
    (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n : ℕ)
    (c k : ℕ) (hc : n + 2 * k = 2 * c) (a : Fin n → W) :
    let B := orderedProductVariety Q
    let A : Fin (r + 1) → AbelianQuotient.Variety := Fin.cons P Q
    let V := fun j : Fin (r + 1) => ℂ ⊗[ℚ] HQ (A j).X 1
    let headW := fun a : Fin n → W =>
      ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)
    letI := (torusCohomology_cupProductOf P.X).finite
    let realize :=
      (((cupProductOf P.X).cupWedgeMap n).baseChange ℂ ∘ₗ
        (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap) ∘ₗ
          exteriorPower.map n W.subtype
    ∀ (Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ)),
      let tailW := (List.ofFn fun j : Fin r => ExteriorAlgebra.map
        (LinearMap.single ℂ (fun i : Fin r => ℂ ⊗[ℚ] HQ (Q i).X 1) j) (Z j)).prod
      orderedProduct_class A c
        (ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap (g32c_gammaAbs (headW a) Z)) =
        (HQ.castEquiv (P.X ⊗ B.X) hc).toLinearMap.baseChange ℂ
          (cq8_crossC P.X B.X n (2 * k) (realize (exteriorPower.ιMulti ℂ n a))
            (orderedProduct_class Q k tailW)) := by
  intro B A V headW realize Z tailW
  let D := orderedProductVariety A
  let h := exteriorPower.map n W.subtype (exteriorPower.ιMulti ℂ n a)
  let model := ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap
    (g32c_gammaAbs h.val Z)
  have hhead : h.val = headW a :=
    exteriorPower.coe_map W.subtype (exteriorPower.ιMulti ℂ n a)
  let t := DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i _) tailW (2 * k)
  let y := exteriorPower.map (2 * k) (orderedProduct_one Q) t
  let fP := (homPullback (fst P.X B.X) 1).baseChange ℂ
  let fB := (homPullback (snd P.X B.X) 1).baseChange ℂ
  let v := exteriorPower.map n fP h
  let w := exteriorPower.map (2 * k) fB y
  let H := ℂ ⊗[ℚ] HQ (P.X ⊗ B.X) 1
  let cut : ⋀[ℂ]^(2 * c) H :=
    ⟨v.val * w.val, hc ▸ SetLike.mul_mem_graded
      (A := fun i : ℕ => ⋀[ℂ]^i H) v.property w.property⟩
  have hdecomp :
      exteriorPower.map (2 * c) (orderedProduct_one A)
        (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (∀ j, V j)) model (2 * c)) = cut :=
    (g32c_decompose_map (orderedProduct_one A) (2 * c) model).symm.trans
      (orderedProduct_finCons_selected_component P Q hc h
        (orderedProduct_finCons_marking_apply P Q) Z)
  rw [← hhead]
  change ((cupProductOf D.X).cupWedgeMap (2 * c)).baseChange ℂ
    ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * c)).symm
      (exteriorPower.map (2 * c) (orderedProduct_one A)
        (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i (∀ j, V j)) model (2 * c)))) = _
  rw [hdecomp]
  exact product_cupRealization_cross P B hc h y

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem hmodel_of_class_injective_aux
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    (t : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ht : t ∈ ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ξ : ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hclass : orderedProduct_class A c t = ξ)
    (w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hw : orderedProduct_class A c w = ξ) :
    (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = t := by
  exact congrArg Subtype.val
    ((orderedProduct_homogeneous_class_bijective A c).injective
      (show orderedProduct_class A c w = orderedProduct_class A c (⟨t, ht⟩ : ⋀[ℂ]^(2 * c) _)
        from hw.trans hclass.symm))


#print axioms orderedProduct_hgen_of_head_tail_weights_aux
#print axioms orderedProduct_class_finCons_cross_aux
#print axioms hmodel_of_class_injective_aux

end HodgeLean.Foundations
