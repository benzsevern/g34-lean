module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductGeneratorModelProofs

/-!
# Ordered models for decomposable generator lifts

Implication from balanced head and tail weights and a homogeneous lift model
to fixedness of the generator class. Künneth compatibility and injectivity
identify the model when its tail component and degree are supplied.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Balanced head and tail weights preserve the class of each decomposable generator lift.
Source: G34 v1.5, Proposition 4.6, Steps 1 and 2. -/
public theorem orderedProduct_hgen_of_head_tail_weights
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
          C (exteriorPower.ιMulti ℂ n a) :=
  orderedProduct_hgen_of_head_tail_weights_aux J pol P Q W n c v hc z

example := @orderedProduct_hgen_of_head_tail_weights

#print axioms orderedProduct_hgen_of_head_tail_weights

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The ordered model realizes the cross product with the realized tail component.
Source: G34 v1.5, Proposition 4.6, Step 3 (Künneth formula). -/
public theorem orderedProduct_class_finCons_cross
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
            (orderedProduct_class Q k tailW)) :=
  orderedProduct_class_finCons_cross_aux P Q W n c k hc a

example := @orderedProduct_class_finCons_cross

#print axioms orderedProduct_class_finCons_cross

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A homogeneous ordered model is the unique homogeneous lift of its class.
Source: G34 v1.5, Proposition 4.6, Step 3; `orderedProduct_homogeneous_class_bijective`. -/
public theorem hmodel_of_class_injective
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    (t : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ht : t ∈ ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ξ : ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hclass : orderedProduct_class A c t = ξ)
    (w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hw : orderedProduct_class A c w = ξ) :
    (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = t :=
  hmodel_of_class_injective_aux A c t ht ξ hclass w hw

example := @hmodel_of_class_injective

#print axioms hmodel_of_class_injective

-- Evaluate the generator reduction at a homogeneous lift of a nonzero class.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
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
      ∀ u ∈ g32p_lefschetz J.X pol, ∀ (a : Fin n → W),
        C (exteriorPower.ιMulti ℂ n a) ≠ 0 →
        ∃ w : ⋀[ℂ]^(2 * c) (∀ j, V j),
          orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n a) ∧
          orderedProduct_class A c
            (exteriorPower.map (2 * c)
              (LinearMap.pi fun j =>
                Fin.cons (α := fun i => Module.End ℂ (V i)) (head u) (tail u) j ∘ₗ
                  LinearMap.proj j) w : ExteriorAlgebra ℂ (∀ j, V j)) ≠ 0 := by
  intro B A V headW realize C head tail Z hweights hmodel u hu a ha
  obtain ⟨w, hw⟩ := (orderedProduct_homogeneous_class_bijective A c).surjective
    (C (exteriorPower.ιMulti ℂ n a))
  refine ⟨w, hw, ?_⟩
  exact fun hz => ha ((orderedProduct_hgen_of_head_tail_weights J pol P Q W n c v hc z
    head tail Z hweights hmodel u hu a w hw).symm.trans hz)

-- The two Unit 10 suppliers give the exact lift equality used by Unit 9.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety)
    (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n c k : ℕ) (hc : n + 2 * k = 2 * c) :
    let B := orderedProductVariety Q
    let A : Fin (r + 1) → AbelianQuotient.Variety := Fin.cons P Q
    let V := fun j : Fin (r + 1) => ℂ ⊗[ℚ] HQ (A j).X 1
    letI := (torusCohomology_cupProductOf P.X).finite
    ∀ (Z : ∀ j : Fin r, ExteriorAlgebra ℂ (V j.succ)),
      let tailW := (List.ofFn fun j : Fin r => ExteriorAlgebra.map
        (LinearMap.single ℂ (fun i : Fin r => ℂ ⊗[ℚ] HQ (Q i).X 1) j) (Z j)).prod
      let z := orderedProduct_class Q k tailW
      let realize :=
        (((cupProductOf P.X).cupWedgeMap n).baseChange ℂ ∘ₗ
          (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap) ∘ₗ
            exteriorPower.map n W.subtype
      let C :=
        (HQ.castEquiv (P.X ⊗ B.X) hc).toLinearMap.baseChange ℂ ∘ₗ
          (cq8_crossC P.X B.X n (2 * k)).flip z ∘ₗ realize
      let model := fun a : Fin n → W =>
        ExteriorAlgebra.map (Fin.consLinearEquiv ℂ V).toLinearMap
          (g32c_gammaAbs (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)) Z)
      (∀ a, model a ∈ ⋀[ℂ]^(2 * c) (∀ j, V j)) →
      ∀ (a : Fin n → W) (w : ⋀[ℂ]^(2 * c) (∀ j, V j)),
        orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n a) →
        (w : ExteriorAlgebra ℂ (∀ j, V j)) = model a := by
  intro B A V Z tailW z realize C model ht a w hw
  exact hmodel_of_class_injective A c (model a) (ht a) (C (exteriorPower.ιMulti ℂ n a))
    (orderedProduct_class_finCons_cross P Q W n c k hc a Z) w hw

end HodgeLean.Foundations
