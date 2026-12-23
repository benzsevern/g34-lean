module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductGeneratorModelStepsProofs

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Split the successor projection marking into its head and tail pullbacks. Source:
Birkenhake–Lange, §1.3; the recursive projections `cfd_proj` (citation not checked against the
text). -/
public theorem orderedProduct_finCons_marking_apply
    {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety) :
    let A : Fin (r + 1) → AbelianQuotient.Variety := Fin.cons P Q
    let B := orderedProductVariety Q
    ∀ (x : ∀ j : Fin (r + 1), ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_one A x =
        (homPullback (fst P.X B.X) 1).baseChange ℂ (x 0) +
          (homPullback (snd P.X B.X) 1).baseChange ℂ
            (orderedProduct_one Q (fun j => x j.succ)) :=
  orderedProduct_finCons_marking_apply_aux P Q

example := @orderedProduct_finCons_marking_apply

#print axioms orderedProduct_finCons_marking_apply

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Select the tail degree complementary to the homogeneous head in the ordered model.
Source: G34 v1.5, Proposition 4.6, Step 3 (checked against source); graded exterior algebra. -/
public theorem orderedProduct_finCons_selected_component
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
          (A := fun i : ℕ => ⋀[ℂ]^i H) v.property w.property⟩ :=
  orderedProduct_finCons_selected_component_aux P Q hd x

example := @orderedProduct_finCons_selected_component

#print axioms orderedProduct_finCons_selected_component

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Realize the wedge of the two pulled-back homogeneous factors in the transported degree.
Source: G34 v1.5, Proposition 4.6, Step 3 (checked against source); `g32c_cupC_pullback`. -/
public theorem product_cupRealization_cross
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
              ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv m).symm y))) :=
  product_cupRealization_cross_aux P B hd

example := @product_cupRealization_cross

#print axioms product_cupRealization_cross

end HodgeLean.Foundations
