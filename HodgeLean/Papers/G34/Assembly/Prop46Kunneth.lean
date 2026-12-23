module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46KunnethProofs
public import HodgeLean.Papers.G34.Assembly.Prop46FactorTail
public import HodgeLean.Foundations.Library.LinearAlgebra.ExteriorPiWedge
import all HodgeLean.Papers.G34.Assembly.Prop46

/-!
# P-1: the top cup on the ordered complement factors through the per-factor top cups

The named proposition `Prop46.SchoenKunnethPairing` of `Prop46SchoenDefs`.

Route (Künneth plus projection formula, in the torus model of C7):

* `rationalExternal_eq_classOf` (body in `Prop46KunnethProofs`): the complexified rational external product of
  the factor classes `a_j = T_j(x_j)` is the torus class `orderedProduct_classOf` of the
  separated product `∏_j ι_j x_j` (pullback along each projection is `ι_j` on degree one, by
  `spec_homPullback_cupWedgeMap`; the cup in order is the wedge in order).
* `tailClass_eq_classOf`: the framed tail is the torus class of `∏_j ι_j ω_j`, with `ω_j` the
  wedge of the frame of factor `j` (`rfl`).
* `rationalExternal_tail_cup_ne_zero` (generic over the ordered family): the top cup of the
  framed tail with the rational external product is the torus class of
  `(∏_j ι_j ω_j) ∧ (∏_j ι_j x_j) = (-1)^{Σ_{i<j} p_i m_j} ∏_j ι_j (ω_j ∧ x_j)`
  (`ExteriorPiWedge.prod_mul_prod_eq_sign_smul`, the sign bookkeeping), which is nonzero when every
  per-factor top cup `T_j(ω_j) ∪ a_j = T_j(ω_j ∧ x_j)` is nonzero.
* `schoenKunnethPairing_supplied : Prop46.SchoenKunnethPairing`.

The five `_aux` bodies are in `ExteriorPiWedgeProofs`, `OrderedProductKunnethProofs` and
`Prop46KunnethProofs`. The proof uses the cup product at `cupProductOf`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1

namespace Prop46

set_option maxHeartbeats 400000 in
/-- **Projection formula, torus form.** If each factor class is the torus class `T_j(x_j)` of
`x_j ∈ ⋀^{p_j} (ℂ ⊗ H¹(Q_j))`, then the complexified rational external product is the torus class on
the ordered product of the separated product `∏_j ι_j x_j`. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex),
§4.2, Proposition 4.6, Step 3 (lines 306-310, the pairing on the product computed factor by factor);
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3, Lemma 1.3.1 (citation not checked
against the text); `spec_homPullback_cupWedgeMap`. -/
public theorem rationalExternal_eq_classOf {r : ℕ} (Q : Fin r → AbelianQuotient.Variety)
    (p : Fin r → ℕ) (a : ∀ j, HQ (Q j).X (p j))
    (x : ∀ j, ⋀[ℂ]^(p j) (ℂ ⊗[ℚ] HQ (Q j).X 1))
    (hx : ∀ j, f1575ExteriorCohomology (torusCohomology_cupProductOf (Q j).X) (p j) (x j) =
      (1 : ℂ) ⊗ₜ[ℚ] a j) :
    (1 : ℂ) ⊗ₜ[ℚ] rationalExternal Q p a =
      orderedProduct_classOf Q (∑ j, p j)
        (List.ofFn fun j => ExteriorAlgebra.map
          (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
          (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod :=
  rationalExternal_eq_classOf_aux Q p a x hx

example (Q : Fin 0 → AbelianQuotient.Variety) (p : Fin 0 → ℕ) (a : ∀ j, HQ (Q j).X (p j))
    (x : ∀ j, ⋀[ℂ]^(p j) (ℂ ⊗[ℚ] HQ (Q j).X 1))
    (hx : ∀ j, f1575ExteriorCohomology (torusCohomology_cupProductOf (Q j).X) (p j) (x j) =
      (1 : ℂ) ⊗ₜ[ℚ] a j) :
    (1 : ℂ) ⊗ₜ[ℚ] rationalExternal Q p a =
      orderedProduct_classOf Q (∑ j, p j)
        (List.ofFn fun j => ExteriorAlgebra.map
          (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
          (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod :=
  rationalExternal_eq_classOf Q p a x hx

/-- The framed tail is the torus class of the separated product of the frame wedges.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
(the tail `Z = ∧_i Z_i`); `MarkedCoupledTail.tailClass`, `orderedProduct_classOf`. -/
public theorem tailClass_eq_classOf {r : ℕ} (Q : Fin r → AbelianQuotient.Variety) (k : ℕ)
    (m : Fin r → ℕ) (frame : ∀ j, Fin (m j) → ℂ ⊗[ℚ] HQ (Q j).X 1) :
    MarkedCoupledTail.tailClass Q k m frame =
      orderedProduct_classOf Q (2 * k)
        (List.ofFn fun j => ExteriorAlgebra.map
          (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
          ((exteriorPower.ιMulti ℂ (m j) (frame j) : ⋀[ℂ]^(m j) (ℂ ⊗[ℚ] HQ (Q j).X 1)) :
            ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod :=
  rfl

set_option maxHeartbeats 400000 in
/-- **P-1, generic form (Künneth for the top cup).** On an ordered product of abelian varieties, let
`ω_j` be the wedge of a frame of `m_j` degree-one classes on factor `j`, with `Σ m_j = 2k`, and let
`a_j ∈ H^{p_j}(Q_j, ℚ)` with `Σ p_j = q`. If every per-factor top cup `T_j(ω_j) ∪ a_j` is nonzero,
then the cup of the framed tail with the rational external product of the `a_j` is nonzero, in any
degree `c = 2k + q`. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines
306-310); Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3, Lemma 1.3.1 (citation
not checked against the text); `ExteriorPiWedge.prod_mul_prod_ne_zero`,
`OrderedProductKunneth.orderedProduct_classOf_cupC`,
`OrderedProductKunneth.orderedProduct_classOf_ne_zero`, `rationalExternal_eq_classOf`. -/
public theorem rationalExternal_tail_cup_ne_zero {r : ℕ} (Q : Fin r → AbelianQuotient.Variety)
    (k : ℕ) (m : Fin r → ℕ) (frame : ∀ j, Fin (m j) → ℂ ⊗[ℚ] HQ (Q j).X 1)
    (hk : ∑ j, m j = 2 * k) (p : Fin r → ℕ) (a : ∀ j, HQ (Q j).X (p j)) {q c : ℕ}
    (degree : ∑ j, p j = q) (hv : 2 * k + q = c)
    (h : ∀ j, ∃ hvj : m j + p j = 2 * TopologicalSpace.dim (Q j).X.left,
      (cupProductOf (Q j).X).cupC hvj
        (f1575ExteriorCohomology (torusCohomology_cupProductOf (Q j).X) (m j)
          (exteriorPower.ιMulti ℂ (m j) (frame j))) ((1 : ℂ) ⊗ₜ[ℚ] a j) ≠ 0) :
    (cupProductOf (orderedProductVariety Q).X).cupC hv (MarkedCoupledTail.tailClass Q k m frame)
      ((1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (orderedProductVariety Q).X degree (rationalExternal Q p a)) ≠
        0 := by
  let x : ∀ j, ⋀[ℂ]^(p j) (ℂ ⊗[ℚ] HQ (Q j).X 1) := fun j =>
    (f1575ExteriorCohomology (torusCohomology_cupProductOf (Q j).X) (p j)).symm
      ((1 : ℂ) ⊗ₜ[ℚ] a j)
  have hx : ∀ j, f1575ExteriorCohomology (torusCohomology_cupProductOf (Q j).X) (p j) (x j) =
      (1 : ℂ) ⊗ₜ[ℚ] a j := fun j => LinearEquiv.apply_symm_apply _ _
  let ω : ∀ j, ⋀[ℂ]^(m j) (ℂ ⊗[ℚ] HQ (Q j).X 1) := fun j =>
    exteriorPower.ιMulti ℂ (m j) (frame j)
  have hne : ∀ j, (ω j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1)) * x j ≠ 0 := by
    intro j h0
    obtain ⟨hvj, hj⟩ := h j
    apply hj
    rw [← hx j]
    exact (TorusWedgeCup.cupC_eq_zero_iff_wedge_eq_zero (torusCohomology_cupProductOf (Q j).X)
      hvj (ω j) (x j)).2 (Subtype.ext h0)
  have hzw := ExteriorPiWedge.prod_mul_prod_ne_zero ω x hne
  have hz : (List.ofFn fun j => ExteriorAlgebra.map
      (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
      (ω j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod ∈
        ⋀[ℂ]^(2 * k) (∀ j, ℂ ⊗[ℚ] HQ (Q j).X 1) := by
    rw [← hk]
    exact ExteriorPiWedge.prod_map_single_mem _ fun j => (ω j).2
  have hw : (List.ofFn fun j => ExteriorAlgebra.map
      (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
      (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod ∈
        ⋀[ℂ]^q (∀ j, ℂ ⊗[ℚ] HQ (Q j).X 1) := by
    rw [← degree]
    exact ExteriorPiWedge.prod_map_single_mem _ fun j => (x j).2
  have hext : (1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (orderedProductVariety Q).X degree
      (rationalExternal Q p a) =
        orderedProduct_classOf Q q (List.ofFn fun j => ExteriorAlgebra.map
          (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
          (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod := by
    rw [← OrderedProductKunneth.orderedProduct_classOf_cast Q degree,
      ← rationalExternal_eq_classOf Q p a x hx, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
  rw [tailClass_eq_classOf, hext,
    OrderedProductKunneth.orderedProduct_classOf_cupC Q hv _ _ hz hw]
  refine OrderedProductKunneth.orderedProduct_classOf_ne_zero Q _ ?_ hzw
  rw [← hv]
  exact SetLike.mul_mem_graded (A := fun i : ℕ => ⋀[ℂ]^i (∀ j, ℂ ⊗[ℚ] HQ (Q j).X 1)) hz hw

/-- The frame degrees on the ordered complement have even sum: `Σ_j m₀ = 2 k`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
(the tail degree is even); `g34_actual_prop46_degrees`. -/
public theorem tailDegree_eq_two_mul (s : PrintedCoverIndex) :
    ∑ j, m₀ s j = 2 * tailHalfDegree s :=
  (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (g34_actual_prop46_degrees.2 s))).symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-1 (`SchoenKunnethPairing`).** On the ordered complement, if every per-factor top cup of
the factor tail with a rational factor is nonzero, then the top cup of the framed tail with the
rational external product is nonzero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310);
`rationalExternal_tail_cup_ne_zero`, `schoenRealize_eq_torus`, `tailDegree_eq_two_mul`. -/
public theorem schoenKunnethPairing_supplied : SchoenKunnethPairing := by
  intro s vectors factor degree h hv
  refine rationalExternal_tail_cup_ne_zero (Q₀ s) (tailHalfDegree s) (m₀ s) vectors
    (tailDegree_eq_two_mul s) (fun j => rank s (row(j))) factor degree hv (fun j => ?_)
  obtain ⟨hvj, hj⟩ := h j
  refine ⟨hvj, ?_⟩
  rw [schoenFactorTail, schoenRealize_eq_torus] at hj
  exact hj

#print axioms rationalExternal_eq_classOf
#print axioms tailClass_eq_classOf
#print axioms rationalExternal_tail_cup_ne_zero
#print axioms tailDegree_eq_two_mul
#print axioms schoenKunnethPairing_supplied

end Prop46

end HodgeLean.Foundations.Program.G34Native
