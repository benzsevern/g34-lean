module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledModel

/-!
# The coupled class as the marked cup of its exterior model (h46 unit HF-2)

For a wedge `t ∈ ⋀⁸ W.Vs` of the Prym head, `headRealize s t` is its cup realization in `H⁸`, and
every class of `g32p_wedgeClasses _ W.Vs 8` is one (`mem_wedgeClasses_iff_headRealize`). The coupled
class `coupled frame s hc (headRealize s t)` is the cup realization on the coupled product, through
a degree-one marking `mark` of `P ⊗ B`, of the degree-`2(4+k)` part of the exterior model
`Γ(t) = t ⊠ ⊠_j Z_j` (`MarkedCoupledTail.coupledModel`, with `Z_j` the wedge of the `j`-th frame
block): `coupled_eq_markedCup`, and at the canonical signed frame `coupled_canonical_eq_markedCup`.

`mark` is a parameter with the defining equation (head pullback along the first factor plus
`orderedProduct_one (Q₀ s)` pulled back along the second); HF-1's `Prop46.mark s` with
`Prop46.mark_apply s` has this form.

Claimed: the identity for every frame, every wedge and every such marking. Not claimed: any
invariance (units HF-3 to HF-5).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

attribute [local irreducible] markedComplementQuotient

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
local notation "k" => Prop46.tailHalfDegree
local notation "R" => (markedOrderedComplementCount + 1)

namespace Prop46

set_option quotPrecheck false in
local notation "headVariety(" s ")" => (⟨((P₀).fiber s).X, ((P₀).fiber s).grp,
  ((P₀).fiber s).comm, ((P₀).fiber s).integral, ((P₀).fiber s).smooth,
  ((P₀).fiber s).projective⟩ : AbelianQuotient.Variety)

/-- The cup realization of `⋀ⁿ S` in `Hⁿ(X; ℂ)` for a subspace `S ⊆ H¹(X; ℂ)`, the map `realize` of
`MarkedCoupledTail.coupledClass`. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed.
(2004), Lemma 1.3.1 (citation not checked against the text); `g32p_wedgeClasses`. -/
@[expose] public def wedgeRealize (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (n : ℕ) : ⋀[ℂ]^n S →ₗ[ℂ] ℂ ⊗[ℚ] HQ X n :=
  letI := (torusCohomology_cupProductOf X).finite
  (((cupProductOf X).cupWedgeMap n).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap) ∘ₗ
      exteriorPower.map n S.subtype

/-- The wedge classes of `S` in degree `n` are exactly the realizations `wedgeRealize X S m t`, for
any index `m = n` (the realization index may be written differently from the class index). Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation not checked
against the text); `g32p_wedgeClasses`. -/
public theorem mem_wedgeClasses_iff_wedgeRealize (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsCommMonObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (n m : ℕ) (h : n = m) (x : ℂ ⊗[ℚ] HQ X m) :
    x ∈ (h ▸ g32p_wedgeClasses X S n : Submodule ℂ (ℂ ⊗[ℚ] HQ X m)) ↔
      ∃ t : ⋀[ℂ]^m S, wedgeRealize X S m t = x := by
  subst h
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hy
    exact ⟨t, hyx⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.mem_map.2 ⟨_, LinearMap.mem_range.2 ⟨t, rfl⟩, rfl⟩

/-- The cup realization of `⋀⁸ W.Vs` in `H⁸` of the Prym head.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`wedgeRealize`. -/
@[expose] public def headRealize (s : PrintedCoverIndex) :
    ⋀[ℂ]^(2 * 4) ((P₀).fiber s).W.Vs →ₗ[ℂ] ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4) :=
  wedgeRealize ((P₀).fiber s).X ((P₀).fiber s).W.Vs (2 * 4)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- The wedge classes of `W.Vs` in degree `8` are exactly the realizations `headRealize s t`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`mem_wedgeClasses_iff_wedgeRealize`. -/
public theorem mem_wedgeClasses_iff_headRealize (s : PrintedCoverIndex)
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4)) :
    x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 ↔
      ∃ t : ⋀[ℂ]^(2 * 4) ((P₀).fiber s).W.Vs, headRealize s t = x :=
  mem_wedgeClasses_iff_wedgeRealize ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8 (2 * 4) rfl x

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- HF-2: the coupled class of a realized wedge `t ∈ ⋀⁸ W.Vs` is the cup realization on the coupled
product, through a head-tail marking `mark` of `P ⊗ B`, of the degree-`2(4+k)` part of the exterior
model `Γ(t) = t ⊠ ⊠_j Z_j` with `Z_j` the wedge of the `j`-th frame block. Source: G34 v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, the correspondence `Γ` and `π^*Γ` (checked
against source); Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation
not checked against the text); `MarkedCoupledTail.coupledClass_eq_markedCup`. -/
public theorem coupled_eq_markedCup (frame : SignedFrame) (s : PrintedCoverIndex)
    (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (mark : (∀ j : Fin R, ℂ ⊗[ℚ] HQ
        ((Fin.cons headVariety(s) (Q₀ s) : Fin R → AbelianQuotient.Variety) j).X 1) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (coupledProduct s).X 1)
    (hmark : ∀ v, mark v =
      (homPullback (fst ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ (v 0) +
        (homPullback (snd ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ
          (orderedProduct_one (Q₀ s) (fun j => v j.succ)))
    (t : ⋀[ℂ]^(2 * 4) ((P₀).fiber s).W.Vs) :
    letI := (torusCohomology_cupProductOf (coupledProduct s).X).finite
    coupled frame s hc (headRealize s t) =
      ((cupProductOf (coupledProduct s).X).cupWedgeMap (2 * (4 + k s))).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * (4 + k s))).symm
          (exteriorPower.map (2 * (4 + k s)) mark
            (DirectSum.decompose (fun m : ℕ => ⋀[ℂ]^m (∀ j : Fin R, ℂ ⊗[ℚ] HQ
                ((Fin.cons headVariety(s) (Q₀ s) : Fin R → AbelianQuotient.Variety) j).X 1))
              (MarkedCoupledTail.coupledModel headVariety(s) (Q₀ s) ((P₀).fiber s).W.Vs (2 * 4)
                (m₀ s) (frame.vectors s) t) (2 * (4 + k s))))) :=
  MarkedCoupledTail.coupledClass_eq_markedCup headVariety(s) (Q₀ s) ((P₀).fiber s).W.Vs
    (2 * 4) (4 + k s) (k s) hc (m₀ s) (frame.vectors s) mark hmark t

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- HF-2 at the canonical signed frame.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`coupled_eq_markedCup`, `canonicalSignedFrame`. -/
public theorem coupled_canonical_eq_markedCup (s : PrintedCoverIndex)
    (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (mark : (∀ j : Fin R, ℂ ⊗[ℚ] HQ
        ((Fin.cons headVariety(s) (Q₀ s) : Fin R → AbelianQuotient.Variety) j).X 1) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (coupledProduct s).X 1)
    (hmark : ∀ v, mark v =
      (homPullback (fst ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ (v 0) +
        (homPullback (snd ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ
          (orderedProduct_one (Q₀ s) (fun j => v j.succ)))
    (t : ⋀[ℂ]^(2 * 4) ((P₀).fiber s).W.Vs) :
    letI := (torusCohomology_cupProductOf (coupledProduct s).X).finite
    coupled canonicalSignedFrame s hc (headRealize s t) =
      ((cupProductOf (coupledProduct s).X).cupWedgeMap (2 * (4 + k s))).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * (4 + k s))).symm
          (exteriorPower.map (2 * (4 + k s)) mark
            (DirectSum.decompose (fun m : ℕ => ⋀[ℂ]^m (∀ j : Fin R, ℂ ⊗[ℚ] HQ
                ((Fin.cons headVariety(s) (Q₀ s) : Fin R → AbelianQuotient.Variety) j).X 1))
              (MarkedCoupledTail.coupledModel headVariety(s) (Q₀ s) ((P₀).fiber s).W.Vs (2 * 4)
                (m₀ s) (canonicalSignedFrame.vectors s) t) (2 * (4 + k s))))) :=
  coupled_eq_markedCup canonicalSignedFrame s hc mark hmark t

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
/-- HF-2 on the binder of `PulledCoupledInvariant`: every wedge class `x` of `W.Vs` in degree `8`
has a wedge `t` whose marked cup of the exterior model is the coupled class of `x`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`mem_wedgeClasses_iff_headRealize`, `coupled_eq_markedCup`. -/
public theorem coupled_eq_markedCup_of_mem (frame : SignedFrame) (s : PrintedCoverIndex)
    (hc : 2 * 4 + 2 * k s = 2 * (4 + k s))
    (mark : (∀ j : Fin R, ℂ ⊗[ℚ] HQ
        ((Fin.cons headVariety(s) (Q₀ s) : Fin R → AbelianQuotient.Variety) j).X 1) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (coupledProduct s).X 1)
    (hmark : ∀ v, mark v =
      (homPullback (fst ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ (v 0) +
        (homPullback (snd ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ
          (orderedProduct_one (Q₀ s) (fun j => v j.succ)))
    (x : ℂ ⊗[ℚ] HQ ((P₀).fiber s).X (2 * 4))
    (hx : x ∈ g32p_wedgeClasses ((P₀).fiber s).X ((P₀).fiber s).W.Vs 8) :
    letI := (torusCohomology_cupProductOf (coupledProduct s).X).finite
    ∃ t : ⋀[ℂ]^(2 * 4) ((P₀).fiber s).W.Vs,
      coupled frame s hc x =
        ((cupProductOf (coupledProduct s).X).cupWedgeMap (2 * (4 + k s))).baseChange ℂ
          ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * (4 + k s))).symm
            (exteriorPower.map (2 * (4 + k s)) mark
              (DirectSum.decompose (fun m : ℕ => ⋀[ℂ]^m (∀ j : Fin R, ℂ ⊗[ℚ] HQ
                  ((Fin.cons headVariety(s) (Q₀ s) : Fin R → AbelianQuotient.Variety) j).X 1))
                (MarkedCoupledTail.coupledModel headVariety(s) (Q₀ s) ((P₀).fiber s).W.Vs (2 * 4)
                  (m₀ s) (frame.vectors s) t) (2 * (4 + k s))))) :=
  ((mem_wedgeClasses_iff_headRealize s x).1 hx).imp fun t ht => by
    subst ht
    exact coupled_eq_markedCup frame s hc mark hmark t

end Prop46

#print axioms Prop46.wedgeRealize
#print axioms Prop46.mem_wedgeClasses_iff_wedgeRealize
#print axioms Prop46.headRealize
#print axioms Prop46.mem_wedgeClasses_iff_headRealize
#print axioms Prop46.coupled_eq_markedCup
#print axioms Prop46.coupled_canonical_eq_markedCup
#print axioms Prop46.coupled_eq_markedCup_of_mem

end HodgeLean.Foundations.Program.G34Native
