module

public import HodgeLean.Adapters.IntersectionProduct

@[expose] public section

/-!
# The Chow ring statements of Track A3

Seven of the eight statements that the staged merge A3-1 moved from
`HodgeLean.Adapters.IntersectionProduct` to A3-2, with their statements and docstrings unchanged:
independence of the moved representative, the product on classes of properly meeting cycles,
commutativity, associativity, the unit, additivity and the projection formula. The eighth,
`a3i_cycleClass_intersect`, stays with A3-2: its body goes through the normal evaluation in
positive total codimension, which this file does not treat.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs

namespace HodgeLean.Adapters

/-- Independence of the moved representative: rationally equivalent cycles meeting `β`
properly have rationally equivalent products with `β`.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.2 and §8.3 (`V · W` is
represented by `Σ i(Z) [Z]` for proper intersections, and the product is defined on rational
equivalence classes); §20.4 (Serre's multiplicity agrees with Fulton's). -/
theorem a3i_intersect_ratEquiv (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α α' β : AlgebraicCycle X.left ℚ) (hα : α - α' ∈ a3i_ratAll X.left)
    (h : a3i_CyclesMeetProperly X.left α β) (h' : a3i_CyclesMeetProperly X.left α' β) :
    a3i_intersect X.left α β - a3i_intersect X.left α' β ∈ a3i_ratAll X.left :=
  a3i_intersect_ratEquiv_aux X α α' β hα h h'

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (α α' β : AlgebraicCycle X.left ℚ) (hα : α - α' ∈ a3i_ratAll X.left)
    (h : a3i_CyclesMeetProperly X.left α β) (h' : a3i_CyclesMeetProperly X.left α' β) :
    (QuotientAddGroup.mk (a3i_intersect X.left α β) : a3i_ChowTotal X.left) =
      QuotientAddGroup.mk (a3i_intersect X.left α' β) :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (a3i_intersect_ratEquiv X α α' β hα h h')

/-- On classes of properly meeting cycles, the product of the total Chow group is the class of
Serre's intersection cycle.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.2 and §8.3; §11.4 (moving
lemma); `a3i_moving` and `a3i_intersect_ratEquiv`. -/
theorem a3i_chowMul_mk (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α β : AlgebraicCycle X.left ℚ)
    (h : a3i_CyclesMeetProperly X.left α β) :
    a3i_chowMul X.left (QuotientAddGroup.mk α) (QuotientAddGroup.mk β) =
      QuotientAddGroup.mk (a3i_intersect X.left α β) :=
  a3i_chowMul_mk_aux X α β h

/-- On the complex point, `[pt] · [pt] = [pt]` in the total Chow group. -/
example : a3i_chowMul ccm16_point.left (QuotientAddGroup.mk (a3i_fundamental _))
    (QuotientAddGroup.mk (a3i_fundamental _)) =
      QuotientAddGroup.mk (a3i_fundamental ccm16_point.left) := by
  classical
  have : Subsingleton ccm16_point.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  rw [a3i_chowMul_mk ccm16_point, a3i_intersect_fundamental_left]
  intro u v _ _
  rw [Subsingleton.elim v u]
  exact (a3i_meetProperly_self_iff ccm16_point u).2
    (Order.coheight_eq_zero.mpr fun b _ => (Subsingleton.elim b u).le)

/-- The product of the total Chow group is commutative.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 (commutativity) and
§8.3 (`A^* X` is a commutative ring). -/
theorem a3i_chowMul_comm (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a b : a3i_ChowTotal X.left) :
    a3i_chowMul X.left a b = a3i_chowMul X.left b a :=
  a3i_chowMul_comm_aux X a b

/-- The product of the total Chow group is associative.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 (associativity) and
§8.3; Serre, *Algèbre locale, multiplicités*, Chapitre V (associativity of intersection
multiplicities). -/
theorem a3i_chowMul_assoc (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a b c : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (a3i_chowMul X.left a b) c =
      a3i_chowMul X.left a (a3i_chowMul X.left b c) :=
  a3i_chowMul_assoc_aux X a b c

/-- The class of `[X]` is a unit for the product of the total Chow group.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 and §8.3. -/
theorem a3i_chowMul_fundamental_left (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (a : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (QuotientAddGroup.mk (a3i_fundamental X.left)) a = a :=
  a3i_chowMul_fundamental_left_aux X a

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (a : a3i_ChowTotal X.left) :
    a3i_chowMul X.left a (QuotientAddGroup.mk (a3i_fundamental X.left)) = a := by
  rw [a3i_chowMul_comm, a3i_chowMul_fundamental_left]

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b c : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (a3i_chowMul X.left (QuotientAddGroup.mk (a3i_fundamental X.left)) b) c =
      a3i_chowMul X.left b c := by
  rw [a3i_chowMul_assoc, a3i_chowMul_fundamental_left]

/-- The product of the total Chow group is additive in the first variable.
Source: Fulton, *Intersection Theory*, second edition, §8.1 and §8.3 (bilinearity). -/
theorem a3i_chowMul_add_left (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a a' b : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (a + a') b = a3i_chowMul X.left a b + a3i_chowMul X.left a' b :=
  a3i_chowMul_add_left_aux X a a' b

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : a3i_ChowTotal X.left) : a3i_chowMul X.left 0 b = 0 := by
  have h := a3i_chowMul_add_left X 0 0 b
  rw [add_zero] at h
  exact left_eq_add.mp h

/-! ## Projection formula -/

/-- The projection formula for a flat proper morphism of smooth projective complex varieties,
up to rational equivalence: `f_*(α · f^*β) ~ f_*α · β`, with `f^*` the flat pullback
`ccm3_flatPullback`, when both intersections are proper.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 (projection
formula), §8.1 (for flat `f` the pullback is the flat pullback of §1.7) and Proposition 8.2. -/
theorem a3i_projection_formula {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : X ⟶ Y)
    [Flat f.left] [IsProper f.left] (α : AlgebraicCycle X.left ℚ)
    (β : AlgebraicCycle Y.left ℚ)
    (h₁ : a3i_CyclesMeetProperly X.left α (ccm3_flatPullback f.left β))
    (h₂ : a3i_CyclesMeetProperly Y.left (a1p_pushforward f.left α) β) :
    a1p_pushforward f.left (a3i_intersect X.left α (ccm3_flatPullback f.left β)) -
        a3i_intersect Y.left (a1p_pushforward f.left α) β ∈ a3i_ratAll Y.left :=
  a3i_projection_formula_aux f α β h₁ h₂

/-- The identity instance: both premises are the properness of `α` and `β`. -/
example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (α β : AlgebraicCycle X.left ℚ) (h : a3i_CyclesMeetProperly X.left α β) :
    a1p_pushforward (Over.Hom.left (𝟙 X))
        (a3i_intersect X.left α (ccm3_flatPullback (Over.Hom.left (𝟙 X)) β)) -
      a3i_intersect X.left (a1p_pushforward (Over.Hom.left (𝟙 X)) α) β ∈ a3i_ratAll X.left :=
  a3i_projection_formula (𝟙 X) α β
    (by convert h using 2; exact ccm3_flatPullback_id β)
    (by convert h using 2; exact a1p_pushforward_id α)

end HodgeLean.Adapters
