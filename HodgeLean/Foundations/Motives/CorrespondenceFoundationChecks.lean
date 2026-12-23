module

public import HodgeLean.Foundations.Motives.CorrespondenceChecks

@[expose] public section

/-! # Independent checks for graded correspondence prerequisites

The point computations use the cycle quotient and the actual cup-trace pairing.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
namespace CorrespondenceFoundationChecks

abbrev pt : Over (Spec ↧ℂ) := Over.mk (𝟙 (Spec ↧ℂ))

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

def prime (X : Scheme) [IrreducibleSpace X] (r : ℚ) : AlgebraicCycle X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single (genericPoint X) r

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

def a : a3i_ChowTotal pt.left := cycleQuotient _ (prime pt.left (2 : ℚ))

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

lemma a_realize : realize pt 0 a = (2 : ℚ) • cupUnit pt :=
  realize_representative_example

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

lemma a_grade : a ∈ chowPiece pt.left (0 : ℤ) := by
  classical
  apply AddSubgroup.mem_map.mpr
  refine ⟨prime pt.left (2 : ℚ), ?_, rfl⟩
  intro z hz
  have he : z = genericPoint pt.left := by
    by_contra hn
    exact hz (by simp only [prime, Function.locallyFinsuppWithin.single_apply, if_neg hn])
  rw [he]
  exact coheight_genericPoint _

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- A nonzero realized cycle comes from the specified codimension subgroup.
Source: Fulton, Intersection Theory, second edition, §§1.3, 19.1. -/
theorem graded_quotient_comparison_example : a ∈ chowPiece pt.left (0 : ℤ) ∧
    realize pt 0 a = (2 : ℚ) • cupUnit pt := ⟨a_grade, a_realize⟩
example : a ∈ chowPiece pt.left (0 : ℤ) := graded_quotient_comparison_example.1

namespace CorrespondenceFoundationChecks

theorem graded_quotient_comparison_falsification :
    realize pt 0 a ≠ (0 : HQ pt 0) := by
  rw [a_realize]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- A graded realization supplies a nonzero element of its actual set-theoretic image.
Source: Fulton §19.1. -/
theorem realize_range_example : (2 : ℚ) • cupUnit pt ∈
    Set.range (fun c : chowPiece pt.left (0 : ℤ) => realize pt 0 c.val) :=
  ⟨⟨a, a_grade⟩, a_realize⟩
example : (2 : ℚ) • cupUnit pt ∈
    Set.range (fun c : chowPiece pt.left (0 : ℤ) => realize pt 0 c.val) := realize_range_example

namespace CorrespondenceFoundationChecks

theorem realize_range_falsification :
    ¬ Set.range (fun c : chowPiece pt.left (0 : ℤ) => realize pt 0 c.val) = {0} := by
  intro h
  have he := realize_range_example
  rw [h, Set.mem_singleton_iff] at he
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt) he

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

lemma point_pairing (r s : ℚ) :
    pairing pt 0 0 0 rfl (r • cupUnit pt) (s • cupUnit pt) = r * s := by
  unfold pairing
  rw [cupProductOf_constants, (trace pt 0).map_smul]
  have h := trace_normalization_example
  rw [(trace pt 0).map_smul] at h
  change (2 : ℚ) * trace pt 0 (cupUnit pt) = 2 at h
  change r * s * trace pt 0 (cupUnit pt) = r * s
  have ht : trace pt 0 (cupUnit pt) = 1 := by linarith
  rw [ht, mul_one]

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- Complementary cup pairing detects a nonzero class against the unit.
Source: Hatcher, Algebraic Topology, §3.3. -/
theorem perfect_complementary_pairing_example :
    pairing pt 0 0 0 rfl ((2 : ℚ) • cupUnit pt) ((3 : ℚ) • cupUnit pt) = (6 : ℚ) := by
  rw [point_pairing]
  norm_num
example : pairing pt 0 0 0 rfl ((2 : ℚ) • cupUnit pt) ((3 : ℚ) • cupUnit pt) ≠ 0 := by
  rw [perfect_complementary_pairing_example]
  norm_num
namespace CorrespondenceFoundationChecks

theorem perfect_complementary_pairing_falsification :
    pairing pt 0 0 0 rfl ((2 : ℚ) • cupUnit pt) ((3 : ℚ) • cupUnit pt) ≠ (3 : ℚ) := by
  rw [perfect_complementary_pairing_example]
  norm_num

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

def fundamental : a3i_ChowTotal pt.left := cycleQuotient _ (a3i_fundamental pt.left)

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

namespace CorrespondenceFoundationChecks

lemma fundamental_mul : a3i_chowMul pt.left fundamental a = a :=
  a3i_chowMul_fundamental_left pt a

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- Multiplication by the actual fundamental class preserves a nonzero realized cycle.
Source: Fulton §§8.3, 19.1. -/
theorem chow_multiplication_realization_example :
    realize pt 0 (a3i_chowMul pt.left fundamental a) = (2 : ℚ) • cupUnit pt := by
  rw [fundamental_mul, a_realize]
example : realize pt 0 (a3i_chowMul pt.left fundamental a) = (2 : ℚ) • cupUnit pt :=
  chow_multiplication_realization_example
namespace CorrespondenceFoundationChecks

theorem chow_multiplication_realization_falsification :
    realize pt 0 (a3i_chowMul pt.left fundamental a) ≠ 0 := by
  rw [chow_multiplication_realization_example]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- Proper identity pushforward agrees with adjoint integration on a nonzero cycle.
Source: Fulton §§1.4, 19.1. -/
theorem proper_pushforward_gysin_example :
    realize pt 0 (push pt pt (𝟙 pt) a) =
      gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) (realize pt 0 a) := by
  rw [show push pt pt (𝟙 pt) a = a from flat_push_representative_example.2,
    a_realize]
  symm
  exact gysin_point_scalar_example 2
example : push pt pt (𝟙 pt) a = a := flat_push_representative_example.2
namespace CorrespondenceFoundationChecks

theorem proper_pushforward_gysin_falsification :
    realize pt 0 (push pt pt (𝟙 pt) a) ≠ 0 := by
  rw [show push pt pt (𝟙 pt) a = a from flat_push_representative_example.2, a_realize]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- Flat identity pullback preserves the actual nonzero graded class.
Source: Fulton §§1.7, 19.1. -/
theorem flat_pullback_realization_example : flat pt pt (𝟙 pt) a = a :=
  flat_push_representative_example.1
example : realize pt 0 (flat pt pt (𝟙 pt) a) = (2 : ℚ) • cupUnit pt := by
  rw [flat_pullback_realization_example, a_realize]
namespace CorrespondenceFoundationChecks

theorem flat_pullback_realization_falsification :
    realize pt 0 (flat pt pt (𝟙 pt) a) ≠ 0 := by
  rw [flat_pullback_realization_example, a_realize]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- Projection formula evaluated with a fundamental class and a nonzero input.
Source: Fulton Proposition 8.1.1. -/
theorem chow_projection_formula_example :
    push pt pt (𝟙 pt) (a3i_chowMul pt.left fundamental (flat pt pt (𝟙 pt) a)) =
      a3i_chowMul pt.left fundamental a := by
  rw [flat_pullback_realization_example, fundamental_mul]
  exact flat_push_representative_example.2
example : realize pt 0 (a3i_chowMul pt.left fundamental a) = (2 : ℚ) • cupUnit pt :=
  chow_multiplication_realization_example
namespace CorrespondenceFoundationChecks

theorem chow_projection_formula_falsification :
    realize pt 0 (push pt pt (𝟙 pt) (a3i_chowMul pt.left fundamental (flat pt pt (𝟙 pt) a))) ≠ 0 := by
  rw [chow_projection_formula_example]
  exact chow_multiplication_realization_falsification

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

/-- Flat base change evaluated on the identity cartesian square with a nonzero cycle.
Source: Fulton Proposition 1.7. -/
theorem chow_flat_base_change_example :
    flat pt pt (𝟙 pt) (push pt pt (𝟙 pt) a) = push pt pt (𝟙 pt) (flat pt pt (𝟙 pt) a) := by
  rw [show push pt pt (𝟙 pt) a = a from flat_push_representative_example.2,
    flat_pullback_realization_example]
  exact flat_push_representative_example.2.symm
example : IsPullback (𝟙 pt) (𝟙 pt) (𝟙 pt) (𝟙 pt) :=
  IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp]⟩
namespace CorrespondenceFoundationChecks

theorem chow_flat_base_change_falsification :
    realize pt 0 (flat pt pt (𝟙 pt) (push pt pt (𝟙 pt) a)) ≠ 0 := by
  rw [show push pt pt (𝟙 pt) a = a from flat_push_representative_example.2,
    flat_pullback_realization_example, a_realize]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

end CorrespondenceFoundationChecks
open CorrespondenceFoundationChecks

#print axioms graded_quotient_comparison_example
#print axioms realize_range_example
#print axioms perfect_complementary_pairing_example
#print axioms chow_multiplication_realization_example
#print axioms proper_pushforward_gysin_example
#print axioms flat_pullback_realization_example
#print axioms chow_projection_formula_example
#print axioms chow_flat_base_change_example
#print axioms graded_quotient_comparison_falsification
#print axioms realize_range_falsification
#print axioms perfect_complementary_pairing_falsification
#print axioms chow_multiplication_realization_falsification
#print axioms proper_pushforward_gysin_falsification
#print axioms flat_pullback_realization_falsification
#print axioms chow_projection_formula_falsification
#print axioms chow_flat_base_change_falsification
#print axioms curve_projection_twist_example
#print axioms action_hodge_grading_example
#print axioms gysin_point_scalar_example

end HodgeLean.Foundations.Motives
