module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs
public import HodgeLean.Adapters.IntersectionProductCCSupport
public import HodgeLean.Adapters.AbelianHomPullback
public import HodgeLean.Adapters.CycleClassHodgeCurve

@[expose] public section

/-! # Independent correspondence checks

Only constructions and existing results are imported. No correspondence obligation
is used by these evaluations and perturbations.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

namespace CorrespondenceChecks

lemma trace_zero_coordinate (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (r : ℚ) :
    trace X 0 (r • (cupUnit X)) = r := by
  let e := cupProductOf_zeroEquiv X
  have hex : ∃ t : HQ X 0 →ₗ[ℚ] ℚ,
      ∀ (z : X.left) (hz : Order.coheight z = (0 : ℕ)),
        t (cycleComponentSheafClass X z hz) = (1 : ℚ) := by
    refine ⟨e.symm.toLinearMap, ?_⟩
    intro z hz
    rw [cycleComponentSheafClass_generic X z hz]
    change e.symm (cupUnit X) = (1 : ℚ)
    have he : e (1 : ℚ) = (cupUnit X) := by
      change (1 : ℚ) • (cupUnit X) = _
      exact one_smul _ _
    rw [← he]
    exact e.symm_apply_apply _
  have ht := Classical.epsilon_spec hex
  change ∀ (z : X.left) (hz : Order.coheight z = (0 : ℕ)),
    trace X 0 (cycleComponentSheafClass X z hz) = (1 : ℚ) at ht
  have hu := ht (genericPoint X.left) (coheight_genericPoint X.left)
  rw [cycleComponentSheafClass_generic X _ _] at hu
  change trace X 0 (cupUnit X) = (1 : ℚ) at hu
  calc
    trace X 0 (r • cupUnit X) = r • trace X 0 (cupUnit X) := (trace X 0).map_smul _ _
    _ = r := by rw [hu]; exact mul_one r

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma pairing_zero_coordinate (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (r s : ℚ) :
    pairing X 0 0 0 rfl (r • cupUnit X) (s • cupUnit X) = r * s := by
  unfold pairing
  rw [cupProductOf_constants]
  exact trace_zero_coordinate X (r * s)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

set_option maxHeartbeats 400000 in
lemma gysin_zero_coordinate {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (f : X ⟶ Y) (r : ℚ) :
    gysin f 0 0 0 0 (by omega) (by omega) (r • cupUnit X) = r • cupUnit Y := by
  have hex : ∃ b : HQ Y 0, ∀ c : HQ Y 0,
      pairing Y 0 0 0 rfl b c =
        pairing X 0 0 0 rfl (r • cupUnit X) (homPullback f 0 c) := by
    refine ⟨r • cupUnit Y, ?_⟩
    intro c
    obtain ⟨s, hs⟩ := (cupProductOf_zeroEquiv Y).surjective c
    change s • cupUnit Y = c at hs
    rw [← hs, (homPullback f 0).map_smul, spec_homPullback_unit]
    rw [pairing_zero_coordinate, pairing_zero_coordinate]
  have ht : ∀ c : HQ Y 0,
      pairing Y 0 0 0 rfl
        (gysin f 0 0 0 0 (by omega) (by omega) (r • cupUnit X)) c =
      pairing X 0 0 0 rfl (r • cupUnit X) (homPullback f 0 c) := by
    dsimp only [gysin, Nat.sub_self, Nat.mul_zero]
    exact Classical.epsilon_spec hex
  obtain ⟨s, hs⟩ := (cupProductOf_zeroEquiv Y).surjective
    (gysin f 0 0 0 0 (by omega) (by omega) (r • cupUnit X))
  change s • cupUnit Y = _ at hs
  have h := ht ((1 : ℚ) • cupUnit Y)
  rw [← hs, (homPullback f 0).map_smul, spec_homPullback_unit,
    pairing_zero_coordinate, pairing_zero_coordinate, mul_one, mul_one] at h
  exact hs.symm.trans (congrArg (fun t : ℚ => t • cupUnit Y) h)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma ratAll_pointlike (X : Scheme) [IsLocallyNoetherian X] [Subsingleton X] :
    a3i_ratAll X = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply iSup_le
  intro k
  change AddSubgroup.closure _ ≤ ⊥
  apply (AddSubgroup.closure_le _).mpr
  rintro c ⟨w, φ, r, hw, -, -⟩
  have hh : Order.height w = (0 : ℕ∞) :=
    Order.height_eq_zero.mpr (fun y _ => le_of_eq (Subsingleton.elim _ _))
  have hz : (k + 1 : ℕ) = (0 : ℕ) := by exact_mod_cast hw.symm.trans hh
  omega

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma quotient_injective_pointlike (X : Scheme) [IsLocallyNoetherian X]
    [Subsingleton X] : Function.Injective (cycleQuotient X) := by
  intro a b h
  have hmem : a - b ∈ a3i_ratAll X := QuotientAddGroup.eq_iff_sub_mem.mp h
  rw [ratAll_pointlike, AddSubgroup.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma representative_pointlike (X : Scheme) [IsLocallyNoetherian X]
    [Subsingleton X] (a : AlgebraicCycle X ℚ) : (cycleQuotient X a).out = a := by
  apply quotient_injective_pointlike X
  exact Quotient.out_eq _

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

abbrev pt : Over (Spec ↧ℂ) := Over.mk (𝟙 (Spec ↧ℂ))

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

instance : Subsingleton pt.left := by
  change Subsingleton (PrimeSpectrum ℂ)
  refine ⟨fun a b => ?_⟩
  apply PrimeSpectrum.ext
  exact (Ideal.eq_bot_of_prime a.asIdeal).trans (Ideal.eq_bot_of_prime b.asIdeal).symm

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def terminal_product {X Y : Over (Spec ↧ℂ)}
    (hX : Limits.IsTerminal X) (hY : Limits.IsTerminal Y) :
    Limits.IsTerminal (gagam_product X Y) :=
  Limits.IsTerminal.ofUniqueHom
    (fun T => CartesianMonoidalCategory.lift (hX.from T) (hY.from T))
    (fun T f => by
      apply CartesianMonoidalCategory.hom_ext
      · exact hX.hom_ext _ _
      · exact hY.hom_ext _ _)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def pt_terminal : Limits.IsTerminal pt := Over.mkIdTerminal

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def square_terminal := terminal_product pt_terminal pt_terminal

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def cube_terminal := terminal_product square_terminal pt_terminal

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def pointFst : gagam_product pt pt ⟶ pt := CartesianMonoidalCategory.fst pt pt

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def pointSnd : gagam_product pt pt ⟶ pt := CartesianMonoidalCategory.snd pt pt

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

instance : Subsingleton (gagam_product pt pt).left := by
  haveI : IsIso (CartesianMonoidalCategory.snd pt pt) :=
    Limits.isIso_of_isTerminal square_terminal pt_terminal _
  haveI : IsIso (CartesianMonoidalCategory.snd pt pt).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec ↧ℂ)).map (CartesianMonoidalCategory.snd pt pt)))
  exact (CartesianMonoidalCategory.snd pt pt).left.homeomorph.subsingleton

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def prime (X : Scheme) [IrreducibleSpace X] (r : ℚ) : AlgebraicCycle X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single (genericPoint X) r

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma prime_nonzero (X : Scheme) [IrreducibleSpace X] (r : ℚ) (hr : r ≠ 0) :
    prime X r ≠ 0 := by
  classical
  intro h
  have he := congrArg (fun c : AlgebraicCycle X ℚ => c (genericPoint X)) h
  exact hr (by simpa [prime] using he)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma realize_pointlike (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [Subsingleton X.left] (r : ℚ) :
    realize X 0 (cycleQuotient X.left (prime X.left r)) = r • (cupUnit X) := by
  rw [realize, representative_pointlike]
  let v : HQ X 0 := cycleComponentSheafClass X (genericPoint X.left) (coheight_genericPoint X.left)
  have hv : v = cupUnit X := cycleComponentSheafClass_generic X _ _
  have hc : ccm3_cycleClass X 0 (prime X.left r) = r • v :=
    a3cc_cycleClass_single X 0 _ (coheight_genericPoint X.left) r
  exact hc.trans (congrArg (fun w : HQ X 0 => r • w) hv)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

set_option maxHeartbeats 400000 in
lemma cohomAction_pointlike (r s : ℚ) :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left r)) (s • (cupUnit pt)) =
        (s * r) • (cupUnit pt) := by
  have hpb : homPullback (X := pt) (Y := gagam_product pt pt)
      pointFst 0 (s • cupUnit pt) =
      s • cupUnit (gagam_product pt pt) := by
    rw [(homPullback (X := pt) (Y := gagam_product pt pt)
      pointFst 0).map_smul, spec_homPullback_unit]
  change gysin (X := gagam_product pt pt) (Y := pt)
    pointSnd 0 0 0 0 (by omega) (by omega)
    ((cupProductOf (gagam_product pt pt)).cup rfl
      (homPullback (X := pt) (Y := gagam_product pt pt)
        pointFst 0 (s • cupUnit pt))
      (realize (gagam_product pt pt) 0 (cycleQuotient _ (prime _ r)))) = _
  rw [realize_pointlike, hpb, cupProductOf_constants]
  exact gysin_zero_coordinate (X := gagam_product pt pt) (Y := pt) _ _

end CorrespondenceChecks
open CorrespondenceChecks

/-- Trace normalization evaluates the nonzero class twice the unit.
Source: the normalized trace construction and degree-zero cup coordinates. -/
theorem trace_normalization_example : trace pt 0 ((2 : ℚ) • (cupUnit pt)) = (2 : ℚ) :=
  trace_zero_coordinate pt 2

example : trace pt 0 ((2 : ℚ) • (cupUnit pt)) ≠ (1 : ℚ) := by
  rw [trace_normalization_example]
  norm_num

namespace CorrespondenceChecks

theorem trace_normalization_falsification :
    trace pt 0 ((2 : ℚ) • (cupUnit pt)) ≠ (4 : ℚ) := by
  rw [trace_normalization_example]
  norm_num

end CorrespondenceChecks
open CorrespondenceChecks

/-- The adjoint construction evaluates on a nonzero input class.
Source: the cup-pairing adjoint equation in degree zero. -/
theorem gysin_adjoint_example :
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((3 : ℚ) • (cupUnit pt)) =
      (3 : ℚ) • (cupUnit pt) := gysin_zero_coordinate _ _

example : gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((3 : ℚ) • (cupUnit pt)) ≠ 0 := by
  rw [gysin_adjoint_example]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

namespace CorrespondenceChecks

theorem gysin_adjoint_falsification :
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((3 : ℚ) • (cupUnit pt)) ≠
      (6 : ℚ) • (cupUnit pt) := by
  rw [gysin_adjoint_example]
  intro h
  have he := (smul_left_injective ℚ (cupProductOf_unit_ne_zero pt)) h
  norm_num at he

end CorrespondenceChecks
open CorrespondenceChecks

/-- Realize the nonzero class of twice the prime point in the library quotient.
Source: `a3cc_cycleClass_single` and the total Chow quotient. -/
theorem realize_representative_example :
    realize pt 0 (cycleQuotient _ (prime pt.left (2 : ℚ))) = (2 : ℚ) • (cupUnit pt) :=
  realize_pointlike pt 2

example : cycleQuotient pt.left (prime pt.left (2 : ℚ)) ≠ 0 := by
  intro h
  have he := quotient_injective_pointlike pt.left (h.trans (map_zero _).symm)
  exact prime_nonzero _ _ (by norm_num) he

namespace CorrespondenceChecks

theorem realize_representative_falsification :
    realize pt 0 (cycleQuotient _ (prime pt.left (2 : ℚ))) ≠ (1 : ℚ) • (cupUnit pt) := by
  rw [realize_representative_example]
  intro h
  have he := (smul_left_injective ℚ (cupProductOf_unit_ne_zero pt)) h
  norm_num at he

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma unit_scalars_ne (r s : ℚ) (h : r ≠ s) : r • cupUnit pt ≠ s • cupUnit pt :=
  fun he => h ((smul_left_injective ℚ (cupProductOf_unit_ne_zero pt)) he)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma prime_piece_zero (X : Scheme) [IsLocallyNoetherian X]
    [IsIntegral X] [Subsingleton X] (r : ℚ) :
    cycleQuotient X (prime X r) ∈ chowPiece X (0 : ℤ) := by
  rw [chowPiece, if_pos (by omega)]
  refine ⟨prime X r, ?_, rfl⟩
  intro z _
  rw [Subsingleton.elim z (genericPoint X)]
  exact coheight_genericPoint X

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma diagonal_point :
    diagonal pt = cycleQuotient _ (prime (gagam_product pt pt).left (1 : ℚ)) := by
  unfold diagonal
  congr 1
  unfold a2_graphCorr prime
  congr 1
  exact Subsingleton.elim _ _

end CorrespondenceChecks
open CorrespondenceChecks

/-- Identity flat and proper maps preserve a nonzero actual Chow class.
Source: `ccm3_flatPullback_id`, `a1p_pushforward_id` and the quotient representative. -/
theorem flat_push_representative_example :
    flat pt pt (𝟙 pt) (cycleQuotient _ (prime pt.left (2 : ℚ))) =
      cycleQuotient _ (prime pt.left (2 : ℚ)) ∧
    push pt pt (𝟙 pt) (cycleQuotient _ (prime pt.left (2 : ℚ))) =
      cycleQuotient _ (prime pt.left (2 : ℚ)) := by
  constructor
  · unfold flat
    rw [representative_pointlike]
    congr 1
    exact ccm3_flatPullback_id _
  · unfold push
    rw [representative_pointlike]
    congr 1
    exact a1p_pushforward_id _

example : flat pt pt (𝟙 pt) (cycleQuotient _ (prime pt.left (2 : ℚ))) ≠ 0 := by
  rw [flat_push_representative_example.1]
  intro h
  have he := quotient_injective_pointlike pt.left (h.trans (map_zero _).symm)
  exact prime_nonzero _ _ (by norm_num) he

namespace CorrespondenceChecks

theorem flat_push_representative_falsification :
    push pt pt (𝟙 pt) (cycleQuotient _ (prime pt.left (2 : ℚ))) ≠
      cycleQuotient _ (prime pt.left (4 : ℚ)) := by
  rw [flat_push_representative_example.2]
  intro h
  have he := quotient_injective_pointlike pt.left h
  have hv := congrArg (fun c : AlgebraicCycle pt.left ℚ => c (genericPoint pt.left)) he
  norm_num [prime] at hv

end CorrespondenceChecks
open CorrespondenceChecks

/-- A correspondence with coefficient two acts nontrivially on the class three.
Source: the constructed pull-cup-integration action in degree zero. -/
theorem action_realization_example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      ((3 : ℚ) • cupUnit pt) = (6 : ℚ) • cupUnit pt := by
  rw [cohomAction_pointlike]
  norm_num

example : cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)) ∈
    chowPiece (gagam_product pt pt).left (0 : ℤ) := prime_piece_zero _ _

namespace CorrespondenceChecks

theorem action_realization_falsification :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      ((3 : ℚ) • cupUnit pt) ≠ (5 : ℚ) • cupUnit pt := by
  rw [action_realization_example]
  exact unit_scalars_ne _ _ (by norm_num)

end CorrespondenceChecks
open CorrespondenceChecks

/-- The actual diagonal acts as the identity on a nonzero class.
Source: the graph-cycle construction, evaluated on the point product. -/
theorem diagonal_identity_example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega) (diagonal pt)
      ((3 : ℚ) • cupUnit pt) = (3 : ℚ) • cupUnit pt := by
  rw [diagonal_point, cohomAction_pointlike, mul_one]

example : diagonal pt ∈ chowPiece (gagam_product pt pt).left (0 : ℤ) := by
  rw [diagonal_point]
  exact prime_piece_zero _ _

namespace CorrespondenceChecks

theorem diagonal_identity_falsification :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega) (diagonal pt)
      ((3 : ℚ) • cupUnit pt) ≠ (6 : ℚ) • cupUnit pt := by
  rw [diagonal_identity_example]
  exact unit_scalars_ne _ _ (by norm_num)

end CorrespondenceChecks
open CorrespondenceChecks

/-- The graph of the point identity realizes integration on the nonzero class three.
Source: the graph construction and the degree-zero adjoint integration equation. -/
theorem graph_compatibility_example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (a2_graphCorr (𝟙 pt))) ((3 : ℚ) • cupUnit pt) =
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((3 : ℚ) • cupUnit pt) := by
  change cohomAction pt pt 0 0 0 0 0 _ _ (diagonal pt) _ = _
  rw [diagonal_identity_example, gysin_adjoint_example]

example : cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
    (cycleQuotient _ (a2_graphCorr (𝟙 pt))) ((3 : ℚ) • cupUnit pt) ≠ 0 := by
  rw [graph_compatibility_example, gysin_adjoint_example]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

namespace CorrespondenceChecks

theorem graph_compatibility_falsification :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (a2_graphCorr (𝟙 pt))) ((3 : ℚ) • cupUnit pt) ≠
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((6 : ℚ) • cupUnit pt) := by
  rw [graph_compatibility_example, gysin_zero_coordinate, gysin_zero_coordinate]
  exact unit_scalars_ne _ _ (by norm_num)

end CorrespondenceChecks
open CorrespondenceChecks

/-- A non-identity correspondence preserves the actual degree-zero Hodge subgroup.
Source: upstream `hodgeClasses_zero_eq_top` and the constructed action. -/
theorem action_hodge_example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      ((3 : ℚ) • cupUnit pt) ∈ Hdg^0(pt; ℚ) := by
  rw [action_realization_example, spec_hodgeClasses_zero_eq_top pt]
  trivial

example : ((3 : ℚ) • cupUnit pt) ∈ Hdg^0(pt; ℚ) := by
  rw [spec_hodgeClasses_zero_eq_top pt]
  trivial

namespace CorrespondenceChecks

theorem action_hodge_falsification :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      ((3 : ℚ) • cupUnit pt) ≠ (3 : ℚ) • cupUnit pt := by
  rw [action_realization_example]
  exact unit_scalars_ne _ _ (by norm_num)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma constant_algebraic (r : ℚ) :
    (r • cupUnit pt) ∈ algebraicCycleClassSpan pt 0 := by
  have h : (cupUnit pt) ∈ algebraicCycleClassSpan pt 0 := by
    have hle : Submodule.span ℚ
        {cycleComponentSheafClass pt (genericPoint pt.left) (coheight_genericPoint pt.left)} ≤
        algebraicCycleClassSpan pt 0 := le_sSup ⟨_, _, rfl⟩
    have hm := hle (Submodule.mem_span_singleton_self _)
    rw [cycleComponentSheafClass_generic] at hm
    exact hm
  exact (algebraicCycleClassSpan pt 0).smul_mem r h

end CorrespondenceChecks
open CorrespondenceChecks

/-- Transfer evaluates on nonzero actual algebraic classes and an actual Chow correspondence.
Source: the prime cycle, its quotient realization and `algebraicCycleClassSpan`. -/
theorem algebraicity_transfer_example :
    (twistedAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (0 : ℤ) (4 : ℤ) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      (⟨(3 : ℚ) • cupUnit pt⟩ : TateEven pt 0 (4 : ℤ))).val ∈ algebraicCycleClassSpan pt 0 := by
  change cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
    (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
    ((3 : ℚ) • cupUnit pt) ∈ algebraicCycleClassSpan pt 0
  rw [action_realization_example]
  exact constant_algebraic 6

example : ((3 : ℚ) • cupUnit pt) ∈ algebraicCycleClassSpan pt 0 := constant_algebraic 3

namespace CorrespondenceChecks

theorem algebraicity_transfer_falsification :
    (twistedAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (0 : ℤ) (4 : ℤ) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      (⟨(3 : ℚ) • cupUnit pt⟩ : TateEven pt 0 (4 : ℤ))).val ≠ 0 := by
  change cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
    (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
    ((3 : ℚ) • cupUnit pt) ≠ 0
  rw [action_realization_example]
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

/-- The pullback of an ideal sheaf along an isomorphism is its pushforward along the inverse. -/
theorem checkIso_comap_hom_eq_map_inv {X Z : Scheme} (e : X ≅ Z) (I : Z.IdealSheafData) :
    I.comap e.hom = I.map e.inv := by
  have hcomap (J : X.IdealSheafData) : (J.comap e.inv).comap e.hom = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]
  have hcomap' (J : Z.IdealSheafData) : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  apply le_antisymm
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, hcomap']
  · have h : ((I.map e.inv).comap e.inv).comap e.hom ≤ I.comap e.hom :=
      Scheme.IdealSheafData.comap_mono e.hom
        (Scheme.IdealSheafData.comap_map_le (f := e.inv) (I := I))
    rwa [hcomap] at h

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

/-- The inverse ideal of a prime component along an isomorphism. -/
theorem checkIso_inverseIdeal_iso {X Z : Scheme} (e : X ≅ Z) (x : Z) :
    ccm3_inverseIdeal e.hom x = ccm3_primeIdeal X (e.inv x) := by
  rw [ccm3_inverseIdeal, ccm3_primeIdeal, ccm3_primeIdeal, checkIso_comap_hom_eq_map_inv,
    Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext1
  simp only [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_mk]
  rw [closure_image_closure e.inv.continuous, Set.image_singleton]

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

theorem checkIso_vanishingIdeal_subscheme_isReduced (X : Scheme)
    (Z : TopologicalSpace.Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let : ∀ U : (Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.openCover.I₀,
      IsReduced ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.openCover.X U) :=
    fun U ↦ by
      change X.affineOpens at U
      let : _root_.IsReduced
          ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.X U) := by
        change _root_.IsReduced (Γ(X, U) ⧸
          (Scheme.IdealSheafData.vanishingIdeal Z).ideal U)
        rw [← Ideal.isRadical_iff_quotient_reduced]
        rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _
      change IsReduced
        (Spec ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.X U))
      infer_instance
  exact IsReduced.of_openCover _
    (Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.openCover

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

/-- When the inverse ideal is the prime ideal of `z`, the flat pullback is `z` with
coefficient one. -/
theorem checkIso_flatPullbackPrime_of_inverseIdeal {X Z : Scheme} [DecidableEq X]
    (f : X ⟶ Z) (x : Z) (z : X) (h : ccm3_inverseIdeal f x = ccm3_primeIdeal X z) :
    ccm3_flatPullbackPrime f x = Function.locallyFinsuppWithin.single z (1 : ℚ) := by
  let I := ccm3_inverseIdeal f x
  have hs : (I.support : Set X) = closure ({z} : Set X) := by
    simp only [I, h, ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hz : z ∈ (I.support : Set X) := hs ▸ subset_closure (Set.mem_singleton z)
  let w₀ : I.subscheme := ⟨z, hz⟩
  have hgen (w : I.subscheme) : w₀ ⤳ w := by
    have hw : z ⤳ w.1 := by
      rw [specializes_iff_mem_closure, ← hs]
      exact w.2
    exact (Topology.IsInducing.subtypeVal (t := (I.support : Set X))).specializes_iff.mp hw
  have hclosure : closure ({w₀} : Set I.subscheme) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ specializes_iff_mem_closure.mp (hgen w)
  have hcomp (w : I.subscheme) :
      closure ({w} : Set I.subscheme) ∈ irreducibleComponents I.subscheme ↔ w = w₀ := by
    constructor
    · intro hw
      have hle := hw.2 (isIrreducible_singleton (x := w₀)).closure
        (show closure ({w} : Set I.subscheme) ⊆ closure ({w₀} : Set I.subscheme) by
          rw [hclosure]; exact Set.subset_univ _)
      have hw₀ : w ⤳ w₀ := specializes_iff_mem_closure.mpr
        (hle (subset_closure (Set.mem_singleton w₀)))
      exact (hw₀.antisymm (hgen w)).eq
    · rintro rfl
      exact ⟨isIrreducible_singleton.closure, fun T _ _ ↦ by
        rw [hclosure]; exact Set.subset_univ _⟩
  let : IsReduced I.subscheme := by
    change IsReduced (ccm3_inverseIdeal f x).subscheme
    rw [h]
    exact checkIso_vanishingIdeal_subscheme_isReduced X _
  have hlen : ccm3_genericLength f x w₀ = 1 := by
    have hfield : IsField (I.subscheme.presheaf.stalk w₀) :=
      isField_stalk_of_closure_mem_irreducibleComponents I.subscheme w₀ ((hcomp w₀).2 rfl)
    let : Field (I.subscheme.presheaf.stalk w₀) := hfield.toField
    unfold ccm3_genericLength
    exact Module.length_eq_one _ _
  classical
  rw [ccm3_flatPullbackPrime]
  rw [finsum_eq_single _ w₀ (fun w hw ↦ by rw [if_neg (fun hc ↦ hw ((hcomp w).1 hc))])]
  rw [if_pos ((hcomp w₀).2 rfl), hlen]
  apply Function.locallyFinsuppWithin.ext
  intro u
  have hι : (ccm3_inverseIdeal f x).subschemeι w₀ = z := rfl
  simp only [Function.locallyFinsuppWithin.single_apply]
  by_cases hu : u = z
  · rw [if_pos (hu.trans hι.symm), if_pos hu]
    simp
  · rw [if_neg (fun h' ↦ hu (h'.trans hι)), if_neg hu]

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma terminal_left_iso {X Y : Over (Spec ↧ℂ)}
    (hX : Limits.IsTerminal X) (hY : Limits.IsTerminal Y) (f : X ⟶ Y) : IsIso f.left := by
  haveI : IsIso f := Limits.isIso_of_isTerminal hX hY f
  exact inferInstanceAs (IsIso ((Over.forget (Spec ↧ℂ)).map f))

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

instance : Subsingleton (gagam_product (gagam_product pt pt) pt).left := by
  let f : gagam_product (gagam_product pt pt) pt ⟶ gagam_product pt pt :=
    CartesianMonoidalCategory.fst _ _
  haveI : IsIso f.left := terminal_left_iso cube_terminal square_terminal f
  exact f.left.homeomorph.subsingleton

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma flat_prime_one {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [IsIntegral Y.left]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Y.left]
    [Subsingleton X.left] [Subsingleton Y.left] (f : X ⟶ Y) [IsIso f.left] :
    flat X Y f (cycleQuotient _ (prime Y.left (1 : ℚ))) =
      cycleQuotient _ (prime X.left (1 : ℚ)) := by
  letI : DecidableEq X.left := Classical.typeDecidableEq X.left
  letI : DecidableEq Y.left := Classical.typeDecidableEq Y.left
  unfold flat
  rw [representative_pointlike]
  unfold prime
  rw [a3i_flatPullback_single]
  have hi : ccm3_inverseIdeal f.left (genericPoint Y.left) =
      ccm3_primeIdeal X.left ((asIso f.left).inv (genericPoint Y.left)) :=
    checkIso_inverseIdeal_iso (asIso f.left) (genericPoint Y.left)
  rw [checkIso_flatPullbackPrime_of_inverseIdeal f.left _ _ hi]
  congr 1
  ext z
  have h₁ : z = (asIso f.left).inv (genericPoint Y.left) := Subsingleton.elim _ _
  have h₂ : z = genericPoint X.left := Subsingleton.elim _ _
  simp only [Function.locallyFinsuppWithin.single_apply, if_pos h₁, if_pos h₂]

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma push_prime_one {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [IsIntegral Y.left]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Y.left]
    [Subsingleton X.left] [Subsingleton Y.left] (f : X ⟶ Y) [IsIso f.left] :
    push X Y f (cycleQuotient _ (prime X.left (1 : ℚ))) =
      cycleQuotient _ (prime Y.left (1 : ℚ)) := by
  letI : DecidableEq X.left := Classical.typeDecidableEq X.left
  letI : DecidableEq Y.left := Classical.typeDecidableEq Y.left
  unfold push
  rw [representative_pointlike]
  unfold prime
  rw [a1p_pushforward_single, a3m_degree_closedImmersion]
  norm_num only [Nat.cast_one, mul_one]
  congr 1
  ext z
  have h₁ : z = f.left (genericPoint X.left) := Subsingleton.elim _ _
  have h₂ : z = genericPoint Y.left := Subsingleton.elim _ _
  simp only [Function.locallyFinsuppWithin.single_apply, if_pos h₁, if_pos h₂]

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def point12 : gagam_product (gagam_product pt pt) pt ⟶ gagam_product pt pt :=
  CartesianMonoidalCategory.fst _ _

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def point23 : gagam_product (gagam_product pt pt) pt ⟶ gagam_product pt pt :=
  a2_p23 pt pt pt

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

def point13 : gagam_product (gagam_product pt pt) pt ⟶ gagam_product pt pt :=
  a2_p13 pt pt pt

end CorrespondenceChecks
open CorrespondenceChecks

/-- Compose two actual diagonal Chow classes through the triple product.
Source: the triple-product construction and isomorphism pullback of prime cycles. -/
theorem composition_laws_example :
    compose pt pt pt (diagonal pt) (diagonal pt) = diagonal pt := by
  haveI : IsIso point12.left := terminal_left_iso cube_terminal square_terminal point12
  haveI : IsIso point23.left := terminal_left_iso cube_terminal square_terminal point23
  haveI : IsIso point13.left := terminal_left_iso cube_terminal square_terminal point13
  rw [diagonal_point]
  change push _ _ point13 (a3i_chowMul _
    (flat _ _ point12 (cycleQuotient _ (prime _ (1 : ℚ))))
    (flat _ _ point23 (cycleQuotient _ (prime _ (1 : ℚ))))) = _
  rw [flat_prime_one, flat_prime_one]
  have hm := a3i_chowMul_fundamental_left (gagam_product (gagam_product pt pt) pt)
    (cycleQuotient _ (prime (gagam_product (gagam_product pt pt) pt).left (1 : ℚ)))
  change a3i_chowMul _ (cycleQuotient _ (prime _ (1 : ℚ))) _ = _ at hm
  rw [hm]
  exact push_prime_one point13

example : compose pt pt pt (diagonal pt) (diagonal pt) ≠ 0 := by
  rw [composition_laws_example, diagonal_point]
  intro h
  have he := quotient_injective_pointlike (gagam_product pt pt).left
    (h.trans (map_zero _).symm)
  exact prime_nonzero _ _ (by norm_num) he

namespace CorrespondenceChecks

theorem composition_laws_falsification :
    compose pt pt pt (diagonal pt) (diagonal pt) ≠ diagonal pt + diagonal pt := by
  rw [composition_laws_example, diagonal_point, ← map_add]
  intro h
  have he := quotient_injective_pointlike (gagam_product pt pt).left h
  have hv := congrArg (fun c : AlgebraicCycle (gagam_product pt pt).left ℚ =>
    c (genericPoint (gagam_product pt pt).left)) he
  norm_num [prime] at hv

end CorrespondenceChecks
open CorrespondenceChecks

example : pairing pt 0 0 0 rfl ((2 : ℚ) • cupUnit pt) ((3 : ℚ) • cupUnit pt) = (6 : ℚ) := by
  rw [pairing_zero_coordinate]
  norm_num

example : ∃ Γ : Correspondence pt pt 0 (0 : ℤ), Γ.1 ≠ 0 := by
  refine ⟨⟨cycleQuotient _ (prime _ (1 : ℚ)), ?_⟩, ?_⟩
  · exact prime_piece_zero _ _
  · intro h
    have he := quotient_injective_pointlike (gagam_product pt pt).left
      (h.trans (map_zero _).symm)
    exact prime_nonzero _ _ (by norm_num) he

namespace CorrespondenceChecks

theorem correspondence_negative_codimension_falsification :
    ¬ ∃ Γ : Correspondence pt pt 0 (-1 : ℤ), Γ.1 ≠ 0 := by
  rintro ⟨Γ, hΓ⟩
  apply hΓ
  have hm := Γ.2
  change Γ.1 ∈ chowPiece (gagam_product pt pt).left (-1 : ℤ) at hm
  rw [chowPiece, if_neg (by omega), AddSubgroup.mem_bot] at hm
  exact hm

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

theorem correspondence_positive_degree_falsification :
    cycleQuotient (gagam_product pt pt).left (prime _ (1 : ℚ)) ∉
      chowPiece (gagam_product pt pt).left (1 : ℤ) := by
  intro hm
  rw [chowPiece, if_pos (by omega)] at hm
  obtain ⟨c, hc, he⟩ := hm
  have hz : c = 0 := by
    ext z
    by_contra hn
    have hh := hc z hn
    rw [Subsingleton.elim z (genericPoint (gagam_product pt pt).left),
      coheight_genericPoint] at hh
    norm_num at hh
  rw [hz, map_zero] at he
  exact prime_nonzero _ _ (by norm_num)
    ((quotient_injective_pointlike (gagam_product pt pt).left
      (he.symm.trans (map_zero _).symm)))

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

lemma chowAction_diagonal_point :
    chowAction pt pt (diagonal pt) (cycleQuotient _ (prime pt.left (1 : ℚ))) =
      cycleQuotient _ (prime pt.left (1 : ℚ)) := by
  haveI : IsIso pointFst.left := terminal_left_iso square_terminal pt_terminal pointFst
  haveI : IsIso pointSnd.left := terminal_left_iso square_terminal pt_terminal pointSnd
  rw [diagonal_point]
  change push _ _ pointSnd (a3i_chowMul _
    (flat _ _ pointFst (cycleQuotient _ (prime _ (1 : ℚ))))
    (cycleQuotient _ (prime _ (1 : ℚ)))) = _
  rw [flat_prime_one]
  have hm := a3i_chowMul_fundamental_left (gagam_product pt pt)
    (cycleQuotient _ (prime (gagam_product pt pt).left (1 : ℚ)))
  change a3i_chowMul _ (cycleQuotient _ (prime _ (1 : ℚ))) _ = _ at hm
  rw [hm]
  exact push_prime_one pointSnd

end CorrespondenceChecks
open CorrespondenceChecks

example : realize pt 0
    (chowAction pt pt (diagonal pt) (cycleQuotient _ (prime pt.left (1 : ℚ)))) =
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega) (diagonal pt)
      (realize pt 0 (cycleQuotient _ (prime pt.left (1 : ℚ)))) := by
  rw [chowAction_diagonal_point, realize_pointlike, diagonal_point, cohomAction_pointlike,
    mul_one]

/-- A curve projection has correspondence degree minus one and lowers the Tate index.
Source: Fulton, Intersection Theory, second edition, §16.1; Scholl, Classical motives, §1. -/
theorem curve_projection_twist_example (C : Over (Spec ↧ℂ))
    [IsIntegral C.left] [Smooth C.hom] [IsProjective C.hom]
    (_hC : TopologicalSpace.dim C.left = 1) (t : ℤ) (a : HQ C 2) :
    let f : C ⟶ pt := Over.homMk C.hom
    (twistedAction C pt 1 0 1 0 0 (by omega) (by omega) (-1 : ℤ) t (by omega)
      (cycleQuotient _ (a2_graphCorr f)) (⟨a⟩ : TateEven C 1 t) :
        TateEven pt 0 (t - 1)).val =
      cohomAction C pt 1 0 1 0 0 (by omega) (by omega)
        (cycleQuotient _ (a2_graphCorr f)) a := by
  rfl

example (C : Over (Spec ↧ℂ)) [IsIntegral C.left] [Smooth C.hom]
    [IsProjective C.hom] (hC : TopologicalSpace.dim C.left = 1) (a : HQ C 2) :
    let f : C ⟶ pt := Over.homMk C.hom
    (twistedAction C pt 1 0 1 0 0 (by omega) (by omega) (-1 : ℤ) (3 : ℤ) (by omega)
      (cycleQuotient _ (a2_graphCorr f)) ⟨a⟩ : TateEven pt 0 (2 : ℤ)).val =
      cohomAction C pt 1 0 1 0 0 (by omega) (by omega)
        (cycleQuotient _ (a2_graphCorr f)) a := curve_projection_twist_example C hC 3 a

namespace CorrespondenceChecks

theorem curve_projection_wrong_index_falsification (t : ℤ) :
    ¬ ((0 : ℤ) = (1 : ℤ) + (-1 : ℤ) ∧ t + (-1 : ℤ) = t) := by omega

end CorrespondenceChecks
open CorrespondenceChecks

/-- Grading distinguishes the nonzero degree-zero output from a positive-codimension class.
Source: the actual component cycle class at the generic point of Spec ℂ. -/
theorem action_hodge_grading_example :
    ccm3_cycleClass pt 1 (prime pt.left (6 : ℚ)) = 0 := by
  classical
  unfold ccm3_cycleClass
  apply finsum_eq_zero_of_forall_eq_zero
  intro z
  have hz := z.property
  rw [Subsingleton.elim z.val (genericPoint pt.left), coheight_genericPoint] at hz
  norm_num at hz

example : ccm3_cycleClass pt 1 (prime pt.left (6 : ℚ)) = 0 :=
  action_hodge_grading_example

namespace CorrespondenceChecks

theorem action_hodge_grading_falsification :
    ccm3_cycleClass pt 0 (prime pt.left (6 : ℚ)) ≠ 0 ∧
      ccm3_cycleClass pt 1 (prime pt.left (6 : ℚ)) = 0 := by
  constructor
  · have h := realize_pointlike pt (6 : ℚ)
    rw [realize, representative_pointlike] at h
    rw [h]
    exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt)
  · exact action_hodge_grading_example

end CorrespondenceChecks
open CorrespondenceChecks

namespace CorrespondenceChecks

theorem algebraicity_transfer_grading_falsification :
    ¬ ∃ a : chowPiece pt.left (1 : ℤ),
      realize pt 0 a.val = (6 : ℚ) • cupUnit pt := by
  rintro ⟨a, ha⟩
  have hz : a.val = 0 := by
    have hm : a.val ∈ (a3i_codimCycles pt.left ℚ 1).map (cycleQuotient pt.left) := a.property
    obtain ⟨c, hc, he⟩ := AddSubgroup.mem_map.mp hm
    have hc0 : c = 0 := by
      ext z
      by_contra hn
      have hh := hc z hn
      rw [Subsingleton.elim z (genericPoint pt.left), coheight_genericPoint] at hh
      norm_num at hh
    rw [← he, hc0, map_zero]
  have hr : realize pt 0 (0 : a3i_ChowTotal pt.left) = 0 := by
    have h := realize_pointlike pt (0 : ℚ)
    simpa only [prime, Function.locallyFinsuppWithin.single_zero, map_zero, zero_smul] using h
  rw [hz, hr] at ha
  exact smul_ne_zero (by norm_num) (cupProductOf_unit_ne_zero pt) ha.symm

end CorrespondenceChecks
open CorrespondenceChecks

/-- Identity integration evaluated on every rational scalar of the unit.
Source: the selected adjoint equation and the degree-zero cup coordinate. -/
theorem gysin_point_scalar_example (r : ℚ) :
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) (r • cupUnit pt) = r • cupUnit pt :=
  gysin_zero_coordinate _ r

example : gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((2 : ℚ) • cupUnit pt) =
    (2 : ℚ) • cupUnit pt := gysin_point_scalar_example 2

#print axioms trace_normalization_example
#print axioms gysin_adjoint_example
#print axioms realize_representative_example
#print axioms flat_push_representative_example
#print axioms action_realization_example
#print axioms diagonal_identity_example
#print axioms composition_laws_example
#print axioms graph_compatibility_example
#print axioms action_hodge_example
#print axioms algebraicity_transfer_example

end HodgeLean.Foundations.Motives
