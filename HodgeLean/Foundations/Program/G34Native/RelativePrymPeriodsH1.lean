module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsChecks
public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsH1Proofs

/-! These implications from the retained factor data and the supplied marking describe pointwise evaluation.
-/

noncomputable section
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Prym" =>
  (fun k : PrintedCoverIndex ↦ CurveFactorData.fiber (Cover k) (Factor k))
local notation "periodMap" =>
  (fun k : PrintedCoverIndex ↦ b63g4_periodEval (g32t_Sixfold.X (Prym k)))
set_option maxHeartbeats 400000 in
/-- Evaluate a retained factor character on its integral period marking.
Source: `saturatedFactorH1_apply`. -/
public theorem curveFactor_h1_eval_mark {G : Type} [Group G] [Fintype G] {n : ℕ}
    (C : GaloisCurveCover G n) (P : CurveFactorData C)
    (x : HQ (P.fiber C).X 1) (l : P.lattice C) :
    letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
      b3_periodLattice_finite (Module.finrank_self ℂ)
    letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
    P.h1 C x l =
      b63g4_periodEval (P.fiber C).X
        (saturatedFactorMark (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
          P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
          (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
          (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) P.intersection P.intersection_spec)
          (P.operator C) (P.operator_sq C) (P.operator_preserves C) l) x :=
  curveFactor_h1_eval_mark_aux C P x l

example := @curveFactor_h1_eval_mark

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Evaluate the selected period in the retained factor's character coordinates.
Source: `selectedFactorPeriodsOfAmbient_mark` and `saturatedFactorH1_apply`. -/
public theorem selectedFactorPeriodsOfAmbient_h1
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
        (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
    let k := s ⟨_, hmem b hb⟩
    ∃ e : b63l_saturation (LinearMap.range (a b)) ≃+ (Factor k).lattice (Cover k),
      (∀ l, (e l : b3_periodLattice ℂ (Cover k).C) = ambient b hb (l : L.fiber b)) ∧
      ∀ (x : HQ (Prym k).X 1) l, (Factor k).h1 (Cover k) x (e l) =
        periodMap k
          (selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb l) x :=
  selectedFactorPeriodsOfAmbient_h1_aux s r hmem L a ambient ha b hb

example := @selectedFactorPeriodsOfAmbient_h1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Evaluate a preceding lattice marking composed with the selected factor periods.
Source: `AddEquiv.trans_apply` and the lattice marking in `marked_relative_prym_lattice_aux`. -/
@[simp] public theorem selectedFactorPeriodsOfAmbient_trans_apply
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
        (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re)
    {M : Type*} [AddCommGroup M]
    (e : M ≃+ b63l_saturation (LinearMap.range (a b))) (x : M) :
    (e.trans (selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb)) x =
      selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb (e x) :=
  selectedFactorPeriodsOfAmbient_trans_apply_aux s r hmem L a ambient ha b hb e x

example := @selectedFactorPeriodsOfAmbient_trans_apply

#print axioms selectedFactorPeriodsOfAmbient_mark
#print axioms curveFactor_h1_eval_mark
#print axioms selectedFactorPeriodsOfAmbient_h1_aux
#print axioms selectedFactorPeriodsOfAmbient_h1
#print axioms selectedFactorPeriodsOfAmbient_trans_apply

end HodgeLean.Foundations.Program.G34Native
