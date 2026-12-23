module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsChecksDefs

noncomputable section
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- Evaluate a retained factor character on its integral period marking.
Source: `saturatedFactorH1_apply`. -/
public theorem curveFactor_h1_eval_mark_aux {G : Type} [Group G] [Fintype G] {n : ℕ}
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
          (P.operator C) (P.operator_sq C) (P.operator_preserves C) l) x := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  exact saturatedFactorH1_apply (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
    P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) P.intersection P.intersection_spec)
    (P.operator C) (P.operator_sq C) (P.operator_preserves C) x l

namespace RelativePrymPeriodsH1Proofs

set_option maxHeartbeats 400000 in
/-- Evaluate a retained factor character on a lattice vector of an arbitrary geometric Prym
family whose exported marking agrees with the saturated factor marking.
Source: `curveFactor_h1_eval_mark_aux` and `GeometricPrymFamily.fiber_eq`. -/
public theorem family_h1_of_mark {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) (k : D.S)
    {S : Type*} [AddCommGroup S]
    (sel : S ≃+ b2_abelianLattice (D.toPrymFamily.fiber k).X)
    (e : S ≃+ (D.factor k).lattice (D.cover k))
    (h : letI : Module.Finite ℤ (b3_periodLattice ℂ (D.cover k).C) :=
        b3_periodLattice_finite (Module.finrank_self ℂ)
      letI : Module.Free ℤ (b3_periodLattice ℂ (D.cover k).C) := b3_periodLattice_free
      ∀ l, sel l =
        saturatedFactorMark (b4_groupEnd ℂ (D.factor k).coefficient) (D.factor k).denominator
          (D.factor k).projector_sq (D.factor k).denominator_ne_zero
          (b3_periodF ℂ (D.cover k).C) (b3_isWeightOne (Module.finrank_self ℂ))
          (b4_groupEnd_periodF (D.cover k).holomorphic_action (D.factor k).coefficient)
          (D.factor k).intersection
          (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) (D.factor k).intersection
            (D.factor k).intersection_spec)
          ((D.factor k).operator (D.cover k)) ((D.factor k).operator_sq (D.cover k))
          ((D.factor k).operator_preserves (D.cover k)) (e l))
    (x : HQ ((D.factor k).fiber (D.cover k)).X 1) (l : S) :
    (D.factor k).h1 (D.cover k) x (e l) =
      b63g4_periodEval ((D.factor k).fiber (D.cover k)).X (sel l) x :=
  (curveFactor_h1_eval_mark_aux (D.cover k) (D.factor k) x (e l)).trans
    (congrArg (fun v ↦ b63g4_periodEval ((D.factor k).fiber (D.cover k)).X v x) (h l).symm)

end RelativePrymPeriodsH1Proofs

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Prym" =>
  (fun k : PrintedCoverIndex ↦ CurveFactorData.fiber (Cover k) (Factor k))
local notation "periodMap" =>
  (fun k : PrintedCoverIndex ↦ b63g4_periodEval (g32t_Sixfold.X (Prym k)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Evaluate the selected period in the retained factor's character coordinates.
Source: `selectedFactorPeriodsOfAmbient_mark` and `saturatedFactorH1_apply`. -/
public theorem selectedFactorPeriodsOfAmbient_h1_aux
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
  (selectedFactorPeriodsOfAmbient_mark_aux s r hmem L a ambient ha b hb).imp fun e h ↦
    ⟨h.1, fun x l ↦ RelativePrymPeriodsH1Proofs.family_h1_of_mark markedPrintedGeometricPrymFamily
      (s ⟨_, hmem b hb⟩) (selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb) e h.2 x l⟩

end HodgeLean.Foundations.Program.G34Native
