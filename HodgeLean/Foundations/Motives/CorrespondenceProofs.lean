module

public import HodgeLean.Foundations.Motives.CorrespondenceCompositionCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceTopSpan
public import HodgeLean.Foundations.Motives.CorrespondenceActionLinear
public import HodgeLean.Foundations.Motives.CorrespondenceComponentAction
public import HodgeLean.Foundations.Motives.CorrespondenceChowAssociativity
public import HodgeLean.Foundations.Motives.CorrespondenceChowComposition
public import HodgeLean.Foundations.Motives.CorrespondenceGraphCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceHodgeCurve
public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs
public import HodgeLean.Foundations.Motives.CorrespondenceCompositionGrading
public import HodgeLean.Foundations.Motives.CorrespondenceDefs
public import HodgeLean.Foundations.Motives.CorrespondenceTrace
public import HodgeLean.Foundations.Motives.CorrespondenceDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceRationalRealization
public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles
public import HodgeLean.Foundations.Motives.CorrespondenceGraphGrading
public import HodgeLean.Foundations.Motives.CorrespondenceGraphAction
public import HodgeLean.Foundations.Motives.CorrespondenceTransposeAction
public import HodgeLean.Foundations.Motives.CorrespondenceDescent
public import HodgeLean.Foundations.Motives.CorrespondenceDimensions
public import HodgeLean.Foundations.Motives.CorrespondenceFoundationProofs
public import HodgeLean.Foundations.Motives.CorrespondenceChecks

@[expose] public section

/-! # Correspondence obligations
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

namespace CorrespondenceProofs

abbrev pt : Over (Spec ↧ℂ) := Over.mk (𝟙 (Spec ↧ℂ))

end CorrespondenceProofs
open CorrespondenceProofs

namespace CorrespondenceProofs

def prime (X : Scheme) [IrreducibleSpace X] (r : ℚ) : AlgebraicCycle X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single (genericPoint X) r

end CorrespondenceProofs
open CorrespondenceProofs

/-- The selected trace is the unique functional normalized on every point class.
Source: Fulton, Intersection Theory, second edition, §19.1; Hatcher, Algebraic Topology, §3.3. -/
theorem trace_normalization_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (hX : TopologicalSpace.dim X.left = n) :
    (∀ (z : X.left) (hz : Order.coheight z = n),
      trace X n (cycleComponentSheafClass X z hz) = (1 : ℚ)) ∧
    ∀ t : HQ X (2 * n) →ₗ[ℚ] ℚ,
      (∀ (z : X.left) (hz : Order.coheight z = n),
        t (cycleComponentSheafClass X z hz) = (1 : ℚ)) → t = trace X n := by
  exact ⟨trace_point_normalization X n hX, eq_trace_of_point_normalization X n hX⟩

example :
    trace pt 0 ((2 : ℚ) • (cupUnit pt)) = (2 : ℚ) := by
  classical
  exact trace_normalization_example

/-- The adjoint equation has a unique solution, and those solutions form a linear map.
Source: Fulton, Intersection Theory, second edition, §19.1; Scholl, Classical motives, §1. -/
theorem gysin_adjoint_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y) (p q : ℕ)
    (hq : q ≤ nY) (hd : p + nY = q + nX) :
    (∃ L : HQ X (2 * p) →ₗ[ℚ] HQ Y (2 * q),
      ∀ a, L a = gysin f nX nY p q hq hd a) ∧
    ∀ a : HQ X (2 * p), ∀ b : HQ Y (2 * q),
      (∀ c : HQ Y (2 * (nY - q)),
        trace Y nY ((cupProductOf Y).cup (by omega) b c) =
          trace X nX ((cupProductOf X).cup (by omega) a
            (homPullback f (2 * (nY - q)) c))) ↔ b = gysin f nX nY p q hq hd a := by
  classical
  let l (a : HQ X (2 * p)) : HQ Y (2 * (nY - q)) →ₗ[ℚ] ℚ :=
    (trace X nX).comp (((cupProductOf X).cup (by omega) a).comp
      (homPullback f (2 * (nY - q))))
  have hex (a : HQ X (2 * p)) : ∃! b : HQ Y (2 * q),
      ∀ c : HQ Y (2 * (nY - q)),
        pairing Y nY q (nY - q) (by omega) b c =
          pairing X nX p (nY - q) (by omega) a
            (homPullback f (2 * (nY - q)) c) :=
    perfect_complementary_pairing_aux Y nY q (nY - q) hY (by omega) (l a)
  have hsol (a : HQ X (2 * p)) :
      ∀ c : HQ Y (2 * (nY - q)),
        pairing Y nY q (nY - q) (by omega) (gysin f nX nY p q hq hd a) c =
          pairing X nX p (nY - q) (by omega) a
            (homPullback f (2 * (nY - q)) c) :=
    Classical.epsilon_spec (hex a).exists
  have hunique (a : HQ X (2 * p)) (b : HQ Y (2 * q))
      (hb : ∀ c : HQ Y (2 * (nY - q)),
        pairing Y nY q (nY - q) (by omega) b c =
          pairing X nX p (nY - q) (by omega) a
            (homPullback f (2 * (nY - q)) c)) :
      b = gysin f nX nY p q hq hd a :=
    (hex a).unique hb (hsol a)
  constructor
  · refine ⟨{ toFun := gysin f nX nY p q hq hd
              map_add' := ?_
              map_smul' := ?_ }, fun _ => rfl⟩
    · intro a b
      symm
      apply hunique
      intro c
      have ha := hsol a c
      have hb := hsol b c
      unfold pairing at ha hb ⊢
      simp only [map_add, LinearMap.add_apply, map_add] at ⊢
      exact congrArg₂ (· + ·) ha hb
    · intro r a
      symm
      apply hunique
      intro c
      have ha := hsol a c
      unfold pairing at ha ⊢
      simp only [map_smul, LinearMap.smul_apply, map_smul]
      exact congrArg (r • ·) ha
  · intro a b
    constructor
    · exact hunique a b
    · intro h
      subst b
      exact hsol a

example :
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((3 : ℚ) • (cupUnit pt)) =
      (3 : ℚ) • (cupUnit pt) := by
  classical
  exact gysin_adjoint_example


example :
    realize pt 0 (cycleQuotient _ (prime pt.left (2 : ℚ))) = (2 : ℚ) • (cupUnit pt) := by
  classical
  exact realize_representative_example

/-- Flat pullback and proper pushforward descend through the total rational quotient.
Source: Fulton, Intersection Theory, second edition, Theorem 1.4 and §1.7. -/
theorem flat_push_representative_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : X ⟶ Y) [IsProper f.left]
    (a : AlgebraicCycle X.left ℚ) (b : AlgebraicCycle Y.left ℚ) :
    (Flat f.left → flat X Y f (cycleQuotient Y.left b) =
      cycleQuotient X.left (ccm3_flatPullback f.left b)) ∧
    push X Y f (cycleQuotient X.left a) =
      cycleQuotient Y.left (a1p_pushforward f.left a) := by
  constructor
  · intro hf
    letI := hf
    exact flat_cycleQuotient f b
  · exact push_cycleQuotient f a

example :
    flat pt pt (𝟙 pt) (cycleQuotient _ (prime pt.left (2 : ℚ))) =
      cycleQuotient _ (prime pt.left (2 : ℚ)) ∧
    push pt pt (𝟙 pt) (cycleQuotient _ (prime pt.left (2 : ℚ))) =
      cycleQuotient _ (prime pt.left (2 : ℚ)) := by
  classical
  exact flat_push_representative_example

namespace CorrespondenceProofs

theorem gysin_zero_from_pairing {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX) :
    gysin f nX nY p q hq hd 0 = 0 := by
  classical
  have hzero : ∀ c : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega) 0 c = (0 : ℚ) := by
    intro c
    simp only [pairing, map_zero, LinearMap.zero_apply]
  have hselected : ∀ c : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega) (gysin f nX nY p q hq hd 0) c = 0 := by
    have hex : ∃ b : HQ Y (2 * q), ∀ c : HQ Y (2 * (nY - q)),
        pairing Y nY q (nY - q) (by omega) b c =
          pairing X nX p (nY - q) (by omega) 0
            (homPullback f (2 * (nY - q)) c) := by
      refine ⟨0, fun c => ?_⟩
      rw [hzero]
      simp only [pairing, map_zero, LinearMap.zero_apply]
    have hs := Classical.epsilon_spec hex
    change ∀ c : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega) (gysin f nX nY p q hq hd 0) c =
        pairing X nX p (nY - q) (by omega) 0
          (homPullback f (2 * (nY - q)) c) at hs
    intro c
    exact (hs c).trans (by simp only [pairing, map_zero, LinearMap.zero_apply])
  exact (perfect_complementary_pairing_aux Y nY q (nY - q) hY (by omega)
    (0 : HQ Y (2 * (nY - q)) →ₗ[ℚ] ℚ)).unique hselected hzero

end CorrespondenceProofs
open CorrespondenceProofs

/-- Chow action has the specified degree and realizes pull-cup-integration.
Source: Fulton, Intersection Theory, second edition, §§16.1, 19.1. -/
theorem action_realization_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (hΓ : Γ ∈ chowPiece (gagam_product X Y).left (c : ℤ))
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    chowAction X Y Γ a ∈ chowPiece Y.left (q : ℤ) ∧
    realize Y q (chowAction X Y Γ a) =
      cohomAction X Y nX nY p q c hq hd Γ (realize X p a) := by
  let f1 : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let f2 : gagam_product X Y ⟶ Y := CartesianMonoidalCategory.snd X Y
  letI : Flat f1.left := by
    change Flat (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  letI : IsProper f1.left := by
    change IsProper (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  letI : IsProper f2.left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  have hprod := correspondence_product_dimension X Y nX nY hX hY
  by_cases hp : p ≤ nX
  · have hflat := flat_pullback_realization_aux (gagam_product X Y) X
      (nX + nY) nX p hprod hX (by omega) hp
      f1 a ha
    have hmul := chow_multiplication_realization_aux (gagam_product X Y)
      (nX + nY) p c hprod (by omega)
      (flat (gagam_product X Y) X f1 a)
      Γ hflat.1 hΓ
    have hpush := proper_pushforward_gysin_aux (gagam_product X Y) Y
      (nX + nY) nY (p + c) q hprod hY (by omega) hq (by omega)
      f2
      (a3i_chowMul (gagam_product X Y).left
        (flat (gagam_product X Y) X f1 a) Γ) hmul.1
    constructor
    · exact hpush.1
    · change realize Y q (push (gagam_product X Y) Y
        f2 _) = _
      rw [hpush.2, hmul.2, hflat.2]
      rfl
  · have ha0 := chowPiece_eq_zero_above_dimension X nX p hX (by omega) a ha
    subst a
    have hflatCycle0 : ccm3_flatPullback
        f1.left (0 : AlgebraicCycle X.left ℚ) = 0 := by
      have h := ccm3_flatPullback_add (X := gagam_product X Y) (Z := X)
        f1
        (0 : AlgebraicCycle X.left ℚ) 0
      rw [add_zero] at h
      exact left_eq_add.mp h
    have hflat0 : flat (gagam_product X Y) X
        f1 0 = 0 := by
      have h := (flat_push_representative_aux (gagam_product X Y) X
        f1 0 0).1 inferInstance
      simpa only [map_zero, hflatCycle0] using h
    have hmul0 : a3i_chowMul (gagam_product X Y).left 0 Γ = 0 := by
      have h := a3i_chowMul_add_left (gagam_product X Y) 0 0 Γ
      rw [add_zero] at h
      exact left_eq_add.mp h
    have hpush0 : push (gagam_product X Y) Y
        f2 0 = 0 := by
      have h := push_cycleQuotient (X := gagam_product X Y) (Y := Y)
        f2 0
      have hcycle : a1p_pushforward f2.left
          (0 : AlgebraicCycle (gagam_product X Y).left ℚ) = 0 :=
        (cyclePushHom f2.left).map_zero
      simpa only [map_zero, hcycle] using h
    have hchow0 : chowAction X Y Γ 0 = 0 := by
      unfold chowAction
      rw [hflat0, hmul0, hpush0]
    have hreal0 (Z : Over (Spec ↧ℂ)) [IsIntegral Z.left] [Smooth Z.hom]
        [IsProjective Z.hom] (k : ℕ) : realize Z k 0 = 0 := by
      have h := realize_representative_aux Z k 0
      rw [map_zero] at h
      have hz := (ccm6_cycleClass_linear_aux Z k 0 0 0).1
      rw [add_zero] at hz
      exact h.trans (left_eq_add.mp hz)
    constructor
    · rw [hchow0]
      exact zero_mem _
    · rw [hchow0, hreal0, hreal0]
      symm
      unfold cohomAction
      rw [map_zero, map_zero, LinearMap.zero_apply]
      exact gysin_zero_from_pairing _ _ _ _ _ hY _ _

example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      ((3 : ℚ) • cupUnit pt) = (6 : ℚ) • cupUnit pt := by
  classical
  exact action_realization_example

/-- Triple-product composition has additive degree, associative multiplication and functorial Chow action.
Source: Fulton, Intersection Theory, second edition, §16.1; de Cataldo–Migliorini, §2.3. -/
theorem composition_laws_aux (X Y Z W : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (nX nY nZ : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (r s : ℤ) (Γ : Correspondence X Y nX r) (Δ : Correspondence Y Z nY s)
    (Θ : a3i_ChowTotal (gagam_product Z W).left) :
    compose X Y Z Γ.1 Δ.1 ∈ chowPiece (gagam_product X Z).left ((nX : ℤ) + (r + s)) ∧
    compose X Z W (compose X Y Z Γ.1 Δ.1) Θ =
      compose X Y W Γ.1 (compose Y Z W Δ.1 Θ) ∧
    (∀ a : a3i_ChowTotal X.left,
      chowAction X Z (compose X Y Z Γ.1 Δ.1) a = chowAction Y Z Δ.1 (chowAction X Y Γ.1 a)) ∧
    ∀ (p q k c d e : ℕ) (hq : q ≤ nY) (hk : k ≤ nZ)
      (h₁ : p + c = q + nX) (h₂ : q + d = k + nY) (h₃ : c + d = e + nY),
      (c : ℤ) = (nX : ℤ) + r → (d : ℤ) = (nY : ℤ) + s →
      ∀ a : HQ X (2 * p),
        cohomAction X Z nX nZ p k e hk (by omega) (compose X Y Z Γ.1 Δ.1) a =
          cohomAction Y Z nY nZ q k d hk h₂ Δ.1
            (cohomAction X Y nX nY p q c hq h₁ Γ.1 a) := by
  refine ⟨compose_mem_piece X Y Z nX nY nZ hX hY hZ r s Γ Δ,
    compose_assoc X Y Z W Γ.val Δ.val Θ,
    fun a => chowAction_compose X Y Z Γ.val Δ.val a, ?_⟩
  intro p q k c d e hq hk h₁ h₂ h₃ hc hd a
  have hΓ : Γ.val ∈ chowPiece (gagam_product X Y).left (c : ℤ) := by
    rw [hc]
    exact Γ.property
  have hΔ : Δ.val ∈ chowPiece (gagam_product Y Z).left (d : ℤ) := by
    rw [hd]
    exact Δ.property
  have hcomp : compose X Y Z Γ.val Δ.val ∈
      chowPiece (gagam_product X Z).left (e : ℤ) := by
    have he : (e : ℤ) = (nX : ℤ) + (r + s) := by omega
    rw [he]
    exact compose_mem_piece X Y Z nX nY nZ hX hY hZ r s Γ Δ
  exact cohomAction_compose X Y Z nX nY nZ p q k c d e
    hX hY hZ hq hk h₁ h₂ h₃ Γ.val Δ.val hΓ hΔ a

example :
    compose pt pt pt (diagonal pt) (diagonal pt) = diagonal pt := by
  classical
  exact composition_laws_example

/-- Graphs realize proper integration; transposed flat graphs realize pullback.
Source: Fulton, Intersection Theory, second edition, §16.1, graph correspondences and §19.1. -/
theorem graph_compatibility_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y) [IsProper f.left]
    (p q : ℕ) (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX) :
    (∀ a : a3i_ChowTotal X.left,
      chowAction X Y (cycleQuotient _ (a2_graphCorr f)) a = push X Y f a) ∧
    (Flat f.left → ∀ b : a3i_ChowTotal Y.left,
      chowAction Y X (cycleQuotient _ (a2_transpose (a2_graphCorr f))) b = flat X Y f b) ∧
    (∀ a : HQ X (2 * p),
      cohomAction X Y nX nY p q nY hq (by omega)
        (cycleQuotient _ (a2_graphCorr f)) a = gysin f nX nY p q hq hd a) ∧
    ∀ b : HQ Y (2 * p),
      cohomAction Y X nY nX p p nY hp (by omega)
        (cycleQuotient _ (a2_transpose (a2_graphCorr f))) b = homPullback f (2 * p) b := by
  refine ⟨fun a => chowAction_graph_eq_push X Y f a, ?_, ?_⟩
  · intro hf b
    letI := hf
    exact chowAction_tgraph_eq_flat X Y f b
  · exact ⟨cohomAction_graph X Y nX nY hX hY f p q hp hq hd,
      cohomAction_tgraph X Y nX nY hX hY f p hp⟩

example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (cycleQuotient _ (a2_graphCorr (𝟙 pt))) ((3 : ℚ) • cupUnit pt) =
    gysin (𝟙 pt) 0 0 0 0 (by omega) (by omega) ((3 : ℚ) • cupUnit pt) := by
  classical
  exact graph_compatibility_example

/-- The diagonal has degree zero and acts as the identity on Chow and even cohomology.
Source: Fulton, Intersection Theory, second edition, §16.1; Manin, Correspondences, motifs and monoidal transformations, §1. -/
theorem diagonal_identity_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    diagonal X ∈ chowPiece (gagam_product X X).left (n : ℤ) ∧
    (∀ a : a3i_ChowTotal X.left, chowAction X X (diagonal X) a = a) ∧
    ∀ a : HQ X (2 * p), cohomAction X X n n p p n hp (by omega) (diagonal X) a = a := by
  refine ⟨?_, ?_, ?_⟩
  · exact graphCorr_mem_piece X X n n hX hX (𝟙 X)
  · exact fun a => chowAction_diagonal_eq X a
  · intro a
    have hgraph := (graph_compatibility_aux X X n n hX hX (𝟙 X)
      p p hp hp (by omega)).2.2.1 a
    change cohomAction X X n n p p n hp (by omega)
      (cycleQuotient _ (a2_graphCorr (𝟙 X))) a = a
    rw [hgraph]
    symm
    apply ((gysin_adjoint_aux X X n n hX hX (𝟙 X) p p hp (by omega)).2 a a).mp
    intro c
    rw [spec_homPullback_id, LinearMap.id_apply]

example :
    cohomAction pt pt 0 0 0 0 0 (by omega) (by omega) (diagonal pt)
      ((3 : ℚ) • cupUnit pt) = (3 : ℚ) • cupUnit pt := by
  classical
  exact diagonal_identity_example

/-- An actual Chow correspondence sends actual algebraic cycle classes to algebraic cycle classes.
With r=q-p it maps H^(2p)(X)(p) to H^(2q)(Y)(q), preserving normalized Hodge type.
Source: Fulton, Intersection Theory, second edition, §§16.1, 19.1; Scholl, Classical motives, §1. -/
theorem algebraicity_transfer_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (r t : ℤ)
    (hX : TopologicalSpace.dim X.left = nX) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hc : (c : ℤ) = (nX : ℤ) + r) (hr : (q : ℤ) = (p : ℤ) + r)
    (Γ : Correspondence X Y nX r) (a : TateEven X p t)
    (ha : a.val ∈ algebraicCycleClassSpan X p) :
    (twistedAction X Y nX nY p q c hq (by omega) r t hr Γ.val a).val ∈
      algebraicCycleClassSpan Y q := by
  change cohomAction X Y nX nY p q c hq (by omega) Γ.val a.val ∈
    algebraicCycleClassSpan Y q
  by_cases hp : p ≤ nX
  · have hrange := realize_range_aux X nX p hX hp
    have hmem : a.val ∈ Set.range
        (fun b : chowPiece X.left (p : ℤ) => realize X p b.val) := by
      rw [hrange]
      exact ha
    obtain ⟨b, hb⟩ := hmem
    have hΓ : Γ.val ∈ chowPiece (gagam_product X Y).left (c : ℤ) := by
      rw [hc]
      exact Γ.property
    have hact := action_realization_aux X Y nX nY p q c hX hY hq
      (by omega) Γ.val hΓ b.val b.property
    rw [← hb, ← hact.2]
    exact realize_mem_span Y q _
  · letI : SmoothOfRelativeDimension nX X.hom := by
      rw [← hX]
      infer_instance
    have ha0 : a.val = 0 := ccm1_algebraic_class_eq_zero_of_lt_aux nX p (by omega) a.val ha
    rw [ha0]
    unfold cohomAction
    rw [map_zero, map_zero, LinearMap.zero_apply]
    exact (gysin_zero_from_pairing
      (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y)
      (nX + nY) nY (p + c) q hY hq (by omega)).symm ▸
        (algebraicCycleClassSpan Y q).zero_mem

example :
    (twistedAction pt pt 0 0 0 0 0 (by omega) (by omega)
      (0 : ℤ) (4 : ℤ) (by omega)
      (cycleQuotient _ (prime (gagam_product pt pt).left (2 : ℚ)))
      (⟨(3 : ℚ) • cupUnit pt⟩ : TateEven pt 0 (4 : ℤ))).val ∈ algebraicCycleClassSpan pt 0 := by
  classical
  exact algebraicity_transfer_example

end HodgeLean.Foundations.Motives
