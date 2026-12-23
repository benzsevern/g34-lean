module

public import HodgeLean.Foundations.Library.Families.TentMove
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs
import HodgeLean.Foundations.Program.CurveJacobian
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs

@[expose] public section

/-! # Tent moves at the G34 covers: inhabited binders, a nonzero pairing, and the chart-step application

Checks for `TentMove` on the actual covers `MarkedFullBaseGlobalSheet.centreCover b` of the G34 family
(G34 v1.5, `weil-qsqrt3-v1.5`, §3.2, Lemma 3.5 `lem:constancy`, whose proof is "E is flat; parallel
transport is a K-isometry"; the tent-move route is this formalization's proof of that flatness, the paper has
no tent pushes):

- every binder of `tentMove_pairing_transport` is inhabited on a Galois cover (zero displacement,
  `e = refl`, `k = f = map`, the period mark `periodMark` and the forms `form fullBaseIndex`);
- the pairing in its conclusion takes the value `1` on such a cover, so the statement is not trivially
  satisfied there (it would be on a genus-zero surface, where the period lattice is zero);
- the same value `1` computed for the left-hand side directly, from `b6m_H1Equiv_refl_aux` and
  `pairing_eq_one`, without `tentMove_pairing_transport`;
- a non-identity lift of the zero-displacement move: a deck transformation `g • ·` (`g ≠ 1`) of the cover;
- `tentMove_pairing_transport_step` applied with the chart fibre `(centreCover b₀).C` and the period marks and
  forms of two G34 fibres. This is the step shape `κ₁⁻¹ ≫ κ₂` only; it is not yet applied to `fibreMove`
  (`CompactChartContinuationDefs.lean:27`), whose chart fibre `F` carries no complex structure. The adapter
  (conjugation by `F.fibre` as in `compactMove`, a walk of E3 charts in place of `selectedWalk`, and
  `κᵢ := (chart.fibreCoordinate bᵢ).symm.trans (F.fibre bᵢ).symm` with `hκᵢ` from E3) is Unit E4 work.
-/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open MarkedPrintedBaseComparison (fullBaseIndex)
open CommonPrymVariation (periodMark periodMark_loopClass form)
open Manifold
open scoped Manifold ContDiff

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- The G34 cover over `b` used by `form fullBaseIndex` and `filtration fullBaseIndex`; it is
`MarkedFullBaseGlobalSheet.centreCover b` by `rfl` (`MarkedPrintedBaseComparisonDefs.lean:26`). -/
abbrev TentMoveConsumerChecks.fibre (b : boundary_punctured 17) :=
  markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)

example (b : boundary_punctured 17) :
    TentMoveConsumerChecks.fibre b = MarkedFullBaseGlobalSheet.centreCover b := rfl

namespace TentMoveConsumerChecks

/-- The round with zero displacement is the identity of the sphere. -/
theorem sphere_round_zero {n : ℕ} (c : Fin n → ℂ) (R : ℝ) :
    OnePoint.map (b65x_round c 0 R) = id := by
  have h : b65x_round c 0 R = id := by
    funext z
    exact b65x_pushList_zero c R _ z
  rw [h, OnePoint.map_id]

/-- A Galois cover map is onto the sphere, so it is nonconstant. -/
theorem map_nonconstant {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r) :
    ∃ x y, X.map x ≠ X.map y := by
  obtain ⟨x, hx⟩ := X.surjective OnePoint.infty
  obtain ⟨y, hy⟩ := X.surjective ((0 : ℂ) : OnePoint ℂ)
  exact ⟨x, y, by rw [hx, hy]; exact OnePoint.infty_ne_coe 0⟩

/-- The identity lifts the zero-displacement round through any Galois cover map. -/
theorem lift_refl {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r) :
    ∀ x, X.map (Homeomorph.refl X.C x) = OnePoint.map (b65x_round ![(0 : ℂ)] 0 1) (X.map x) := by
  intro x
  rw [sphere_round_zero]
  rfl

theorem zero_small : ∀ j : Fin 1, ‖(0 : Fin 1 → ℂ) j‖ < 1 := by
  intro j
  simp only [Pi.zero_apply, norm_zero, zero_lt_one]

theorem single_sep : ∀ i j : Fin 1, i ≠ j → 3 * (1 : ℝ) ≤ dist (![(0 : ℂ)] i) (![(0 : ℂ)] j) :=
  fun i j h ↦ absurd (Subsingleton.elim i j) h

/-- A surjective bilinear form on a free lattice of positive rank takes the value `1`. -/
theorem unit_pairing {P : Type*} [AddCommGroup P] [Module ℤ P]
    [Module.Finite ℤ P] [Module.Free ℤ P] (q : LinearMap.BilinForm ℤ P)
    (hq : Function.Surjective q) (hpos : 0 < Module.finrank ℤ P) :
    ∃ x y : P, q x y = 1 := by
  let B := Module.finBasis ℤ P
  let i : Fin (Module.finrank ℤ P) := ⟨0, hpos⟩
  obtain ⟨x, hx⟩ := hq (B.coord i)
  refine ⟨x, B i, ?_⟩
  simp only [hx, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- On a compact Riemann surface whose period lattice has positive rank, the intersection pairing of
period classes takes the value `1`: the intersection form is unimodular (`b3_intersectionForm_bijective`). -/
theorem pairing_eq_one_of_rank_pos {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ X.C)) (hQ : b3_IsIntersectionForm ℂ Q)
    (hpos : 0 < Module.finrank ℤ (b3_periodLattice ℂ X.C)) :
    ∃ x y : b6m_H1 X.C, Q (periodMark X x) (periodMark X y) = 1 := by
  haveI : Module.Finite ℤ (b3_periodLattice ℂ X.C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  haveI : Module.Free ℤ (b3_periodLattice ℂ X.C) := b3_periodLattice_free (E := ℂ) (C := X.C)
  obtain ⟨u, w, huw⟩ :=
    unit_pairing Q (b3_intersectionForm_bijective (Module.finrank_self ℂ) Q hQ).2 hpos
  refine ⟨(periodMark X).symm u, (periodMark X).symm w, ?_⟩
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact huw

set_option maxHeartbeats 400000 in
/-- The period lattice of every G34 cover has positive rank: it contains the rank-`16` factor lattice
(`markedPrintedGeometricPrymFamily.rank`). -/
theorem fibre_rank_pos (b : boundary_punctured 17) :
    0 < Module.finrank ℤ (b3_periodLattice ℂ (fibre b).C) := by
  haveI : Module.Finite ℤ (b3_periodLattice ℂ (fibre b).C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  have hrank : Module.finrank ℤ
      ((markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).lattice (fibre b)) = 16 :=
    markedPrintedGeometricPrymFamily.rank (fullBaseIndex b)
  exact lt_of_lt_of_le (hrank.symm ▸ (by decide : 0 < 16))
    (Submodule.finrank_le ((markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).lattice (fibre b)))

/-- On every G34 cover the intersection pairing of period classes takes the value `1`. -/
theorem pairing_eq_one (b : boundary_punctured 17) :
    ∃ x y : b6m_H1 (fibre b).C,
      form fullBaseIndex b (periodMark (fibre b) x) (periodMark (fibre b) y) = 1 :=
  pairing_eq_one_of_rank_pos (fibre b) (form fullBaseIndex b)
    (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec (fibre_rank_pos b)

end TentMoveConsumerChecks

open TentMoveConsumerChecks

set_option maxHeartbeats 400000 in
/-- Inhabited binders and a nonzero value (Unit E2): on the G34 cover over `b`, with zero displacement,
`e = refl`, `k = f = map`, `P = S = periodMark` and `QC = QD = form fullBaseIndex b`, every hypothesis of
`tentMove_pairing_transport` holds, and its conclusion is an equation between pairing values equal to `1`. -/
example (b : boundary_punctured 17) :
    ∃ x y : b6m_H1 (fibre b).C,
      form fullBaseIndex b
          (periodMark (fibre b) (b6m_H1Equiv (Homeomorph.refl (fibre b).C) x))
          (periodMark (fibre b) (b6m_H1Equiv (Homeomorph.refl (fibre b).C) y)) = 1 := by
  obtain ⟨x, y, hxy⟩ := pairing_eq_one b
  have h := tentMove_pairing_transport ![(0 : ℂ)] 0 one_pos zero_small single_sep
    (fibre b).map (fibre b).map (fibre b).holomorphic_map
    (fibre b).holomorphic_map (map_nonconstant _) (map_nonconstant _)
    (Homeomorph.refl _) (lift_refl _)
    (periodMark (fibre b)).toLinearMap (periodMark_loopClass (fibre b))
    (periodMark (fibre b)).toLinearMap (periodMark_loopClass (fibre b))
    (form fullBaseIndex b) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec
    (form fullBaseIndex b) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec
    x y
  exact ⟨x, y, h.trans hxy⟩

namespace TentMoveConsumerChecks

/-- Transport along the identity leaves every pairing value unchanged (`b6m_H1Equiv_refl_aux`), so a pairing
value `1` of two classes is also the value of their transports. -/
theorem refl_pairing_value {A L : Type} [TopologicalSpace A] [AddCommGroup L] [Module ℤ L]
    (P : b6m_H1 A ≃ₗ[ℤ] L) (Q : LinearMap.BilinForm ℤ L) (h : ∃ x y : b6m_H1 A, Q (P x) (P y) = 1) :
    ∃ x y : b6m_H1 A,
      Q (P (b6m_H1Equiv (Homeomorph.refl A) x)) (P (b6m_H1Equiv (Homeomorph.refl A) y)) = 1 ∧
        Q (P x) (P y) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨x, y, ?_, hxy⟩
  rw [b6m_H1Equiv_refl_aux, LinearEquiv.refl_apply, LinearEquiv.refl_apply]
  exact hxy

end TentMoveConsumerChecks

set_option maxHeartbeats 400000 in
/-- Independent evaluation of the left-hand side of the inhabited instance: with `e = refl` the transported
classes are the classes themselves (`b6m_H1Equiv_refl_aux`), so the pairing value is `1` by `pairing_eq_one`
alone; `tentMove_pairing_transport` is not used. -/
example (b : boundary_punctured 17) :
    ∃ x y : b6m_H1 (fibre b).C,
      form fullBaseIndex b
          (periodMark (fibre b) (b6m_H1Equiv (Homeomorph.refl (fibre b).C) x))
          (periodMark (fibre b) (b6m_H1Equiv (Homeomorph.refl (fibre b).C) y)) = 1 ∧
      form fullBaseIndex b (periodMark (fibre b) x) (periodMark (fibre b) y) = 1 :=
  refl_pairing_value (periodMark (fibre b)) (form fullBaseIndex b) (pairing_eq_one b)

namespace TentMoveConsumerChecks

/-- The deck transformation `g • ·` of a Galois cover, as a homeomorphism (continuous in both directions by
`holomorphic_action`). -/
def deck {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r) (g : G) : X.C ≃ₜ X.C where
  toEquiv := MulAction.toPerm g
  continuous_toFun := (X.holomorphic_action g).continuous
  continuous_invFun := (X.holomorphic_action g⁻¹).continuous

theorem deck_apply {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r) (g : G) (x : X.C) :
    deck X g x = g • x := rfl

example (b : boundary_punctured 17) : deck (fibre b) 1 = Homeomorph.refl _ := by
  ext x
  rw [deck_apply, one_smul]
  rfl

/-- A deck transformation lifts the zero-displacement round (`galois.1`: the cover map is deck invariant). -/
theorem lift_deck {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r) (g : G) :
    ∀ x, X.map (deck X g x) = OnePoint.map (b65x_round ![(0 : ℂ)] 0 1) (X.map x) := by
  intro x
  rw [sphere_round_zero, deck_apply]
  exact X.galois.1 g x

/-- A nontrivial deck transformation is not the identity (the action is faithful). -/
theorem deck_ne_refl {G : Type} [Group G] {r : ℕ} (X : GaloisCurveCover G r) {g : G} (hg : g ≠ 1) :
    deck X g ≠ Homeomorph.refl X.C := by
  intro h
  apply hg
  apply eq_of_smul_eq_smul (α := X.C)
  intro x
  rw [one_smul, ← deck_apply, h]
  rfl

end TentMoveConsumerChecks

set_option maxHeartbeats 400000 in
/-- Inhabited binders with a lift `e` that is not the identity: a deck transformation `g • ·`, `g ≠ 1`, of the
G34 cover over `b` lifts the zero-displacement round, and `tentMove_pairing_transport` applies to it. -/
example (b : boundary_punctured 17) (g : PrintedReflectionGroup) (hg : g ≠ 1) :
    deck (fibre b) g ≠ Homeomorph.refl _ ∧
    ∃ x y : b6m_H1 (fibre b).C,
      form fullBaseIndex b
          (periodMark (fibre b) (b6m_H1Equiv (deck (fibre b) g) x))
          (periodMark (fibre b) (b6m_H1Equiv (deck (fibre b) g) y)) = 1 := by
  refine ⟨deck_ne_refl _ hg, ?_⟩
  obtain ⟨x, y, hxy⟩ := pairing_eq_one b
  have h := tentMove_pairing_transport ![(0 : ℂ)] 0 one_pos zero_small single_sep
    (fibre b).map (fibre b).map (fibre b).holomorphic_map
    (fibre b).holomorphic_map (map_nonconstant _) (map_nonconstant _)
    (deck (fibre b) g) (lift_deck _ g)
    (periodMark (fibre b)).toLinearMap (periodMark_loopClass (fibre b))
    (periodMark (fibre b)).toLinearMap (periodMark_loopClass (fibre b))
    (form fullBaseIndex b) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec
    (form fullBaseIndex b) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec
    x y
  exact ⟨x, y, h.trans hxy⟩

set_option maxHeartbeats 400000 in
/-- Inhabited binders of `tentMove_matched_transverse_representatives` on the G34 cover over `b`
(zero displacement, `e = refl`, `k = f = map`). -/
example (b : boundary_punctured 17) (Γ Δ : b3_SmoothLoop ℂ (fibre b).C) :
    ∃ γ δ : b3_SmoothLoop ℂ (fibre b).C,
      b3_period ℂ _ γ = b3_period ℂ _ Γ ∧ b3_period ℂ _ δ = b3_period ℂ _ Δ ∧
        b3_Transverse ℂ γ δ := by
  obtain ⟨γ, _, δ, _, _, _, hγ, hδ, ht, _⟩ :=
    tentMove_matched_transverse_representatives ![(0 : ℂ)] 0 one_pos zero_small single_sep
      (fibre b).map (fibre b).map (fibre b).holomorphic_map
      (fibre b).holomorphic_map (map_nonconstant _) (map_nonconstant _)
      (Homeomorph.refl _) (lift_refl _) Γ Δ
  exact ⟨γ, δ, hγ, hδ, ht⟩

set_option maxHeartbeats 400000 in
/-- Application of `tentMove_pairing_transport_step` at one chart step between G34 fibres (toward Unit E4):
the chart fibre is the reference cover `(fibre b₀).C` with its map, as in `compactProducts`
(`CompactChartContinuationConsumer.lean`), and the two lifts `κ₁`, `κ₂` land in the fibres over
`b₁`, `b₂`. The pairing `form fullBaseIndex` of `periodMark` classes is preserved by `κ₁⁻¹ ≫ κ₂`.
The binders still taken (`c`, `v₁`, `v₂`, `R` with its bounds, `κ₁`, `hκ₁`, `κ₂`, `hκ₂`) belong to
Unit E3 (`printedCommonWindow_sphereChart`: common-window charts covering a centred tent move). -/
example (b₀ b₁ b₂ : boundary_punctured 17)
    {n : ℕ} (c v₁ v₂ : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv₁ : ∀ j, ‖v₁ j‖ < R) (hv₂ : ∀ j, ‖v₂ j‖ < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j))
    (κ₁ : (fibre b₀).C ≃ₜ (fibre b₁).C)
    (hκ₁ : ∀ x, (fibre b₁).map (κ₁ x) =
      OnePoint.map (b65x_round c v₁ R) ((fibre b₀).map x))
    (κ₂ : (fibre b₀).C ≃ₜ (fibre b₂).C)
    (hκ₂ : ∀ x, (fibre b₂).map (κ₂ x) =
      OnePoint.map (b65x_round c v₂ R) ((fibre b₀).map x))
    (x y : b6m_H1 (fibre b₁).C) :
    form fullBaseIndex b₂ (periodMark (fibre b₂) (b6m_H1Equiv (κ₁.symm.trans κ₂) x))
        (periodMark (fibre b₂) (b6m_H1Equiv (κ₁.symm.trans κ₂) y)) =
      form fullBaseIndex b₁ (periodMark (fibre b₁) x) (periodMark (fibre b₁) y) :=
  tentMove_pairing_transport_step c v₁ v₂ hR hv₁ hv₂ hsep
    (fibre b₀).map (fibre b₁).map (fibre b₂).map
    (fibre b₀).holomorphic_map (fibre b₁).holomorphic_map
    (fibre b₂).holomorphic_map
    (map_nonconstant _) (map_nonconstant _) (map_nonconstant _) κ₁ hκ₁ κ₂ hκ₂
    (periodMark (fibre b₀)).toLinearMap (periodMark_loopClass (fibre b₀))
    (periodMark (fibre b₁)).toLinearMap (periodMark_loopClass (fibre b₁))
    (periodMark (fibre b₂)).toLinearMap (periodMark_loopClass (fibre b₂))
    (form fullBaseIndex b₀) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b₀)).intersection_spec
    (form fullBaseIndex b₁) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b₁)).intersection_spec
    (form fullBaseIndex b₂) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b₂)).intersection_spec
    x y

/-- The binders `κ₁`, `κ₂` of the step application are inhabited: with zero displacements both are the
identity of the fibre over `b₀`. -/
example (b₀ : boundary_punctured 17) :
    ∀ x, (fibre b₀).map (Homeomorph.refl (fibre b₀).C x) =
      OnePoint.map (b65x_round ![(0 : ℂ)] 0 1) ((fibre b₀).map x) :=
  lift_refl _

end HodgeLean.Foundations.Program.G34Native
