module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianCellLassos
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiBasisCycles
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianIntervalWord
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinates
public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushCocycle

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint powered_meridian_endpoint_interval_word)
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)
open HodgeLean.Foundations.Program

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK

set_option maxHeartbeats 400000 in
theorem point_push_cocycle_on_lasso_aux
    (j : Fin 17) (t : Fin 20)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (lasso : Π) (hmark : lasso = poweredAppendixClasses t) :
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    ∃ lifted : Π, referenceMeridianEndpoint j lifted = lasso ∧
      u lifted = u w + (ρ w).toAdd
        (u (poweredAppendixClasses t) + (ρ (poweredAppendixClasses t)).toAdd (u (w⁻¹))) := by
  let left : Fin 20 := Fin.ofNat 20 (plumbingLeft j - 1)
  let right : Fin 20 := Fin.ofNat 20 (plumbingRight j - 1)
  have hconj (s : Fin 20) :
      (poweredSlitConjugator poweredAppendixClasses j s)⁻¹ =
        if left ≤ s ∧ s ≤ right then
          peripheralIntervalProduct poweredAppendixClasses left right ^ markedRootPlumbingExponent j
        else 1 := by
    by_cases hs : left ≤ s ∧ s ≤ right
    · simp only [poweredSlitConjugator, left, right, ite_eq_left hs, inv_inv]
    · simp only [poweredSlitConjugator, left, right, ite_eq_right hs, inv_one]
  have hword (s : Fin 20) :
      let w := if left ≤ s ∧ s ≤ right then
        peripheralIntervalProduct poweredAppendixClasses left right ^ markedRootPlumbingExponent j
        else 1
      referenceMeridianEndpoint j (poweredAppendixClasses s) =
        w⁻¹ * poweredAppendixClasses s * w := by
    dsimp only
    rw [← hconj s, inv_inv]
    exact powered_meridian_endpoint_interval_word j s
  simpa only [hconj, peripheralIntervalProduct] using
    peripheral_interval_cocycle (referenceMeridianEndpoint j) ρ u hu poweredAppendixClasses
      left right (markedRootPlumbingExponent j) t lasso hmark hword

end HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPushProofs

open HodgeLean.Foundations.WeilHermitian

/-- A rational map commuting with the quadratic action is read in quadratic coordinates
by the matrix that it gives on the coordinate basis.
Source: restriction of scalars along `omegaHom` (`WithJ.instModule`, `equiv_smul`). -/
theorem coordinates_of_basis_values
    {W ι : Type*} [AddCommGroup W] [Module ℚ W] [Fintype ι] [DecidableEq ι]
    (J : W →ₗ[ℚ] W) (hJ : J ∘ₗ J = (-3 : ℚ) • LinearMap.id)
    (Q : WithJ (a := -3) W ⟨J, hJ⟩ ≃ₗ[ParabolicK] (ι → ParabolicK))
    (G : W →ₗ[ℚ] W) (hG : ∀ x, G (J x) = J (G x))
    (M : Matrix ι ι ParabolicK)
    (hbasis : ∀ i, Q ((WithJ.equiv ⟨J, hJ⟩).symm
      (G (WithJ.equiv ⟨J, hJ⟩ (Q.symm (Pi.basisFun ParabolicK ι i))))) =
        Matrix.mulVec M (Pi.basisFun ParabolicK ι i))
    (x : W) :
    Q ((WithJ.equiv ⟨J, hJ⟩).symm (G x)) = Matrix.mulVec M (Q ((WithJ.equiv ⟨J, hJ⟩).symm x)) := by
  let A := WithJ.equiv (a := -3) (V := W) ⟨J, hJ⟩
  let Ψ : WithJ (a := -3) W ⟨J, hJ⟩ →ₗ[ParabolicK] WithJ (a := -3) W ⟨J, hJ⟩ :=
    { toFun := fun v ↦ A.symm (G (A v))
      map_add' := fun v w ↦ by simp only [map_add]
      map_smul' := fun z v ↦ by
        apply A.injective
        rw [RingHom.id_apply, equiv_smul, LinearEquiv.apply_symm_apply, equiv_smul,
          LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul, hG] }
  let Φ : (ι → ParabolicK) →ₗ[ParabolicK] (ι → ParabolicK) :=
    Q.toLinearMap ∘ₗ Ψ ∘ₗ Q.symm.toLinearMap
  have hΦ : Φ = Matrix.toLin' M := by
    apply (Pi.basisFun ParabolicK ι).ext
    intro i
    rw [Matrix.toLin'_apply]
    exact hbasis i
  have h1 := LinearMap.congr_fun hΦ (Q (A.symm x))
  rw [Matrix.toLin'_apply] at h1
  rw [← h1]
  change _ = Q (A.symm (G (A (Q.symm (Q (A.symm x))))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-! Helpers for `point_push_meridian_parameters_aux`: the action and the cocycle value of
an interval product of marked generators, and the prefix sum along the interval. -/

open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)
open scoped Matrix

/-- The labels of the printed tuple between two labels, in increasing order. -/
def interval (l r : Fin 20) : List (Fin 20) :=
  (List.finRange 20).filter (fun t => l ≤ t ∧ t ≤ r)

set_option maxRecDepth 4096 in
/-- An interval with more than one label starts with its first label.
Source: finite check over `Fin 20`. -/
theorem interval_cons : ∀ l r : Fin 20, l < r → interval l r = l :: interval (l + 1) r := by
  unfold interval
  decide +kernel

set_option maxRecDepth 4096 in
/-- An interval with one label.
Source: finite check over `Fin 20`. -/
theorem interval_self : ∀ r : Fin 20, interval r r = [r] := by
  unfold interval
  decide +kernel

set_option maxRecDepth 4096 in
/-- The labels before `l + 1` are the labels before `l` followed by `l`.
Source: finite check over `Fin 20`. -/
theorem prefix_labels_succ : ∀ l : Fin 20, l.val < 19 →
    (List.finRange 20).filter (fun j => j < l + 1) =
      (List.finRange 20).filter (fun j => j < l) ++ [l] := by
  decide +kernel

/-- The interval endpoints of the seventeen meridians, their parity and the return period.
Source: G34 v1.5, Appendix A, the interval and return-period table; finite check. -/
theorem interval_bounds : ∀ j : Fin 17,
    (Fin.ofNat 20 (plumbingLeft j - 1)).val ≤ (Fin.ofNat 20 (plumbingRight j - 1)).val ∧
    (Fin.ofNat 20 (plumbingRight j - 1)).val < 19 ∧
    ((Fin.ofNat 20 (plumbingLeft j - 1)).val % 2 = 0 ∨
      (Fin.ofNat 20 (plumbingRight j - 1)).val % 2 = 1) ∧
    (markedRootPlumbingHurwitzPeriod j = 1 →
      (Fin.ofNat 20 (plumbingLeft j - 1)).val % 2 = 0 ∧
        (Fin.ofNat 20 (plumbingRight j - 1)).val % 2 = 1) ∧
    (markedRootPlumbingHurwitzPeriod j = 1 ∨ markedRootPlumbingHurwitzPeriod j = 2) := by
  decide +kernel

/-- Each printed local operator is an involution.
Source: `printedParabolicReflection_square`. -/
theorem printed_tuple_sq (t : Fin 20) :
    printedParabolicTuple t * printedParabolicTuple t = 1 :=
  printedParabolicReflection_square ⟨(t : ℕ) / 2, by omega⟩

/-- The prefix products of the paired tuple are involutions.
Source: `printedParabolicTuple_prefix`. -/
theorem prefix_sq (t : Fin 20) :
    pc_Q printedParabolicTuple t * pc_Q printedParabolicTuple t = 1 := by
  rw [printedParabolicTuple_prefix]
  split_ifs
  · exact mul_one 1
  · exact printed_tuple_sq t

/-- The prefix product before `l + 1`.
Source: definition of `pc_Q`. -/
theorem prefix_succ (l : Fin 20) (hl : l.val < 19) :
    pc_Q printedParabolicTuple (l + 1) =
      pc_Q printedParabolicTuple l * printedParabolicTuple l := by
  unfold pc_Q HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct
  rw [prefix_labels_succ l hl]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one]

/-- A local operator acts by `-1` on its own cocycle value.
Source: `pc_c` and `printed_tuple_sq`. -/
theorem tuple_mulVec_c (a : Fin 20 → Fin 6 → ParabolicK) (t : Fin 20) :
    printedParabolicTuple t *ᵥ pc_c printedParabolicTuple a t =
      -pc_c printedParabolicTuple a t := by
  rw [pc_c, Matrix.mulVec_mulVec, mul_sub, mul_one, printed_tuple_sq, ← Matrix.neg_mulVec,
    neg_sub]

/-- The forward and reversed products of the operators along a list are inverse.
Source: `printed_tuple_sq`. -/
theorem tuple_list_mul_reverse (L : List (Fin 20)) :
    (L.map printedParabolicTuple).prod * (L.reverse.map printedParabolicTuple).prod = 1 := by
  induction L with
  | nil => simp only [List.reverse_nil, List.map_nil, List.prod_nil, mul_one]
  | cons a L ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (L.map printedParabolicTuple).prod, ih, one_mul,
      printed_tuple_sq]

/-- The cocycle sum along a list of labels, read from its first label:
`c_{s₁} + T_{s₁} (c_{s₂} + T_{s₂} (⋯))`. -/
def foldValue (c : Fin 20 → Fin 6 → ParabolicK) (L : List (Fin 20)) : Fin 6 → ParabolicK :=
  L.foldr (fun s acc => c s + printedParabolicTuple s *ᵥ acc) 0

/-- Along an interval, the prefix-weighted sum of cocycle values is the prefix product at the
first label applied to `foldValue`, and the prefix product at the first label times the
forward product is the prefix product after the last label.
Source: induction on the length of the interval, with `prefix_succ`. -/
theorem interval_prefix_sum (c : Fin 20 → Fin 6 → ParabolicK) :
    ∀ n : ℕ, ∀ l r : Fin 20, r.val = l.val + n →
      ((interval l r).map (fun t => pc_Q printedParabolicTuple t *ᵥ c t)).sum =
        pc_Q printedParabolicTuple l *ᵥ foldValue c (interval l r) ∧
      ∀ r' : Fin 20, r'.val = r.val + 1 →
        pc_Q printedParabolicTuple l * ((interval l r).map printedParabolicTuple).prod =
          pc_Q printedParabolicTuple r' := by
  intro n
  induction n with
  | zero =>
    intro l r hlr
    have hl : l = r := Fin.ext (by omega)
    subst hl
    rw [interval_self]
    refine ⟨?_, fun r' hr' => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, foldValue,
        List.foldr_cons, List.foldr_nil, Matrix.mulVec_zero]
    · have := r'.isLt
      have hr : r' = l + 1 := Fin.ext (by
        rw [Fin.val_add_one_of_lt' (by omega)]
        exact hr')
      rw [hr, prefix_succ l (by omega)]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  | succ n ih =>
    intro l r hlr
    have := r.isLt
    have hl1 : (l + 1).val = l.val + 1 := Fin.val_add_one_of_lt' (by omega)
    obtain ⟨ihs, ihp⟩ := ih (l + 1) r (by omega)
    have hcons := interval_cons l r (Fin.lt_iff_val_lt_val.mpr (by omega))
    have hf : foldValue c (l :: interval (l + 1) r) =
        c l + printedParabolicTuple l *ᵥ foldValue c (interval (l + 1) r) := rfl
    refine ⟨?_, fun r' hr' => ?_⟩
    · rw [hcons, List.map_cons, List.sum_cons, ihs, prefix_succ l (by omega), hf,
        Matrix.mulVec_add, Matrix.mulVec_mulVec]
    · rw [hcons, List.map_cons, List.prod_cons, ← mul_assoc, ← prefix_succ l (by omega),
        ihp r' hr']

/-- A finite filtered sum over the labels of an interval is the sum along `interval`.
Source: `List.sum_toFinset`. -/
theorem interval_sum {W : Type*} [AddCommMonoid W] (l r : Fin 20) (f : Fin 20 → W) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin 20 ↦ l ≤ t ∧ t ≤ r), f t =
      ((interval l r).map f).sum := by
  rw [interval, ← List.sum_toFinset f ((List.nodup_finRange 20).filter _)]
  congr 1
  ext t
  simp [List.mem_filter, List.mem_finRange]

section Cocycle

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- A crossed cocycle vanishes at the unit.
Source: the cocycle rule at `1 * 1`. -/
theorem cocycle_one (ρ : G →* Multiplicative (AddAut V)) (u : G → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) : u 1 = 0 := by
  have h := hu 1 1
  rw [mul_one, map_one, toAdd_one, AddAut.zero_apply] at h
  exact add_left_cancel (a := u 1) (by rw [add_zero]; exact h.symm)

/-- Powers of an element acting trivially act trivially.
Source: `map_pow`. -/
theorem action_pow_trivial (ρ : G →* Multiplicative (AddAut V)) (x : G)
    (hx : ∀ v, (ρ x).toAdd v = v) (n : ℕ) (v : V) : (ρ (x ^ n)).toAdd v = v := by
  induction n with
  | zero => rw [pow_zero, map_one, toAdd_one, AddAut.zero_apply]
  | succ n ih => rw [pow_succ, map_mul, toAdd_mul, AddAut.add_apply, hx, ih]

/-- On an element acting trivially the cocycle is additive in the power.
Source: the cocycle rule. -/
theorem cocycle_pow_trivial (ρ : G →* Multiplicative (AddAut V)) (u : G → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) (x : G)
    (hx : ∀ v, (ρ x).toAdd v = v) (n : ℕ) : u (x ^ n) = n • u x := by
  induction n with
  | zero => rw [pow_zero, cocycle_one ρ u hu, zero_smul]
  | succ n ih => rw [pow_succ, hu, action_pow_trivial ρ x hx n, ih, succ_nsmul]

/-- On an element acting trivially the cocycle changes sign under inversion.
Source: the cocycle rule at `x * x⁻¹`. -/
theorem cocycle_inv_trivial (ρ : G →* Multiplicative (AddAut V)) (u : G → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) (x : G)
    (hx : ∀ v, (ρ x).toAdd v = v) : u x⁻¹ = -u x := by
  have h := hu x x⁻¹
  rw [mul_inv_cancel, cocycle_one ρ u hu, hx] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end Cocycle

section Lists

variable {G : Type*} [Group G]

/-- A product of marked generators acts by the product of the printed operators.
Source: `map_mul` and `AddAut.add_apply`. -/
theorem action_list_prod (ρ : G →* Multiplicative (AddAut (Fin 6 → ParabolicK)))
    (γ : Fin 20 → G) (hρ : ∀ t v, (ρ (γ t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (L : List (Fin 20)) (v : Fin 6 → ParabolicK) :
    (ρ (L.map γ).prod).toAdd v = (L.map printedParabolicTuple).prod *ᵥ v := by
  induction L generalizing v with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one, toAdd_one, AddAut.zero_apply, List.map_nil,
      List.prod_nil, Matrix.one_mulVec]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, AddAut.add_apply, ih, hρ,
      List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

/-- The cocycle value of a reversed product of marked generators:
`u (γ_{sₙ} ⋯ γ_{s₁}) = -(T_{sₙ} ⋯ T_{s₁}) (foldValue c [s₁, …, sₙ])`.
Source: the cocycle rule and `T_s c_s = -c_s`. -/
theorem cocycle_list_prod (ρ : G →* Multiplicative (AddAut (Fin 6 → ParabolicK)))
    (u : G → Fin 6 → ParabolicK) (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (γ : Fin 20 → G) (hρ : ∀ t v, (ρ (γ t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (c : Fin 20 → Fin 6 → ParabolicK) (hval : ∀ t, u (γ t) = c t)
    (hc : ∀ t, printedParabolicTuple t *ᵥ c t = -c t) (L : List (Fin 20)) :
    u (L.reverse.map γ).prod =
      -((L.reverse.map printedParabolicTuple).prod *ᵥ foldValue c L) := by
  induction L with
  | nil =>
    rw [List.reverse_nil, List.map_nil, List.prod_nil, cocycle_one ρ u hu, List.map_nil,
      List.prod_nil, Matrix.one_mulVec]
    exact neg_zero.symm
  | cons a L ih =>
    have hf : foldValue c (a :: L) = c a + printedParabolicTuple a *ᵥ foldValue c L := rfl
    rw [hf, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, hu, ih, action_list_prod ρ γ hρ, hval, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, hc, Matrix.mulVec_mulVec (foldValue c L), printed_tuple_sq,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg]
    abel

end Lists

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPushProofs

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedReferencePrymEndpoint (anchor boundaryAnchor comparison index MatchingMonodromy)

open MarkedReferencePrymMeridian (marking marked_reference_prym_meridian_of_comparison)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint powered_meridian_endpoint_interval_word)
open HodgeLean.Foundations.WeilHermitian HodgeLean.Foundations.Program

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK

open scoped Matrix
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)

set_option maxHeartbeats 400000 in
theorem point_push_meridian_parameters_aux
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (hval : ∀ t, u (poweredAppendixClasses t) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)
    (t : Fin 20) :
    let δ := poweredAppendixClasses t
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    u w + (ρ w).toAdd (u δ + (ρ δ).toAdd (u w⁻¹)) =
      pc_c printedParabolicTuple (meridianParameters j i) t := by
  intro δ w
  have hu1 : u 1 = 0 := MarkedReferenceMeridianPointPushProofs.cocycle_one ρ u hu
  have hc := MarkedReferenceMeridianPointPushProofs.tuple_mulVec_c
    (parabolicParameters (printedParabolicLambda i))
  have hδ : u δ = pc_c printedParabolicTuple
      (parabolicParameters (printedParabolicLambda i)) t := hval t
  have hδρ : ∀ v, (ρ δ).toAdd v = printedParabolicTuple t *ᵥ v := hρ t
  have hrhs : pc_c printedParabolicTuple (meridianParameters j i) t =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t -
        (1 - printedParabolicTuple t) *ᵥ ((markedRootPlumbingCenterOrder : ParabolicK) •
          printedIntervalCycleParameterIncrement j i t) := by
    rw [pc_c, pc_c, meridianParameters, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_sub]
  let l : Fin 20 := Fin.ofNat 20 (plumbingLeft j - 1)
  let r : Fin 20 := Fin.ofNat 20 (plumbingRight j - 1)
  by_cases ht : l ≤ t ∧ t ≤ r
  · have hb := MarkedReferenceMeridianPointPushProofs.interval_bounds j
    have hle : l.val ≤ r.val := hb.1
    have hr19 : r.val < 19 := hb.2.1
    have hpar : l.val % 2 = 0 ∨ r.val % 2 = 1 := hb.2.2.1
    have hper1 : markedRootPlumbingHurwitzPeriod j = 1 → l.val % 2 = 0 ∧ r.val % 2 = 1 :=
      hb.2.2.2.1
    have hper := hb.2.2.2.2
    let I := MarkedReferenceMeridianPointPushProofs.interval l r
    let P := (I.reverse.map poweredAppendixClasses).prod
    let M := (I.reverse.map printedParabolicTuple).prod
    let F := (I.map printedParabolicTuple).prod
    let c := pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i))
    let W := MarkedReferenceMeridianPointPushProofs.foldValue c I
    have hw : w = P ^ markedRootPlumbingExponent j := by
      change (poweredSlitConjugator poweredAppendixClasses j t)⁻¹ = _
      rw [poweredSlitConjugator]
      rw [if_pos ht, inv_inv]
      rfl
    have hρP : ∀ v, (ρ P).toAdd v = M *ᵥ v :=
      MarkedReferenceMeridianPointPushProofs.action_list_prod ρ poweredAppendixClasses hρ
        I.reverse
    have huP : u P = -(M *ᵥ W) :=
      MarkedReferenceMeridianPointPushProofs.cocycle_list_prod ρ u hu poweredAppendixClasses
        hρ c hval hc I
    have hMF : M * F = 1 := by
      have h := MarkedReferenceMeridianPointPushProofs.tuple_list_mul_reverse I.reverse
      rwa [List.reverse_reverse] at h
    obtain ⟨hsum, hprod⟩ := MarkedReferenceMeridianPointPushProofs.interval_prefix_sum c
      (r.val - l.val) l r (by omega)
    have hr' : (r + 1).val = r.val + 1 := Fin.val_add_one_of_lt' (by omega)
    have hQF : pc_Q printedParabolicTuple l * F = pc_Q printedParabolicTuple (r + 1) :=
      hprod (r + 1) hr'
    have hQl := MarkedReferenceMeridianPointPushProofs.prefix_sq l
    have hQr := MarkedReferenceMeridianPointPushProofs.prefix_sq (r + 1)
    have hvalue : pc_Q printedParabolicTuple l *ᵥ
        (∑ s ∈ Finset.univ.filter (fun s : Fin 20 ↦ l ≤ s ∧ s ≤ r),
          parabolicSignedValues (printedParabolicLambda i) s) = W := by
      have hf : parabolicSignedValues (printedParabolicLambda i) =
          fun s ↦ pc_Q printedParabolicTuple s *ᵥ c s :=
        funext fun s ↦ (parabolicParameters_Qc _ s).symm
      rw [MarkedReferenceMeridianPointPushProofs.interval_sum, hf, hsum, Matrix.mulVec_mulVec,
        hQl, Matrix.one_mulVec]
    have hinc : printedIntervalCycleParameterIncrement j i t =
        if markedRootPlumbingHurwitzPeriod j = 1 then W else W + F *ᵥ W := by
      rw [printedIntervalCycleParameterIncrement]
      dsimp only
      rw [if_pos ht, hvalue]
      rfl
    -- the point push acts trivially and its cocycle value is `-6` times the increment
    obtain ⟨hwt, huw⟩ : (∀ v, (ρ w).toAdd v = v) ∧
        u w = -((markedRootPlumbingCenterOrder : ParabolicK) •
          printedIntervalCycleParameterIncrement j i t) := by
      by_cases h1 : markedRootPlumbingHurwitzPeriod j = 1
      · obtain ⟨hl0, hr1⟩ := hper1 h1
        have hQl1 : pc_Q printedParabolicTuple l = 1 := by
          rw [printedParabolicTuple_prefix, if_pos hl0]
        have hQr1 : pc_Q printedParabolicTuple (r + 1) = 1 := by
          rw [printedParabolicTuple_prefix, if_pos (show (r + 1).val % 2 = 0 by omega)]
        have hF : F = 1 := by rw [← hQr1, ← hQF, hQl1, one_mul]
        have hM : M = 1 := by rw [← hMF, hF, mul_one]
        have hPt : ∀ v, (ρ P).toAdd v = v := fun v ↦ by rw [hρP, hM, Matrix.one_mulVec]
        have he : markedRootPlumbingExponent j = markedRootPlumbingCenterOrder := by
          rw [markedRootPlumbingExponent, markedRootPlumbingSemisimplePeriod, h1, mul_one,
            mul_one]
        refine ⟨fun v ↦ ?_, ?_⟩
        · rw [hw, he]
          exact MarkedReferenceMeridianPointPushProofs.action_pow_trivial ρ P hPt _ v
        · rw [hw, he, MarkedReferenceMeridianPointPushProofs.cocycle_pow_trivial ρ u hu P hPt,
            huP, hM, Matrix.one_mulVec, hinc, if_pos h1, ← Nat.cast_smul_eq_nsmul ParabolicK,
            smul_neg]
      · have h2 : markedRootPlumbingHurwitzPeriod j = 2 := hper.resolve_left h1
        have hFF : F * F = 1 := by
          rcases hpar with hl0 | hr1
          · have hQl1 : pc_Q printedParabolicTuple l = 1 := by
              rw [printedParabolicTuple_prefix, if_pos hl0]
            rw [hQl1, one_mul] at hQF
            rw [hQF, hQr]
          · have hQr1 : pc_Q printedParabolicTuple (r + 1) = 1 := by
              rw [printedParabolicTuple_prefix, if_pos (show (r + 1).val % 2 = 0 by omega)]
            have hFl : F = pc_Q printedParabolicTuple l := by
              rw [← one_mul F, ← hQl, mul_assoc, hQF, hQr1, mul_one]
            rw [hFl, hQl]
        have hMeq : M = F := by rw [← mul_one M, ← hFF, ← mul_assoc, hMF, one_mul]
        have hP2t : ∀ v, (ρ (P ^ 2)).toAdd v = v := fun v ↦ by
          rw [pow_two, map_mul, toAdd_mul, AddAut.add_apply, hρP, hρP, Matrix.mulVec_mulVec,
            hMeq, hFF, Matrix.one_mulVec]
        have he : P ^ markedRootPlumbingExponent j = (P ^ 2) ^ markedRootPlumbingCenterOrder := by
          rw [markedRootPlumbingExponent, markedRootPlumbingSemisimplePeriod, h2, mul_one,
            mul_comm, ← pow_mul]
        refine ⟨fun v ↦ ?_, ?_⟩
        · rw [hw, he]
          exact MarkedReferenceMeridianPointPushProofs.action_pow_trivial ρ _ hP2t _ v
        · rw [hw, he,
            MarkedReferenceMeridianPointPushProofs.cocycle_pow_trivial ρ u hu _ hP2t, pow_two,
            hu, hρP, huP, hinc, if_neg h1, ← Nat.cast_smul_eq_nsmul ParabolicK,
            Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMeq, hFF, Matrix.one_mulVec]
          module
    rw [MarkedReferenceMeridianPointPushProofs.cocycle_inv_trivial ρ u hu w hwt, hwt, huw, hδ,
      hδρ, hrhs, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · have hw : w = 1 := by
      change (poweredSlitConjugator poweredAppendixClasses j t)⁻¹ = 1
      rw [poweredSlitConjugator]
      rw [if_neg ht, inv_one]
    have hinc : printedIntervalCycleParameterIncrement j i t = 0 := by
      rw [printedIntervalCycleParameterIncrement]
      dsimp only
      rw [if_neg ht]
    rw [hrhs, hinc, smul_zero, Matrix.mulVec_zero, sub_zero, hw, inv_one, hu1, map_one, toAdd_one,
      AddAut.zero_apply, map_zero, add_zero, zero_add, hδ]

set_option maxHeartbeats 400000 in
theorem marked_reference_prym_braid_of_cellular_values_aux
    (D : MarkedDiagonalIntegralData (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : (FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)) →*
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK) (j : Fin 17)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (L : CompactLift F hF j)
    (hR : R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ = (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j))
    (p : (Fin 4 ⊕ Fin 4) → pc_Z printedParabolicTuple)
    (hp : ∀ i,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D) (atAnchor D hr href L).val (atAnchor D hr href L).property)
        ((comparison D h).symm
        ((WithJ.equiv
        (⟨(markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J,
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J_sq⟩
        : {T : Module.End ℚ
        (HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).X 1)
        // T ∘ₗ T = (-3 : ℚ) • LinearMap.id})
        (markedPrymBasisCycle i)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i)))
    (hvalues : ∀ i t, pc_c printedParabolicTuple (p i).val t =
      pc_c printedParabolicTuple (meridianParameters j i) t) :
    ∀ y,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D) (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹) (markedReferencePrymRationalCoordinates (comparison D h y)) := by
  intro y
  rw [hR]
  let T := MarkedReferencePrymMotion.transport (a := index D) (b := index D)
    (atAnchor D hr href L).val (atAnchor D hr href L).property
  let c := comparison D h
  let M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK :=
    1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j
  have hT : ∀ x, T ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J (T x) :=
    MarkedReferencePrymMotion.transport_quadratic _ _
  have hc : ∀ x, c ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J (c x) :=
    MarkedReferencePrymMotion.transport_quadratic _ _
  have hcs : ∀ z, c.symm
      ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J z) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J (c.symm z) := by
    intro z
    apply c.injective
    rw [hc, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hclass : ∀ i, printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i)) =
      Matrix.mulVec M (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i) := by
    intro i
    obtain ⟨hinc, hcls⟩ := printed_interval_cycle_displacement j i
    have hm : meridianParameters j i ∈ pc_Z printedParabolicTuple :=
      (pc_Z printedParabolicTuple).sub_mem (printedParabolicParameters_mem i)
        ((pc_Z printedParabolicTuple).smul_mem _ hinc)
    have hloc : (p i).val - meridianParameters j i ∈ pc_localPart printedParabolicTuple := by
      refine Submodule.mem_pi.mpr fun t _ ↦ LinearMap.mem_ker.mpr ?_
      have hv := hvalues i t
      simp only [pc_c_unfold] at hv
      rw [Matrix.toLin'_apply, Pi.sub_apply, ← neg_sub (1 : Matrix (Fin 6) (Fin 6) ParabolicK),
        Matrix.neg_mulVec, Matrix.mulVec_sub, hv, sub_self, neg_zero]
    have hpm : (Submodule.Quotient.mk (p i) : pc_Vpar printedParabolicTuple) =
        Submodule.Quotient.mk ⟨meridianParameters j i, hm⟩ :=
      (Submodule.Quotient.eq _).mpr (Submodule.mem_comap.mpr
        ((show pc_localPart printedParabolicTuple ≤ pc_trivialPart printedParabolicTuple from
          le_sup_right) hloc))
    have hsplit : (⟨meridianParameters j i, hm⟩ : pc_Z printedParabolicTuple) =
        ⟨_, printedParabolicParameters_mem i⟩ -
          (markedRootPlumbingCenterOrder : ParabolicK) • ⟨_, hinc⟩ := rfl
    have hS : printedParabolicBasis.equivFun (Sum.elim (fun _ ↦ 0)
        (fun t ↦ ∑ k : Fin 4, g34b_X j k t • printedParabolicBasis (Sum.inl k)) i) =
        fun x ↦ g34b_N j x i := by
      funext x
      rcases i with a | a
      · rw [Sum.elim_inl, LinearEquiv.map_zero]
        rcases x with b | b <;> simp [g34b_N]
      · rw [Sum.elim_inr, Fin.sum_univ_four]
        simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
        rcases x with b | b
        · fin_cases b <;> fin_cases a <;> simp [g34b_N]
        · simp [g34b_N]
    rw [hpm, hsplit, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hcls,
      sub_eq_add_neg, ← neg_smul, LinearEquiv.map_add, LinearEquiv.map_smul, hS,
      Pi.basisFun_apply, Matrix.mulVec_single_one]
    change printedParabolicBasis.equivFun (printedParabolicCocycle i) + _ = _
    rw [← printedParabolicBasis_apply]
    funext x
    rw [Pi.add_apply, Pi.smul_apply, Module.Basis.equivFun_self, Matrix.col_apply]
    dsimp only [M]
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
    by_cases hix : i = x
    · rw [if_pos hix, if_pos hix.symm]
    · rw [if_neg hix, if_neg (Ne.symm hix)]
  have hκ : ∀ x, markedReferencePrymRationalCoordinates x =
      markedReferencePrymParabolicCoordinates ((WithJ.equiv
        (⟨(markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J,
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J_sq⟩
        : {T : Module.End ℚ
        (HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).X 1)
        // T ∘ₗ T = (-3 : ℚ) • LinearMap.id})).symm x) := fun _ ↦ rfl
  have hG : ∀ x, ((c.symm.trans T).trans c).toLinearMap
      ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J
        (((c.symm.trans T).trans c).toLinearMap x) := by
    intro x
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, hcs, hT, hc]
  have hy : ((c.symm.trans T).trans c).toLinearMap (c y) = c (T y) := by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [Matrix.toLin'_apply, hκ, hκ, ← hy]
  refine MarkedReferenceMeridianPointPushProofs.coordinates_of_basis_values _ _ _ _ hG M
    (fun i ↦ ?_) (c y)
  rw [← hclass i, ← hp i, hκ, markedPrymBasisCycle]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, c, T]

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
