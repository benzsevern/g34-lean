module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-! # Gluing tubes over `B × [0, 1]` along a partition of unity

The global step of the homotopy invariance of bundles (`bundle_unitInterval_glue`,
`Library/Families/EhresmannTriviality.lean`): for a continuous `pr : Z → B × [0, 1]` over a
paracompact Hausdorff `B` such that every point of `B` has an open neighbourhood `U` over which
`Z` is `[0, 1]` times its part over `U × {0}` (a tube), `Z` is `[0, 1]` times its part over
`B × {0}`.
- `tubeMove pr Φ z s`: inside the tube `Φ`, the point over `(b, s)` on the line of `z`.
- `tubeShift pr Φ φ a z`: move `z` from time `t` to time `t + a φ(b)` (clamped to `[0, 1]`); it is
  the identity where `φ` vanishes, so it is continuous on all of `Z` when `tsupport φ ⊆ U`.
- `shiftUp`, `shiftDown`: the composites of the shifts along a list of indices, forwards with `a`
  and backwards with `-a`; they are inverse to each other while the times stay in `[0, 1]`.
- `exists_homeomorph_of_partition`: with a locally finite partition of unity subordinate to the
  tubes and a linear order on its index type, `(t, y) ↦ shiftUp (active indices at b) t y` is the
  homeomorphism; near each point only finitely many weights are nonzero, and dropping indices whose
  weight vanishes does not change the composite, so it agrees there with a composite over one fixed
  finite list.
- `exists_homeomorph_of_tubes`: the statement of (b₁.ii). -/

noncomputable section

open Set Topology Filter unitInterval

namespace HodgeLean.Foundations.Library.Families.BundleGlue

variable {B Z : Type*} [TopologicalSpace Z]

section Move

variable (pr : Z → B × I) {U : Set B}
  (Φ : I × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U})

open Classical in
/-- **Moving along a tube.** For `z` over `U × [0, 1]`, the point of the tube line through `z` at
time `s`; the identity off `U`.
Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9 (the maps
`h_j` of the composition argument; citation not checked against the text). -/
def tubeMove (z : Z) (s : I) : Z :=
  if h : (pr z).1 ∈ U then (Φ (s, (Φ.symm ⟨z, h⟩).2)).1 else z

theorem tubeMove_of_mem {z : Z} (h : (pr z).1 ∈ U) (s : I) :
    tubeMove pr Φ z s = (Φ (s, (Φ.symm ⟨z, h⟩).2)).1 := by
  unfold tubeMove
  rw [dite_eq_left h]

theorem tubeMove_of_notMem {z : Z} (h : (pr z).1 ∉ U) (s : I) : tubeMove pr Φ z s = z := by
  unfold tubeMove
  rw [dite_eq_right h]

/-- **The inverse of a tube over `pr`.** The inverse of `Φ` reads off the time and the base point.
Source: the hypothesis `hΦ` at `Φ.symm w`. -/
theorem tube_symm_pr (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t))
    (w : {z : Z // (pr z).1 ∈ U}) : pr w.1 = ((pr (Φ.symm w).2.1).1, (Φ.symm w).1) := by
  have h := hΦ (Φ.symm w).1 (Φ.symm w).2
  simp only [Prod.mk.eta, Homeomorph.apply_symm_apply] at h
  exact h

theorem tube_symm_fst (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t))
    (w : {z : Z // (pr z).1 ∈ U}) : (pr (Φ.symm w).2.1).1 = (pr w.1).1 :=
  (congrArg Prod.fst (tube_symm_pr pr Φ hΦ w)).symm

theorem tube_symm_snd (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t))
    (w : {z : Z // (pr z).1 ∈ U}) : (Φ.symm w).1 = (pr w.1).2 :=
  (congrArg Prod.snd (tube_symm_pr pr Φ hΦ w)).symm

theorem tubeMove_pr (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) {z : Z} (h : (pr z).1 ∈ U)
    (s : I) : pr (tubeMove pr Φ z s) = ((pr z).1, s) := by
  rw [tubeMove_of_mem pr Φ h s, hΦ, tube_symm_fst pr Φ hΦ ⟨z, h⟩]

theorem tubeMove_self (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) (z : Z) :
    tubeMove pr Φ z (pr z).2 = z := by
  by_cases h : (pr z).1 ∈ U
  · have hs : (pr z).2 = (Φ.symm ⟨z, h⟩).1 := (tube_symm_snd pr Φ hΦ ⟨z, h⟩).symm
    rw [tubeMove_of_mem pr Φ h, hs, Prod.mk.eta, Homeomorph.apply_symm_apply]
  · exact tubeMove_of_notMem pr Φ h _

theorem tubeMove_tubeMove {z : Z} (h : (pr z).1 ∈ U) (s s' : I) :
    tubeMove pr Φ (tubeMove pr Φ z s) s' = tubeMove pr Φ z s' := by
  rw [tubeMove_of_mem pr Φ h s, tubeMove_of_mem pr Φ h s',
    tubeMove_of_mem pr Φ (Φ (s, (Φ.symm ⟨z, h⟩).2)).2 s', Subtype.coe_eta,
    Homeomorph.symm_apply_apply]

theorem continuousOn_tubeMove :
    ContinuousOn (fun p : Z × I ↦ tubeMove pr Φ p.1 p.2) {p | (pr p.1).1 ∈ U} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : ({p : Z × I | (pr p.1).1 ∈ U}.domRestrict fun p ↦ tubeMove pr Φ p.1 p.2) =
      fun q ↦ (Φ (q.1.2, (Φ.symm ⟨q.1.1, q.2⟩).2)).1 :=
    funext fun q ↦ tubeMove_of_mem pr Φ (z := q.1.1) q.2 q.1.2
  rw [heq]
  exact continuous_subtype_val.comp (Φ.continuous.comp
    ((continuous_snd.comp continuous_subtype_val).prodMk (continuous_snd.comp
      (Φ.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2)))))

/-- **Shifting time inside a tube.** Move `z` (over `(b, t)`) to time `t + a φ(b)`, clamped to
`[0, 1]`.
Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9 (time moved by
the `j`-th function of the partition of unity; citation not checked against the text). -/
def tubeShift (φ : B → ℝ) (a : ℝ) (z : Z) : Z :=
  tubeMove pr Φ z (projIcc 0 1 zero_le_one (((pr z).2 : ℝ) + a * φ (pr z).1))

theorem tubeShift_eq {φ : B → ℝ} {a : ℝ} {z : Z} {s : I}
    (hs : (s : ℝ) = (pr z).2 + a * φ (pr z).1) : tubeShift pr Φ φ a z = tubeMove pr Φ z s := by
  unfold tubeShift
  rw [← hs, projIcc_val]

theorem tubeShift_of_eq_zero (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) {φ : B → ℝ} (a : ℝ)
    {z : Z} (hz : φ (pr z).1 = 0) : tubeShift pr Φ φ a z = z := by
  have hs : (((pr z).2 : I) : ℝ) = (pr z).2 + a * φ (pr z).1 := by rw [hz, mul_zero, add_zero]
  rw [tubeShift_eq pr Φ hs]
  exact tubeMove_self pr Φ hΦ z

theorem tubeShift_pr (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) {φ : B → ℝ}
    (hφ : ∀ b, φ b ≠ 0 → b ∈ U) (a : ℝ) (z : Z) :
    pr (tubeShift pr Φ φ a z) =
      ((pr z).1, projIcc 0 1 zero_le_one (((pr z).2 : ℝ) + a * φ (pr z).1)) := by
  by_cases h : (pr z).1 ∈ U
  · exact tubeMove_pr pr Φ hΦ h _
  · have hz : φ (pr z).1 = 0 := by_contra fun hne ↦ h (hφ _ hne)
    rw [tubeShift_of_eq_zero pr Φ hΦ a hz, hz, mul_zero, add_zero, projIcc_val]

theorem tubeShift_fst (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) {φ : B → ℝ}
    (hφ : ∀ b, φ b ≠ 0 → b ∈ U) (a : ℝ) (z : Z) : (pr (tubeShift pr Φ φ a z)).1 = (pr z).1 := by
  rw [tubeShift_pr pr Φ hΦ hφ a z]

theorem tubeShift_snd (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) {φ : B → ℝ}
    (hφ : ∀ b, φ b ≠ 0 → b ∈ U) (a : ℝ) (z : Z) (h0 : 0 ≤ ((pr z).2 : ℝ) + a * φ (pr z).1)
    (h1 : ((pr z).2 : ℝ) + a * φ (pr z).1 ≤ 1) :
    ((pr (tubeShift pr Φ φ a z)).2 : ℝ) = (pr z).2 + a * φ (pr z).1 := by
  rw [tubeShift_pr pr Φ hΦ hφ a z, projIcc_of_mem zero_le_one (mem_Icc.2 ⟨h0, h1⟩)]

/-- **Shifting back.** While the time stays in `[0, 1]`, the shift by `-a` undoes the shift by `a`.
Source: `tubeMove_tubeMove`, `tubeMove_self`. -/
theorem tubeShift_neg_tubeShift (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) {φ : B → ℝ}
    (hφ : ∀ b, φ b ≠ 0 → b ∈ U) (a : ℝ) (z : Z) (h0 : 0 ≤ ((pr z).2 : ℝ) + a * φ (pr z).1)
    (h1 : ((pr z).2 : ℝ) + a * φ (pr z).1 ≤ 1) :
    tubeShift pr Φ φ (-a) (tubeShift pr Φ φ a z) = z := by
  by_cases hz : φ (pr z).1 = 0
  · rw [tubeShift_of_eq_zero pr Φ hΦ a hz, tubeShift_of_eq_zero pr Φ hΦ (-a) hz]
  · have hU : (pr z).1 ∈ U := hφ _ hz
    let s₁ : I := ⟨((pr z).2 : ℝ) + a * φ (pr z).1, h0, h1⟩
    have e₁ : tubeShift pr Φ φ a z = tubeMove pr Φ z s₁ := tubeShift_eq pr Φ rfl
    have hp : pr (tubeMove pr Φ z s₁) = ((pr z).1, s₁) := tubeMove_pr pr Φ hΦ hU s₁
    have e₂ : tubeShift pr Φ φ (-a) (tubeMove pr Φ z s₁) =
        tubeMove pr Φ (tubeMove pr Φ z s₁) (pr z).2 := by
      refine tubeShift_eq pr Φ ?_
      rw [hp]
      show ((pr z).2 : ℝ) = (((pr z).2 : ℝ) + a * φ (pr z).1) + -a * φ (pr z).1
      ring
    rw [e₁, e₂, tubeMove_tubeMove pr Φ hU, tubeMove_self pr Φ hΦ]

/-- **Continuity of a shift.** If `U` is open, `φ` continuous and `tsupport φ ⊆ U`, the shift is
continuous on `ℝ × Z`: on `pr⁻¹(U × [0, 1])` it is a tube move, off `tsupport φ` the identity.
Source: Mathlib `ContinuousOn.continuousAt`, `image_eq_zero_of_notMem_tsupport`. -/
theorem continuous_tubeShift [TopologicalSpace B] (hpr : Continuous pr) (hU : IsOpen U) {φ : B → ℝ}
    (hc : Continuous φ) (hts : tsupport φ ⊆ U) (hΦ : ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) :
    Continuous fun p : ℝ × Z ↦ tubeShift pr Φ φ p.1 p.2 := by
  have hb : Continuous fun p : ℝ × Z ↦ (pr p.2).1 := continuous_fst.comp (hpr.comp continuous_snd)
  have hO₁ : IsOpen {p : ℝ × Z | (pr p.2).1 ∈ U} := hU.preimage hb
  have hO₂ : IsOpen {p : ℝ × Z | (pr p.2).1 ∉ tsupport φ} :=
    (isClosed_tsupport φ).isOpen_compl.preimage hb
  have hinner : Continuous fun p : ℝ × Z ↦
      (p.2, projIcc (0 : ℝ) 1 zero_le_one (((pr p.2).2 : ℝ) + p.1 * φ (pr p.2).1)) :=
    continuous_snd.prodMk (continuous_projIcc.comp
      ((continuous_subtype_val.comp (continuous_snd.comp (hpr.comp continuous_snd))).add
        (continuous_fst.mul (hc.comp hb))))
  have h₁ : ContinuousOn (fun p : ℝ × Z ↦ tubeShift pr Φ φ p.1 p.2) {p | (pr p.2).1 ∈ U} :=
    (continuousOn_tubeMove pr Φ).comp hinner.continuousOn fun p hp ↦ hp
  have h₂ : ContinuousOn (fun p : ℝ × Z ↦ tubeShift pr Φ φ p.1 p.2)
      {p | (pr p.2).1 ∉ tsupport φ} :=
    continuous_snd.continuousOn.congr fun p hp ↦
      tubeShift_of_eq_zero pr Φ hΦ p.1 (image_eq_zero_of_notMem_tsupport hp)
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : (pr p.2).1 ∈ U
  · exact h₁.continuousAt (hO₁.mem_nhds hp)
  · exact h₂.continuousAt (hO₂.mem_nhds fun h ↦ hp (hts h))

end Move

section Composite

variable (pr : Z → B × I) {ι : Type*} {U : ι → Set B}
  (Φ : ∀ i, I × {z : Z // (pr z).1 ∈ U i ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U i})
  (φ : ι → B → ℝ)

/-- **Composite of shifts, forwards.** Shift by `a φ i` in the tube `Φ i`, for `i` along `l` from
the head.
Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9 (the composite
`h_1 ∘ h_2 ∘ …`; citation not checked against the text). -/
def shiftUp (l : List ι) (a : ℝ) (z : Z) : Z :=
  l.foldl (fun y i ↦ tubeShift pr (Φ i) (φ i) a y) z

/-- **Composite of shifts, backwards.** Shift by `-a φ i` in the tube `Φ i`, for `i` along `l`
from the end.
Source: `shiftUp`, read backwards. -/
def shiftDown (l : List ι) (a : ℝ) (z : Z) : Z :=
  l.foldr (fun i y ↦ tubeShift pr (Φ i) (φ i) (-a) y) z

theorem shiftUp_cons (i : ι) (l : List ι) (a : ℝ) (z : Z) :
    shiftUp pr Φ φ (i :: l) a z = shiftUp pr Φ φ l a (tubeShift pr (Φ i) (φ i) a z) := rfl

theorem shiftDown_cons (i : ι) (l : List ι) (a : ℝ) (z : Z) :
    shiftDown pr Φ φ (i :: l) a z = tubeShift pr (Φ i) (φ i) (-a) (shiftDown pr Φ φ l a z) := rfl

theorem sum_map_nonneg (hnn : ∀ i b, 0 ≤ φ i b) (l : List ι) (b : B) :
    0 ≤ (l.map fun i ↦ φ i b).sum :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact hnn j b

variable (hΦ : ∀ i t z, pr (Φ i (t, z)) = ((pr z.1).1, t)) (hφ : ∀ i b, φ i b ≠ 0 → b ∈ U i)
include hΦ hφ

theorem shiftUp_fst (l : List ι) (a : ℝ) (z : Z) : (pr (shiftUp pr Φ φ l a z)).1 = (pr z).1 := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => rw [shiftUp_cons, ih, tubeShift_fst pr (Φ i) (hΦ i) (hφ i)]

theorem shiftDown_fst (l : List ι) (a : ℝ) (z : Z) :
    (pr (shiftDown pr Φ φ l a z)).1 = (pr z).1 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [shiftDown_cons, tubeShift_fst pr (Φ i) (hΦ i) (hφ i), ih]

theorem shiftUp_snd (hnn : ∀ i b, 0 ≤ φ i b) (l : List ι) {a : ℝ} (ha : 0 ≤ a) (z : Z)
    (h : ((pr z).2 : ℝ) + a * (l.map fun i ↦ φ i (pr z).1).sum ≤ 1) :
    ((pr (shiftUp pr Φ φ l a z)).2 : ℝ) = (pr z).2 + a * (l.map fun i ↦ φ i (pr z).1).sum := by
  induction l generalizing z with
  | nil => simp [shiftUp]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons] at h ⊢
    have hl := mul_nonneg ha (sum_map_nonneg φ hnn l (pr z).1)
    have hi := mul_nonneg ha (hnn i (pr z).1)
    have h0 : 0 ≤ ((pr z).2 : ℝ) + a * φ i (pr z).1 := by linarith [unitInterval.nonneg (pr z).2]
    have h1 : ((pr z).2 : ℝ) + a * φ i (pr z).1 ≤ 1 := by linarith
    have e1 := tubeShift_fst pr (Φ i) (hΦ i) (hφ i) a z
    have e2 := tubeShift_snd pr (Φ i) (hΦ i) (hφ i) a z h0 h1
    rw [shiftUp_cons, ih (tubeShift pr (Φ i) (φ i) a z) (by rw [e1, e2]; linarith), e1, e2]
    ring

theorem shiftDown_snd (hnn : ∀ i b, 0 ≤ φ i b) (l : List ι) {a : ℝ} (ha : 0 ≤ a) (z : Z)
    (h : a * (l.map fun i ↦ φ i (pr z).1).sum ≤ (pr z).2) :
    ((pr (shiftDown pr Φ φ l a z)).2 : ℝ) = (pr z).2 - a * (l.map fun i ↦ φ i (pr z).1).sum := by
  induction l with
  | nil => simp [shiftDown]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons] at h ⊢
    have hl := mul_nonneg ha (sum_map_nonneg φ hnn l (pr z).1)
    have hi := mul_nonneg ha (hnn i (pr z).1)
    have e := ih (by linarith)
    have f := shiftDown_fst pr Φ φ hΦ hφ l a z
    have h0 : 0 ≤ ((pr (shiftDown pr Φ φ l a z)).2 : ℝ) +
        -a * φ i (pr (shiftDown pr Φ φ l a z)).1 := by
      rw [e, f]; linarith
    have h1 : ((pr (shiftDown pr Φ φ l a z)).2 : ℝ) +
        -a * φ i (pr (shiftDown pr Φ φ l a z)).1 ≤ 1 := by
      rw [e, f]; linarith [unitInterval.le_one (pr z).2]
    rw [shiftDown_cons, tubeShift_snd pr (Φ i) (hΦ i) (hφ i) (-a) _ h0 h1, e, f]
    ring

/-- **Backwards undoes forwards.** For `a ≥ 0`, if the times stay at most `1`, the backward
composite undoes the forward one.
Source: `tubeShift_neg_tubeShift`, by induction on the list. -/
theorem shiftDown_shiftUp (hnn : ∀ i b, 0 ≤ φ i b) (l : List ι) {a : ℝ} (ha : 0 ≤ a) (z : Z)
    (h : ((pr z).2 : ℝ) + a * (l.map fun i ↦ φ i (pr z).1).sum ≤ 1) :
    shiftDown pr Φ φ l a (shiftUp pr Φ φ l a z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons] at h
    have hl := mul_nonneg ha (sum_map_nonneg φ hnn l (pr z).1)
    have hi := mul_nonneg ha (hnn i (pr z).1)
    have h0 : 0 ≤ ((pr z).2 : ℝ) + a * φ i (pr z).1 := by linarith [unitInterval.nonneg (pr z).2]
    have h1 : ((pr z).2 : ℝ) + a * φ i (pr z).1 ≤ 1 := by linarith
    have e1 := tubeShift_fst pr (Φ i) (hΦ i) (hφ i) a z
    have e2 := tubeShift_snd pr (Φ i) (hΦ i) (hφ i) a z h0 h1
    rw [shiftUp_cons, shiftDown_cons,
      ih (tubeShift pr (Φ i) (φ i) a z) (by rw [e1, e2]; linarith)]
    exact tubeShift_neg_tubeShift pr (Φ i) (hΦ i) (hφ i) a z h0 h1

/-- **Forwards undoes backwards.** For `a ≥ 0`, if the times stay at least `0`, the forward
composite undoes the backward one.
Source: `tubeShift_neg_tubeShift` at `-a`, by induction on the list. -/
theorem shiftUp_shiftDown (hnn : ∀ i b, 0 ≤ φ i b) (l : List ι) {a : ℝ} (ha : 0 ≤ a) (z : Z)
    (h : a * (l.map fun i ↦ φ i (pr z).1).sum ≤ (pr z).2) :
    shiftUp pr Φ φ l a (shiftDown pr Φ φ l a z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons] at h
    have hl := mul_nonneg ha (sum_map_nonneg φ hnn l (pr z).1)
    have hi := mul_nonneg ha (hnn i (pr z).1)
    have e := shiftDown_snd pr Φ φ hΦ hφ hnn l ha z (by linarith)
    have f := shiftDown_fst pr Φ φ hΦ hφ l a z
    have h0 : 0 ≤ ((pr (shiftDown pr Φ φ l a z)).2 : ℝ) +
        -a * φ i (pr (shiftDown pr Φ φ l a z)).1 := by
      rw [e, f]; linarith
    have h1 : ((pr (shiftDown pr Φ φ l a z)).2 : ℝ) +
        -a * φ i (pr (shiftDown pr Φ φ l a z)).1 ≤ 1 := by
      rw [e, f]; linarith [unitInterval.le_one (pr z).2]
    have key := tubeShift_neg_tubeShift pr (Φ i) (hΦ i) (hφ i) (-a) _ h0 h1
    rw [neg_neg] at key
    rw [shiftDown_cons, shiftUp_cons, key]
    exact ih z (by linarith)

/-- **Indices of weight zero do not move points.** Over `b`, the forward composite along `l` equals
the one along the indices of `l` whose weight at `b` is nonzero.
Source: `tubeShift_of_eq_zero`, by induction on the list. -/
theorem shiftUp_filter (l : List ι) (a : ℝ) (b : B) (z : Z) (hz : (pr z).1 = b) :
    shiftUp pr Φ φ l a z = shiftUp pr Φ φ (l.filter fun i ↦ φ i b ≠ 0) a z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : φ i b = 0
    · have hf : (i :: l).filter (fun j ↦ φ j b ≠ 0) = l.filter (fun j ↦ φ j b ≠ 0) :=
        List.filter_cons_of_neg (by simpa using hi)
      have hiz : φ i (pr z).1 = 0 := by rw [hz]; exact hi
      rw [hf, shiftUp_cons, tubeShift_of_eq_zero pr (Φ i) (hΦ i) (φ := φ i) (z := z) a hiz]
      exact ih z hz
    · have hf : (i :: l).filter (fun j ↦ φ j b ≠ 0) = i :: l.filter (fun j ↦ φ j b ≠ 0) :=
        List.filter_cons_of_pos (by simpa using hi)
      rw [hf, shiftUp_cons, shiftUp_cons]
      exact ih _ (by rw [tubeShift_fst pr (Φ i) (hΦ i) (hφ i), hz])

/-- **Indices of weight zero do not move points, backwards.**
Source: `tubeShift_of_eq_zero`, by induction on the list. -/
theorem shiftDown_filter (l : List ι) (a : ℝ) (z : Z) :
    shiftDown pr Φ φ l a z = shiftDown pr Φ φ (l.filter fun i ↦ φ i (pr z).1 ≠ 0) a z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : φ i (pr z).1 = 0
    · have hf : (i :: l).filter (fun j ↦ φ j (pr z).1 ≠ 0) = l.filter (fun j ↦ φ j (pr z).1 ≠ 0) :=
        List.filter_cons_of_neg (by simpa using hi)
      have hiz : φ i (pr (shiftDown pr Φ φ l a z)).1 = 0 := by
        rw [shiftDown_fst pr Φ φ hΦ hφ]; exact hi
      rw [hf, shiftDown_cons, ← ih, tubeShift_of_eq_zero pr (Φ i) (hΦ i) (-a) hiz]
    · have hf : (i :: l).filter (fun j ↦ φ j (pr z).1 ≠ 0) =
          i :: l.filter (fun j ↦ φ j (pr z).1 ≠ 0) :=
        List.filter_cons_of_pos (by simpa using hi)
      rw [hf, shiftDown_cons, shiftDown_cons, ih]

omit hΦ hφ in
/-- **Continuity of a forward composite along a fixed list.**
Source: `continuous_tubeShift`, by induction on the list. -/
theorem continuous_shiftUp [TopologicalSpace B] (hpr : Continuous pr) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ i, Continuous (φ i)) (hts : ∀ i, tsupport (φ i) ⊆ U i)
    (hΦ : ∀ i t z, pr (Φ i (t, z)) = ((pr z.1).1, t)) (l : List ι) {X : Type*}
    [TopologicalSpace X] {a : X → ℝ} {z : X → Z} (ha : Continuous a) (hz : Continuous z) :
    Continuous fun x ↦ shiftUp pr Φ φ l (a x) (z x) := by
  induction l generalizing z with
  | nil => exact hz
  | cons i l ih =>
    exact ih ((continuous_tubeShift pr (Φ i) hpr (hU i) (hc i) (hts i) (hΦ i)).comp
      (ha.prodMk hz))

omit hΦ hφ in
/-- **Continuity of a backward composite along a fixed list.**
Source: `continuous_tubeShift`, by induction on the list. -/
theorem continuous_shiftDown [TopologicalSpace B] (hpr : Continuous pr) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ i, Continuous (φ i)) (hts : ∀ i, tsupport (φ i) ⊆ U i)
    (hΦ : ∀ i t z, pr (Φ i (t, z)) = ((pr z.1).1, t)) (l : List ι) {X : Type*}
    [TopologicalSpace X] {a : X → ℝ} {z : X → Z} (ha : Continuous a) (hz : Continuous z) :
    Continuous fun x ↦ shiftDown pr Φ φ l (a x) (z x) := by
  induction l with
  | nil => exact hz
  | cons i l ih =>
    exact (continuous_tubeShift pr (Φ i) hpr (hU i) (hc i) (hts i) (hΦ i)).comp
      (ha.neg.prodMk ih)

end Composite

section SortFilter

variable {ι : Type*} [LinearOrder ι]

/-- **Filtering sorted lists.** Two sorted finsets that contain every index satisfying `p` have the
same filtered sorted lists.
Source: Mathlib `List.Perm.eq_of_pairwise'`, `List.perm_ext_iff_of_nodup`. -/
theorem sort_filter_eq (s t : Finset ι) (p : ι → Bool) (hs : ∀ i, p i → i ∈ s)
    (ht : ∀ i, p i → i ∈ t) :
    (s.sort (· ≤ ·)).filter p = (t.sort (· ≤ ·)).filter p := by
  refine List.Perm.eq_of_pairwise' ((s.pairwise_sort (· ≤ ·)).filter p)
    ((t.pairwise_sort (· ≤ ·)).filter p)
    ((List.perm_ext_iff_of_nodup ((s.sort_nodup (· ≤ ·)).filter p)
      ((t.sort_nodup (· ≤ ·)).filter p)).2 fun i ↦ ?_)
  simp only [List.mem_filter, Finset.mem_sort]
  exact ⟨fun h ↦ ⟨ht i h.2, h.2⟩, fun h ↦ ⟨hs i h.2, h.2⟩⟩

theorem sum_sort (s : Finset ι) (f : ι → ℝ) : ((s.sort (· ≤ ·)).map f).sum = ∑ i ∈ s, f i := by
  rw [← List.sum_toFinset f (s.sort_nodup (· ≤ ·)), Finset.sort_toFinset]

end SortFilter

section Global

variable [TopologicalSpace B] {ι : Type*} [LinearOrder ι]

/-- **The weights of a partition of unity, as functions.**
Source: Mathlib `PartitionOfUnity`. -/
def weights (ρ : PartitionOfUnity ι B) : ι → B → ℝ := fun i ↦ ρ i

/-- **The active indices at `b`, sorted.** The indices whose weight is nonzero at `b`.
Source: Mathlib `PartitionOfUnity.finsupport`. -/
def activeList (ρ : PartitionOfUnity ι B) (b : B) : List ι := (ρ.finsupport b).sort (· ≤ ·)

theorem sum_activeList (ρ : PartitionOfUnity ι B) (b : B) :
    ((activeList ρ b).map fun i ↦ weights ρ i b).sum = 1 := by
  rw [activeList, sum_sort]
  exact ρ.sum_finsupport (mem_univ b)

theorem activeList_filter (ρ : PartitionOfUnity ι B) {I₀ : Finset ι} {b : B}
    (hI : ∀ i, weights ρ i b ≠ 0 → i ∈ I₀) :
    (activeList ρ b).filter (fun i ↦ weights ρ i b ≠ 0) =
      (I₀.sort (· ≤ ·)).filter (fun i ↦ weights ρ i b ≠ 0) :=
  sort_filter_eq _ _ _
    (fun i hi ↦ (ρ.mem_finsupport b).2 (of_decide_eq_true hi : weights ρ i b ≠ 0))
    (fun i hi ↦ hI i (of_decide_eq_true hi : weights ρ i b ≠ 0))

variable (pr : Z → B × I) {U : ι → Set B}
  (Φ : ∀ i, I × {z : Z // (pr z).1 ∈ U i ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U i})

/-- **(b₁.ii) from a partition of unity.** Given tubes `Φ i` over open `U i` and a partition of
unity `ρ` subordinate to `U`, `(t, y) ↦ shiftUp (activeList ρ b) t y` is a homeomorphism
`[0, 1] × pr⁻¹(B × {0}) ≃ₜ Z` over `B × [0, 1]`.
Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9 (composition
over a locally finite partition of unity; citation not checked against the text). -/
theorem exists_homeomorph_of_partition (hpr : Continuous pr) (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i t z, pr (Φ i (t, z)) = ((pr z.1).1, t)) (ρ : PartitionOfUnity ι B)
    (hρ : ρ.IsSubordinate U) :
    ∃ G : I × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z, ∀ t z, pr (G (t, z)) = ((pr z.1).1, t) := by
  have hφ : ∀ i b, weights ρ i b ≠ 0 → b ∈ U i := fun i b h ↦ hρ i (subset_tsupport _ h)
  have hnn : ∀ i b, 0 ≤ weights ρ i b := fun i b ↦ ρ.nonneg i b
  have hc : ∀ i, Continuous (weights ρ i) := fun i ↦ (ρ i).continuous
  have hts : ∀ i, tsupport (weights ρ i) ⊆ U i := hρ
  let F : I × (fun z ↦ (pr z).2) ⁻¹' {0} → Z := fun p ↦
    shiftUp pr Φ (weights ρ) (activeList ρ (pr p.2.1).1) p.1 p.2.1
  let D : Z → Z := fun z ↦ shiftDown pr Φ (weights ρ) (activeList ρ (pr z).1) (pr z).2 z
  have hzero : ∀ p : I × (fun z ↦ (pr z).2) ⁻¹' {0}, ((pr p.2.1).2 : ℝ) = 0 := fun p ↦ by
    have h : (pr p.2.1).2 = 0 := p.2.2
    exact congrArg Subtype.val h
  have hFpr : ∀ p, pr (F p) = ((pr p.2.1).1, p.1) := fun p ↦ by
    have hle : ((pr p.2.1).2 : ℝ) +
        (p.1 : ℝ) * ((activeList ρ (pr p.2.1).1).map fun i ↦ weights ρ i (pr p.2.1).1).sum ≤ 1 := by
      rw [sum_activeList, hzero p, mul_one, zero_add]
      exact unitInterval.le_one p.1
    refine Prod.ext (shiftUp_fst pr Φ (weights ρ) hΦ hφ _ _ _) (Subtype.ext ?_)
    show ((pr (shiftUp pr Φ (weights ρ) (activeList ρ (pr p.2.1).1) p.1 p.2.1)).2 : ℝ) = p.1
    rw [shiftUp_snd pr Φ (weights ρ) hΦ hφ hnn _ (unitInterval.nonneg p.1) _ hle, sum_activeList,
      hzero p, mul_one, zero_add]
  have hD1 : ∀ z, (pr (D z)).1 = (pr z).1 := fun z ↦ shiftDown_fst pr Φ (weights ρ) hΦ hφ _ _ _
  have hDle : ∀ z, ((pr z).2 : ℝ) *
      ((activeList ρ (pr z).1).map fun i ↦ weights ρ i (pr z).1).sum ≤ (pr z).2 := fun z ↦ by
    rw [sum_activeList, mul_one]
  have hD0 : ∀ z, D z ∈ (fun z ↦ (pr z).2) ⁻¹' {0} := fun z ↦ by
    have h : ((pr (D z)).2 : ℝ) = 0 := by
      show ((pr (shiftDown pr Φ (weights ρ) (activeList ρ (pr z).1) (pr z).2 z)).2 : ℝ) = 0
      rw [shiftDown_snd pr Φ (weights ρ) hΦ hφ hnn _ (unitInterval.nonneg _) z (hDle z),
        sum_activeList, mul_one, sub_self]
    exact (Subtype.ext h : (pr (D z)).2 = 0)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun p₀ ↦ by
    obtain ⟨I₀, hI₀⟩ := ρ.exists_finset_nhds (pr p₀.2.1).1
    have hq : Continuous fun p : I × (fun z ↦ (pr z).2) ⁻¹' {0} ↦ (pr p.2.1).1 :=
      continuous_fst.comp (hpr.comp (continuous_subtype_val.comp continuous_snd))
    have hg : Continuous fun p : I × (fun z ↦ (pr z).2) ⁻¹' {0} ↦
        shiftUp pr Φ (weights ρ) (I₀.sort (· ≤ ·)) p.1 p.2.1 :=
      continuous_shiftUp pr Φ (weights ρ) hpr hU hc hts hΦ _
        (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
    refine hg.continuousAt.congr ((hq.tendsto p₀).eventually hI₀ |>.mono fun p hp ↦ ?_)
    show shiftUp pr Φ (weights ρ) (I₀.sort (· ≤ ·)) p.1 p.2.1 =
      shiftUp pr Φ (weights ρ) (activeList ρ (pr p.2.1).1) p.1 p.2.1
    rw [shiftUp_filter pr Φ (weights ρ) hΦ hφ (activeList ρ (pr p.2.1).1) p.1 _ p.2.1 rfl,
      shiftUp_filter pr Φ (weights ρ) hΦ hφ (I₀.sort (· ≤ ·)) p.1 _ p.2.1 rfl,
      activeList_filter ρ (I₀ := I₀) (b := (pr p.2.1).1) fun i hi ↦ hp.2 hi]
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun z₀ ↦ by
    obtain ⟨I₀, hI₀⟩ := ρ.exists_finset_nhds (pr z₀).1
    have hg : Continuous fun z ↦ shiftDown pr Φ (weights ρ) (I₀.sort (· ≤ ·)) (pr z).2 z :=
      continuous_shiftDown pr Φ (weights ρ) hpr hU hc hts hΦ _
        (continuous_subtype_val.comp (continuous_snd.comp hpr)) continuous_id
    refine hg.continuousAt.congr (((continuous_fst.comp hpr).tendsto z₀).eventually hI₀ |>.mono
      fun z hz ↦ ?_)
    show shiftDown pr Φ (weights ρ) (I₀.sort (· ≤ ·)) (pr z).2 z =
      shiftDown pr Φ (weights ρ) (activeList ρ (pr z).1) (pr z).2 z
    rw [shiftDown_filter pr Φ (weights ρ) hΦ hφ (activeList ρ (pr z).1),
      shiftDown_filter pr Φ (weights ρ) hΦ hφ (I₀.sort (· ≤ ·)),
      activeList_filter ρ (I₀ := I₀) (b := (pr z).1) fun i hi ↦ hz.2 hi]
  refine ⟨{
    toFun := F
    invFun := fun z ↦ ((pr z).2, ⟨D z, hD0 z⟩)
    left_inv := fun p ↦ ?_
    right_inv := fun z ↦ ?_
    continuous_toFun := hFc
    continuous_invFun := (continuous_snd.comp hpr).prodMk (hDc.subtype_mk hD0) },
    fun t z ↦ hFpr (t, z)⟩
  · have hp := hFpr p
    refine Prod.ext (congrArg Prod.snd hp) (Subtype.ext ?_)
    show shiftDown pr Φ (weights ρ) (activeList ρ (pr (F p)).1) (pr (F p)).2 (F p) = p.2.1
    rw [hp]
    dsimp only
    refine shiftDown_shiftUp pr Φ (weights ρ) hΦ hφ hnn _ (unitInterval.nonneg p.1) p.2.1 ?_
    rw [sum_activeList, hzero p, mul_one, zero_add]
    exact unitInterval.le_one p.1
  · show shiftUp pr Φ (weights ρ) (activeList ρ (pr (D z)).1) (pr z).2 (D z) = z
    rw [hD1 z]
    exact shiftUp_shiftDown pr Φ (weights ρ) hΦ hφ hnn _ (unitInterval.nonneg _) z (hDle z)

end Global

/-- **(b₁.ii) Gluing tubes over a paracompact base.** For continuous `pr : Z → B × [0, 1]` with `B`
paracompact Hausdorff, if every `b` has an open `U ∋ b` over which `Z` is `[0, 1]` times its part
over `U × {0}`, then `Z` is homeomorphic over `B × [0, 1]` to `[0, 1]` times its part over
`B × {0}`. A partition of unity subordinate to the tubes (Mathlib
`PartitionOfUnity.exists_isSubordinate`; `B` is normal) and a well-order on `B` as index set feed
`exists_homeomorph_of_partition`. Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9,
proof of Theorem 9.9 (citation not checked against the text). -/
theorem exists_homeomorph_of_tubes [TopologicalSpace B] [ParacompactSpace B] [T2Space B]
    (pr : Z → B × I) (hpr : Continuous pr)
    (htube : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ Φ : I × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U},
        ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) :
    ∃ Φ : I × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z, ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) := by
  choose U hU hbU Φ hΦ using htube
  let _ : LinearOrder B := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU
    fun b _ ↦ mem_iUnion.2 ⟨b, hbU b⟩
  exact exists_homeomorph_of_partition pr Φ hpr hU hΦ ρ hρ

end HodgeLean.Foundations.Library.Families.BundleGlue
