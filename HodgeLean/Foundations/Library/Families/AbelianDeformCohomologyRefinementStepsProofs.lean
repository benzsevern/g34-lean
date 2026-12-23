module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyChartPrismDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

/-! Proof targets for the signed prism and restriction to an affine subcover. -/

public section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.CategoryTheory.CechComplex (inter π lift lift_comp_π d_comp_π interMap)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

section ChartPrism

/-! ### The telescoping identity behind the prism -/

private theorem sum_rect_succ {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (p q : ℕ) :
    ∑ t ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1), f t i =
      (∑ t ∈ Finset.range p, ∑ i ∈ Finset.range q, f t i) + ∑ t ∈ Finset.range p, f t q +
        ∑ i ∈ Finset.range (q + 1), f p i := by
  rw [Finset.sum_range_succ (fun t => ∑ i ∈ Finset.range (q + 1), f t i) p,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => Finset.sum_range_succ (f t) q

/-- The prism identity for an arbitrary family of face values: the faces of the
mixed simplices cancel in pairs, except the two faces of each simplex that omit
a copy of its repeated vertex, and those telescope. -/
private theorem prismSum_telescope {M : Type*} [AddCommGroup M] (P Q : ℕ → ℕ → M)
    (m : ℕ → M) (n : ℕ)
    (h₁ : ∀ t i, i ≤ t → t < n → P (t + 1) i = Q i t)
    (h₂ : ∀ t, t ≤ n → P t t = m t)
    (h₃ : ∀ t, t ≤ n → P t (t + 1) = m (t + 1))
    (h₄ : ∀ t i, t < i → i ≤ n → P t (i + 1) = Q i t) :
    (∑ t ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ (t + i) • P t i) +
      ∑ i ∈ Finset.range (n + 1), ∑ t ∈ Finset.range n, (-1 : ℤ) ^ (i + t) • Q i t =
      m 0 - m (n + 1) := by
  induction n with
  | zero =>
    have e₀ : P 0 0 = m 0 := h₂ 0 le_rfl
    have e₁ : P 0 1 = m 1 := h₃ 0 le_rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, pow_zero,
      pow_one, one_smul, neg_smul, e₀, e₁, sub_eq_add_neg]
  | succ n ih =>
    have ih' := ih (fun t i hi ht => h₁ t i hi (by omega)) (fun t ht => h₂ t (by omega))
      (fun t ht => h₃ t (by omega)) (fun t i hi hi' => h₄ t i hi (by omega))
    have row : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 + i) • P (n + 1) i =
        -∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (i + n) • Q i n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h₁ n i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (Nat.lt_succ_self n),
        show n + 1 + i = i + n + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    have col : ∑ t ∈ Finset.range (n + 1), (-1 : ℤ) ^ (t + (n + 2)) • P t (n + 2) =
        -∑ t ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 + t) • Q (n + 1) t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [(h₄ t (n + 1) (Finset.mem_range.mp ht) le_rfl : P t (n + 2) = Q (n + 1) t),
        show t + (n + 2) = n + 1 + t + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    have diag₁ : (-1 : ℤ) ^ (n + 1 + (n + 1)) • P (n + 1) (n + 1) = m (n + 1) := by
      rw [h₂ (n + 1) le_rfl, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul,
        neg_one_sq, one_pow, one_smul]
    have diag₂ : (-1 : ℤ) ^ (n + 1 + (n + 2)) • P (n + 1) (n + 2) = -m (n + 2) := by
      rw [(h₃ (n + 1) le_rfl : P (n + 1) (n + 2) = m (n + 2)),
        show n + 1 + (n + 2) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul, neg_smul, one_smul]
    show (∑ t ∈ Finset.range (n + 1 + 1), ∑ i ∈ Finset.range (n + 2 + 1),
        (-1 : ℤ) ^ (t + i) • P t i) +
      ∑ i ∈ Finset.range (n + 1 + 1), ∑ t ∈ Finset.range (n + 1), (-1 : ℤ) ^ (i + t) • Q i t =
      m 0 - m (n + 2)
    rw [sum_rect_succ (fun t i => (-1 : ℤ) ^ (t + i) • P t i) (n + 1) (n + 2),
      sum_rect_succ (fun i t => (-1 : ℤ) ^ (i + t) • Q i t) (n + 1) n,
      Finset.sum_range_succ (fun i => (-1 : ℤ) ^ (n + 1 + i) • P (n + 1) i) (n + 2),
      Finset.sum_range_succ (fun i => (-1 : ℤ) ^ (n + 1 + i) • P (n + 1) i) (n + 1),
      row, col, diag₁, diag₂]
    rw [sub_eq_iff_eq_add.mp ih'.symm]
    abel

private theorem sum_fin_fin_eq_range {M : Type*} [AddCommMonoid M] (p q : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ t : Fin p, ∑ i : Fin q, f t i = ∑ t ∈ Finset.range p, ∑ i ∈ Finset.range q, f t i := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => ∑ i ∈ Finset.range q, f t i) p]
  exact Finset.sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range (f t) q

private theorem prismSum_fin {M : Type*} [AddCommGroup M] (P Q : ℕ → ℕ → M)
    (m : ℕ → M) (n : ℕ)
    (h₁ : ∀ t i, i ≤ t → t < n → P (t + 1) i = Q i t)
    (h₂ : ∀ t, t ≤ n → P t t = m t)
    (h₃ : ∀ t, t ≤ n → P t (t + 1) = m (t + 1))
    (h₄ : ∀ t i, t < i → i ≤ n → P t (i + 1) = Q i t) :
    (∑ t : Fin (n + 1), ∑ i : Fin (n + 2), (-1 : ℤ) ^ ((t : ℕ) + (i : ℕ)) • P t i) +
      ∑ i : Fin (n + 1), ∑ t : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (t : ℕ)) • Q i t =
      m 0 - m (n + 1) :=
  (congrArg₂ (· + ·)
      (sum_fin_fin_eq_range (n + 1) (n + 2) fun t i => (-1 : ℤ) ^ (t + i) • P t i)
      (sum_fin_fin_eq_range (n + 1) n fun i t => (-1 : ℤ) ^ (i + t) • Q i t)).trans
    (prismSum_telescope P Q m n h₁ h₂ h₃ h₄)

private theorem prismSum_fin_zero {M : Type*} [AddCommGroup M] (P : ℕ → ℕ → M) (m : ℕ → M)
    (h₂ : P 0 0 = m 0) (h₃ : P 0 1 = m 1) :
    ∑ t : Fin (0 + 1), ∑ i : Fin (0 + 2), (-1 : ℤ) ^ ((t : ℕ) + (i : ℕ)) • P t i =
      m 0 - m (0 + 1) := by
  have h := prismSum_telescope P (fun _ _ => 0) m 0
    (fun _ _ _ ht => absurd ht (Nat.not_lt_zero _))
    (fun t ht => by rw [Nat.le_zero.mp ht]; exact h₂)
    (fun t ht => by rw [Nat.le_zero.mp ht]; exact h₃)
    (fun _ _ hti hi => absurd hti (by omega))
  simp only [smul_zero, Finset.sum_const_zero, add_zero] at h
  exact (sum_fin_fin_eq_range (0 + 1) (0 + 2) fun t i => (-1 : ℤ) ^ (t + i) • P t i).trans h

/-! ### Index bookkeeping for the mixed chart tuples -/

private theorem val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
  by_cases h : (i : ℕ) < p
  · rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr h), if_pos h, Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc p i (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega)),
      if_neg h, Fin.val_succ]

private theorem val_predAbove_eq {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else i := by
  by_cases h : (p : ℕ) < i
  · rw [Fin.predAbove_of_castSucc_lt p i (Fin.lt_def.mpr h), if_pos h, Fin.val_pred]
  · rw [Fin.predAbove_of_le_castSucc p i (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega)),
      if_neg h, Fin.coe_castPred]

/-- The mixed chart tuple of the prism summand at position `t`. -/
private abbrev prismTuple {I J : Type u} (first second : I → J) {n : ℕ} (t : Fin (n + 1))
    (s : Fin (n + 1) → I) : Fin (n + 2) → J :=
  chartPrismTuple first second (SimplexCategory.σ t) (SimplexCategory.toMk₁ t.castSucc.succ) s

private theorem prismTuple_apply {I J : Type u} (first second : I → J) {n : ℕ}
    (t : Fin (n + 1)) (s : Fin (n + 1) → I) (v : Fin (n + 2)) :
    prismTuple first second t s v =
      if (v : ℕ) ≤ t then first (s (t.predAbove v)) else second (s (t.predAbove v)) := by
  change (if (if v.castSucc < t.castSucc.succ then (0 : Fin 2) else 1) = 0 then
      first (s (t.predAbove v)) else second (s (t.predAbove v))) = _
  by_cases hv : (v : ℕ) ≤ t
  · have hlt : v.castSucc < t.castSucc.succ := by
      rw [Fin.lt_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [if_pos hlt, if_pos hv]
    exact if_pos rfl
  · have hlt : ¬ v.castSucc < t.castSucc.succ := by
      rw [Fin.lt_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [if_neg hlt, if_neg hv]
    exact if_neg (by decide)

/-- The tuple taking its first `k` charts from the first assignment. -/
private def mixTuple {I J : Type u} (first second : I → J) {n : ℕ} (k : ℕ)
    (s : Fin (n + 1) → I) : Fin (n + 1) → J :=
  fun v => if (v : ℕ) < k then first (s v) else second (s v)

private theorem mixTuple_zero {I J : Type u} (first second : I → J) {n : ℕ}
    (s : Fin (n + 1) → I) : mixTuple first second 0 s = second ∘ s := by
  funext v
  exact if_neg (Nat.not_lt_zero _)

private theorem mixTuple_last {I J : Type u} (first second : I → J) {n : ℕ}
    (s : Fin (n + 1) → I) : mixTuple first second (n + 1) s = first ∘ s := by
  funext v
  exact if_pos v.isLt

/-! ### Pulling back coordinates -/

/-- Pullback of sections along an inclusion into a preimage, as a map of section modules. -/
private noncomputable def pullHom {X Y : Over B} (f : Y ⟶ X) {U : X.left.Opens}
    {V : Y.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U) :
    (structureSections X).obj (op U) ⟶ (structureSections Y).obj (op V) :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom Y.hom V
  ModuleCat.ofHom (AbelianDeformMorphism.pullSections f.left f.w h).toLinearMap

private theorem map_pullHom {X Y : Over B} (f : Y ⟶ X) {U U' : X.left.Opens}
    {V : Y.left.Opens} (i : U ⟶ U') (h : V ≤ f.left ⁻¹ᵁ U) :
    (structureSections X).map i.op ≫ pullHom f h =
      pullHom f (h.trans (f.left.preimage_mono (leOfHom i))) := by
  apply ConcreteCategory.hom_ext
  intro a
  change (X.left.presheaf.map i.op ≫ f.left.appLE U V h).hom a =
    (f.left.appLE U' V (h.trans (f.left.preimage_mono (leOfHom i)))).hom a
  rw [Scheme.Hom.map_appLE]

private theorem pullHom_map {X Y : Over B} (f : Y ⟶ X) {U : X.left.Opens}
    {V V' : Y.left.Opens} (j : V' ⟶ V) (h : V ≤ f.left ⁻¹ᵁ U) :
    pullHom f h ≫ (structureSections Y).map j.op = pullHom f ((leOfHom j).trans h) := by
  apply ConcreteCategory.hom_ext
  intro a
  change (f.left.appLE U V h ≫ Y.left.presheaf.map j.op).hom a =
    (f.left.appLE U V' ((leOfHom j).trans h)).hom a
  rw [Scheme.Hom.appLE_map]

open Classical in
/-- The coordinate of a cochain at a coarse tuple, pulled back to a fine intersection,
and zero when the fine intersection does not map into the coarse one. -/
private noncomputable def pullCoord {X Y : Over B} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) {L : Y.left.OrderedAffineCover} (n : ℕ) {m : ℕ}
    (s : Fin (m + 1) → L.ι) (x : Fin (n + 1) → K.ι) :
    (structureCech X K).X n ⟶ (structureSections Y).obj (op (inter L.U s)) :=
  if h : inter L.U s ≤ f.left ⁻¹ᵁ inter K.U x then
    π K.U (structureSections X) n x ≫ pullHom f h else 0

private theorem pullCoord_of_le {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {n m : ℕ} {s : Fin (m + 1) → L.ι} {x : Fin (n + 1) → K.ι}
    (h : inter L.U s ≤ f.left ⁻¹ᵁ inter K.U x) :
    pullCoord f K n s x =
      π (A := ModuleCat.{u} k) K.U (structureSections X) n x ≫ pullHom f h :=
  dif_pos h

private theorem pullCoord_comp_map {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {n m m' : ℕ} (s' : Fin (m' + 1) → L.ι)
    (s : Fin (m + 1) → L.ι) (x : Fin (n + 1) → K.ι) (j : inter L.U s ⟶ inter L.U s')
    (h : inter L.U s' ≤ f.left ⁻¹ᵁ inter K.U x) :
    pullCoord f K n s' x ≫ (structureSections Y).map j.op = pullCoord f K n s x := by
  rw [pullCoord_of_le h, pullCoord_of_le ((leOfHom j).trans h), Category.assoc, pullHom_map]

private theorem d_comp_pullCoord {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (n : ℕ) {m : ℕ} (s : Fin (m + 1) → L.ι)
    (y : Fin (n + 2) → K.ι) (h : inter L.U s ≤ f.left ⁻¹ᵁ inter K.U y) :
    (structureCech X K).d n (n + 1) ≫ pullCoord f K (n + 1) s y =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • pullCoord f K n s (y ∘ i.succAbove) := by
  rw [pullCoord_of_le h, ← Category.assoc, d_comp_π, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, Category.assoc, map_pullHom,
    pullCoord_of_le (h.trans (f.left.preimage_mono (leOfHom (interMap K.U y i.succAbove))))]

private theorem cochain_comp_π {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (n : ℕ) (s : Fin (n + 1) → L.ι) :
    F.cochain.f n ≫ π (A := ModuleCat.{u} k) L.U (structureSections Y) n s =
      pullCoord f K n s (F.chart ∘ s) := by
  rw [pullCoord_of_le (F.tupleMapsTo n s)]
  apply ConcreteCategory.hom_ext
  intro a
  exact F.component_apply n s a

private theorem chartPrismSum_comp_π {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (n : ℕ)
    (s : Fin (n + 1) → L.ι) :
    chartPrismSum F G n ≫ π L.U (structureSections Y) n s =
      -∑ t : Fin (n + 1), ((-1 : ℤ) ^ (t : ℕ)) •
        pullCoord f K (n + 1) s (prismTuple F.chart G.chart t s) := by
  rw [chartPrismSum, Preadditive.neg_comp, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [chartPrismSummand, Preadditive.zsmul_comp, chartPrismMap, lift_comp_π]
  exact congrArg (fun g => ((-1 : ℤ) ^ (t : ℕ)) • g)
    (pullCoord_of_le (x := prismTuple F.chart G.chart t s) (chartPrism_mapsTo F G _ _ s)).symm

/-! ### The face values of the prism -/

/-- The coordinate of the face `i` of the mixed simplex at position `t`. -/
private noncomputable def prismFaceCoord {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ}
    (s : Fin (n + 1) → L.ι) (t i : ℕ) :
    (structureCech X K).X n ⟶ (structureSections Y).obj (op (inter L.U s)) :=
  if h : t < n + 1 ∧ i < n + 2 then
    pullCoord f K n s
      (prismTuple F.chart G.chart (⟨t, h.1⟩ : Fin (n + 1)) s ∘
        Fin.succAbove (⟨i, h.2⟩ : Fin (n + 2)))
  else 0

/-- The coordinate of the mixed simplex at position `t` over the face `i` of the fine tuple. -/
private noncomputable def prismInnerCoord {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {p : ℕ}
    (s : Fin (p + 1 + 1) → L.ι) (i t : ℕ) :
    (structureCech X K).X (p + 1) ⟶ (structureSections Y).obj (op (inter L.U s)) :=
  if h : i < p + 1 + 1 ∧ t < p + 1 then
    pullCoord f K (p + 1) s
      (prismTuple F.chart G.chart (⟨t, h.2⟩ : Fin (p + 1))
        (s ∘ Fin.succAbove (⟨i, h.1⟩ : Fin (p + 1 + 1))))
  else 0

/-- The coordinate at the tuple taking its first `k` charts from `F`. -/
private noncomputable def mixCoord {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ}
    (s : Fin (n + 1) → L.ι) (k : ℕ) :
    (structureCech X K).X n ⟶ (structureSections Y).obj (op (inter L.U s)) :=
  pullCoord f K n s (mixTuple F.chart G.chart k s)

private theorem prismFaceCoord_of_lt {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ}
    (s : Fin (n + 1) → L.ι) (t i : ℕ) (ht : t < n + 1) (hi : i < n + 2) :
    prismFaceCoord F G s t i =
      pullCoord f K n s
        (prismTuple F.chart G.chart (⟨t, ht⟩ : Fin (n + 1)) s ∘
          Fin.succAbove (⟨i, hi⟩ : Fin (n + 2))) := by
  unfold prismFaceCoord
  exact dif_pos ⟨ht, hi⟩

private theorem prismFaceCoord_fin {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ}
    (s : Fin (n + 1) → L.ι) (t : Fin (n + 1)) (i : Fin (n + 2)) :
    prismFaceCoord F G s t i =
      pullCoord f K n s (prismTuple F.chart G.chart t s ∘ i.succAbove) :=
  prismFaceCoord_of_lt F G s t i t.isLt i.isLt

private theorem prismInnerCoord_of_lt {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {p : ℕ}
    (s : Fin (p + 1 + 1) → L.ι) (i t : ℕ) (hi : i < p + 1 + 1) (ht : t < p + 1) :
    prismInnerCoord F G s i t =
      pullCoord f K (p + 1) s
        (prismTuple F.chart G.chart (⟨t, ht⟩ : Fin (p + 1))
          (s ∘ Fin.succAbove (⟨i, hi⟩ : Fin (p + 1 + 1)))) := by
  unfold prismInnerCoord
  exact dif_pos ⟨hi, ht⟩

private theorem prismInnerCoord_fin {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {p : ℕ}
    (s : Fin (p + 1 + 1) → L.ι) (i : Fin (p + 1 + 1)) (t : Fin (p + 1)) :
    prismInnerCoord F G s i t =
      pullCoord f K (p + 1) s (prismTuple F.chart G.chart t (s ∘ i.succAbove)) :=
  prismInnerCoord_of_lt F G s i t i.isLt t.isLt

private theorem mixCoord_zero {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ} (s : Fin (n + 1) → L.ι) :
    mixCoord F G s 0 = pullCoord f K n s (G.chart ∘ s) := by
  rw [mixCoord, mixTuple_zero]

private theorem mixCoord_last {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ} (s : Fin (n + 1) → L.ι) :
    mixCoord F G s (n + 1) = pullCoord f K n s (F.chart ∘ s) := by
  rw [mixCoord, mixTuple_last]

private theorem prismFace_diag {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ} (s : Fin (n + 1) → L.ι)
    (t : ℕ) (ht : t ≤ n) : prismFaceCoord F G s t t = mixCoord F G s t := by
  rw [prismFaceCoord_of_lt F G s t t (by omega) (by omega), mixCoord]
  congr 1
  funext v
  simp only [Function.comp_apply, prismTuple_apply, mixTuple, val_succAbove_eq, Fin.val_mk]
  split_ifs <;> first
    | omega
    | (congr 2 <;> apply Fin.ext <;> simp only [val_predAbove_eq, val_succAbove_eq, Fin.val_mk] <;>
        (try split_ifs) <;> omega)

private theorem prismFace_next {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {n : ℕ} (s : Fin (n + 1) → L.ι)
    (t : ℕ) (ht : t ≤ n) : prismFaceCoord F G s t (t + 1) = mixCoord F G s (t + 1) := by
  rw [prismFaceCoord_of_lt F G s t (t + 1) (by omega) (by omega), mixCoord]
  congr 1
  funext v
  simp only [Function.comp_apply, prismTuple_apply, mixTuple, val_succAbove_eq, Fin.val_mk]
  split_ifs <;> first
    | omega
    | (congr 2 <;> apply Fin.ext <;> simp only [val_predAbove_eq, val_succAbove_eq, Fin.val_mk] <;>
        (try split_ifs) <;> omega)

private theorem prismFace_low {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {p : ℕ} (s : Fin (p + 1 + 1) → L.ι)
    (t i : ℕ) (hit : i ≤ t) (ht : t < p + 1) :
    prismFaceCoord F G s (t + 1) i = prismInnerCoord F G s i t := by
  rw [prismFaceCoord_of_lt F G s (t + 1) i (by omega) (by omega),
    prismInnerCoord_of_lt F G s i t (by omega) ht]
  congr 1
  funext v
  simp only [Function.comp_apply, prismTuple_apply, val_succAbove_eq, Fin.val_mk]
  split_ifs <;> first
    | omega
    | (congr 2 <;> apply Fin.ext <;> simp only [val_predAbove_eq, val_succAbove_eq, Fin.val_mk] <;>
        (try split_ifs) <;> omega)

private theorem prismFace_high {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) {p : ℕ} (s : Fin (p + 1 + 1) → L.ι)
    (t i : ℕ) (hti : t < i) (hi : i ≤ p + 1) :
    prismFaceCoord F G s t (i + 1) = prismInnerCoord F G s i t := by
  rw [prismFaceCoord_of_lt F G s t (i + 1) (by omega) (by omega),
    prismInnerCoord_of_lt F G s i t (by omega) (by omega)]
  congr 1
  funext v
  simp only [Function.comp_apply, prismTuple_apply, val_succAbove_eq, Fin.val_mk]
  split_ifs <;> first
    | omega
    | (congr 2 <;> apply Fin.ext <;> simp only [val_predAbove_eq, val_succAbove_eq, Fin.val_mk] <;>
        (try split_ifs) <;> omega)

/-! ### The two halves of the homotopy -/

private theorem dNext_comp_π {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (n : ℕ) (s : Fin (n + 1) → L.ι) :
    dNext (C := structureCech X K) (D := structureCech Y L) n (structureCech_chartPrism F G) ≫
        π L.U (structureSections Y) n s =
      -∑ t : Fin (n + 1), ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ ((t : ℕ) + (i : ℕ)) • prismFaceCoord F G s t i := by
  rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl), structureCech_chartPrism,
    dif_pos (rfl : n + 1 = n + 1), eqToHom_refl, Category.id_comp, Category.assoc,
    chartPrismSum_comp_π, Preadditive.comp_neg, Preadditive.comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.comp_zsmul,
    d_comp_pullCoord n s (prismTuple F.chart G.chart t s) (chartPrism_mapsTo F G _ _ s),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← pow_add, prismFaceCoord_fin]

private theorem prevD_comp_π {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (p : ℕ) (s : Fin (p + 1 + 1) → L.ι) :
    prevD (C := structureCech X K) (D := structureCech Y L) (p + 1)
        (structureCech_chartPrism F G) ≫ π L.U (structureSections Y) (p + 1) s =
      -∑ i : Fin (p + 1 + 1), ∑ t : Fin (p + 1),
        (-1 : ℤ) ^ ((i : ℕ) + (t : ℕ)) • prismInnerCoord F G s i t := by
  rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl), structureCech_chartPrism,
    dif_pos (rfl : p + 1 = p + 1), eqToHom_refl, Category.id_comp, Category.assoc, d_comp_π,
    Preadditive.comp_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_zsmul, ← Category.assoc, chartPrismSum_comp_π, Preadditive.neg_comp,
    Preadditive.sum_comp, smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.zsmul_comp, smul_smul, ← pow_add,
    pullCoord_comp_map (s ∘ i.succAbove) s (prismTuple F.chart G.chart t (s ∘ i.succAbove))
      (interMap L.U s i.succAbove) (chartPrism_mapsTo F G _ _ _),
    prismInnerCoord_fin]

end ChartPrism

section AffineSubcover

open Stacks.CategoryTheory.CechComplex (inter_eq_iInf)

/-! ### Restriction of Čech cochains to an affine subcover

The restriction to a subcover is surjective on cochains. When the subcover omits
one chart `j₀`, a cocycle in the kernel of the restriction is a coboundary of a
cochain in the kernel: restrict it to the affine open `U j₀`, where both covers
have exact Čech complexes, and extend the primitive by zero. Removing the omitted
charts one at a time gives the comparison for any subcover. -/

/-- Tuple intersections shrink along a pointwise comparison of charts. -/
private theorem subInter_le_comp {X : Over B} {I J : Type u} {U : I → X.left.Opens}
    {V : J → X.left.Opens} {φ : J → I} (h : ∀ j, V j ≤ U (φ j)) {n : ℕ}
    (t : Fin (n + 1) → J) : inter V t ≤ inter U (φ ∘ t) := by
  rw [inter_eq_iInf, inter_eq_iInf]
  exact le_iInf fun i => (iInf_le _ i).trans (h (t i))

/-- Tuple intersections grow along a pointwise comparison of charts. -/
private theorem subInter_comp_le {X : Over B} {I J : Type u} {U : I → X.left.Opens}
    {V : J → X.left.Opens} {φ : J → I} (h : ∀ j, U (φ j) ≤ V j) {n : ℕ}
    (t : Fin (n + 1) → J) : inter U (φ ∘ t) ≤ inter V t := by
  rw [inter_eq_iInf, inter_eq_iInf]
  exact le_iInf fun i => (iInf_le _ i).trans (h (t i))

/-- A tuple through `j` has its intersection inside `U j`. -/
private theorem subInter_le_inf_of_mem {X : Over B} {I : Type u} (U : I → X.left.Opens)
    {n : ℕ} (s : Fin (n + 1) → I) {j : I} (hj : j ∈ Set.range s) :
    inter U s ≤ inter (fun i => U i ⊓ U j) s := by
  obtain ⟨a, rfl⟩ := hj
  rw [inter_eq_iInf, inter_eq_iInf]
  exact le_iInf fun i => le_inf (iInf_le _ i) (iInf_le _ a)

private theorem sections_map_congr {X : Over B} {A C : X.left.Opensᵒᵖ} (f g : A ⟶ C)
    (x : (structureSections (k := k) X).obj A) :
    ((structureSections (k := k) X).map f).hom x =
      ((structureSections (k := k) X).map g).hom x := by
  obtain rfl : f = g := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rfl

private theorem sections_map_map {X : Over B} {A C E : X.left.Opensᵒᵖ} (f : A ⟶ C)
    (g : C ⟶ E) (x : (structureSections (k := k) X).obj A) :
    ((structureSections (k := k) X).map g).hom (((structureSections (k := k) X).map f).hom x) =
      ((structureSections (k := k) X).map (f ≫ g)).hom x := by
  rw [Functor.map_comp]
  rfl

private theorem sections_map_self {X : Over B} {A : X.left.Opensᵒᵖ} (f : A ⟶ A)
    (x : (structureSections (k := k) X).obj A) :
    ((structureSections (k := k) X).map f).hom x = x := by
  rw [sections_map_congr f (𝟙 A), CategoryTheory.Functor.map_id]
  rfl

/-- A Čech cochain with prescribed components. -/
private noncomputable def famCochain {X : Over B} {I : Type u} (U : I → X.left.Opens) (n : ℕ)
    (f : ∀ s : Fin (n + 1) → I, Γ(X.left, inter U s)) :
    ((cechComplexFunctor U).obj (structureSections (k := k) X)).X n :=
  (lift U (structureSections (k := k) X) (fun s => sectionOfScalar (X := X) (f s))).hom 1

private theorem famCochain_π {X : Over B} {I : Type u} (U : I → X.left.Opens) (n : ℕ)
    (f : ∀ s : Fin (n + 1) → I, Γ(X.left, inter U s)) (s : Fin (n + 1) → I) :
    (π U (structureSections (k := k) X) n s).hom (famCochain U n f) = f s := by
  have h := congrArg
    (fun g : ModuleCat.of k k ⟶ (structureSections (k := k) X).obj (op (inter U s)) => g.hom 1)
    (lift_comp_π U (structureSections (k := k) X) (fun t => sectionOfScalar (X := X) (f t)) s)
  exact h.trans (sectionOfScalar_one (X := X) (f s))

/-- The Čech differential on components. -/
private theorem cech_d_apply {X : Over B} {I : Type u} (U : I → X.left.Opens) (n : ℕ)
    (x : ((cechComplexFunctor U).obj (structureSections (k := k) X)).X n)
    (s : Fin (n + 2) → I) :
    (π U (structureSections (k := k) X) (n + 1) s).hom
        ((((cechComplexFunctor U).obj (structureSections (k := k) X)).d n (n + 1)).hom x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((structureSections (k := k) X).map (interMap U s i.succAbove).op).hom
          ((π U (structureSections (k := k) X) n (s ∘ i.succAbove)).hom x) := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g x)
    (d_comp_π U (structureSections (k := k) X) n s)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

/-- Componentwise restriction of Čech cochains along an index map. -/
private noncomputable def resCechF {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (h : ∀ j, V j ≤ U (φ j)) (n : ℕ) :
    ((cechComplexFunctor U).obj (structureSections (k := k) X)).X n ⟶
      ((cechComplexFunctor V).obj (structureSections (k := k) X)).X n :=
  lift V (structureSections (k := k) X) fun t =>
    π U (structureSections (k := k) X) n (φ ∘ t) ≫
      (structureSections (k := k) X).map (homOfLE (subInter_le_comp h t)).op

private theorem resCechF_π {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (h : ∀ j, V j ≤ U (φ j)) (n : ℕ)
    (t : Fin (n + 1) → J) :
    resCechF U V φ h n ≫ π V (structureSections (k := k) X) n t =
      π U (structureSections (k := k) X) n (φ ∘ t) ≫
        (structureSections (k := k) X).map (homOfLE (subInter_le_comp h t)).op :=
  lift_comp_π V (structureSections (k := k) X) _ t

/-- Restriction of Čech cochains along an index map, as a cochain map. -/
private noncomputable def resCech {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (h : ∀ j, V j ≤ U (φ j)) :
    (cechComplexFunctor U).obj (structureSections (k := k) X) ⟶
      (cechComplexFunctor V).obj (structureSections (k := k) X) where
  f := resCechF U V φ h
  comm' := by
    intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply Stacks.CategoryTheory.CechComplex.hom_ext V (structureSections (k := k) X)
    intro t
    rw [Category.assoc, Category.assoc, d_comp_π, resCechF_π, ← Category.assoc, d_comp_π,
      Preadditive.comp_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    refine Finset.sum_congr rfl (fun i _ => congrArg (fun a => (-1 : ℤ) ^ (i : ℕ) • a) ?_)
    rw [← Category.assoc, resCechF_π, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl

private theorem resCech_apply {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (h : ∀ j, V j ≤ U (φ j)) (n : ℕ)
    (x : ((cechComplexFunctor U).obj (structureSections (k := k) X)).X n)
    (t : Fin (n + 1) → J) :
    (π V (structureSections (k := k) X) n t).hom (((resCech U V φ h).f n).hom x) =
      ((structureSections (k := k) X).map (homOfLE (subInter_le_comp h t)).op).hom
        ((π U (structureSections (k := k) X) n (φ ∘ t)).hom x) :=
  congrArg (fun g => ModuleCat.Hom.hom g x) (resCechF_π U V φ h n t)

private theorem resCech_comp {X : Over B} {I J M : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (Y : M → X.left.Opens) (φ : J → I) (ψ : M → J)
    (h₁ : ∀ j, V j ≤ U (φ j)) (h₂ : ∀ m, Y m ≤ V (ψ m)) (h₃ : ∀ m, Y m ≤ U (φ (ψ m))) :
    resCech U V φ h₁ ≫ resCech V Y ψ h₂ = resCech (k := k) U Y (φ ∘ ψ) h₃ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply Stacks.CategoryTheory.CechComplex.hom_ext Y (structureSections (k := k) X)
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (π Y (structureSections (k := k) X) n t).hom
      (((resCech V Y ψ h₂).f n).hom (((resCech U V φ h₁).f n).hom x)) =
    (π Y (structureSections (k := k) X) n t).hom (((resCech U Y (φ ∘ ψ) h₃).f n).hom x)
  rw [resCech_apply, resCech_apply, resCech_apply, sections_map_map]
  exact sections_map_congr _ _ _

/-- A restriction whose components are restrictions along equal opens has a
set-theoretic section, extending by zero off the image of the index map. -/
private noncomputable def resCechSection {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (hrev : ∀ j, U (φ j) ≤ V j) (n : ℕ)
    (y : ((cechComplexFunctor V).obj (structureSections (k := k) X)).X n) :
    ((cechComplexFunctor U).obj (structureSections (k := k) X)).X n := by
  classical
  exact famCochain U n fun s =>
    if h : ∃ t : Fin (n + 1) → J, φ ∘ t = s then
      ((structureSections (k := k) X).map (homOfLE
        ((congrArg (fun r => inter U r) h.choose_spec).symm.le.trans
          (subInter_comp_le hrev h.choose))).op).hom
        ((π V (structureSections (k := k) X) n h.choose).hom y)
    else 0

private theorem map_map_π_eq {X : Over B} {J : Type u} (V : J → X.left.Opens) {n : ℕ}
    (y : ((cechComplexFunctor V).obj (structureSections (k := k) X)).X n)
    {A : X.left.Opensᵒᵖ} (c t : Fin (n + 1) → J) (hc : c = t)
    (e₁ : op (inter V c) ⟶ A) (e₂ : A ⟶ op (inter V t)) :
    ((structureSections (k := k) X).map e₂).hom (((structureSections (k := k) X).map e₁).hom
      ((π V (structureSections (k := k) X) n c).hom y)) =
        (π V (structureSections (k := k) X) n t).hom y := by
  subst hc
  rw [sections_map_map, sections_map_self]

private theorem resCech_section {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (hφ : Function.Injective φ)
    (h : ∀ j, V j ≤ U (φ j)) (hrev : ∀ j, U (φ j) ≤ V j) (n : ℕ)
    (y : ((cechComplexFunctor V).obj (structureSections (k := k) X)).X n) :
    ((resCech U V φ h).f n).hom (resCechSection U V φ hrev n y) = y := by
  apply cechFamily_ext V
  intro t
  rw [resCech_apply, resCechSection, famCochain_π]
  have hex : ∃ t' : Fin (n + 1) → J, φ ∘ t' = φ ∘ t := ⟨t, rfl⟩
  have key : ∀ d : Γ(X.left, inter U (φ ∘ t)),
      d = ((structureSections (k := k) X).map (homOfLE
        ((congrArg (fun r => inter U r) hex.choose_spec).symm.le.trans
          (subInter_comp_le hrev hex.choose))).op).hom
        ((π V (structureSections (k := k) X) n hex.choose).hom y) →
      ((structureSections (k := k) X).map (homOfLE (subInter_le_comp h t)).op).hom d =
        (π V (structureSections (k := k) X) n t).hom y := by
    rintro d rfl
    exact map_map_π_eq V y _ t (hφ.comp_left hex.choose_spec) _ _
  exact key _ (dite_eq_left hex)

/-- A cochain killed by a restriction along equal opens vanishes on the image tuples. -/
private theorem π_eq_zero_of_resCech {X : Over B} {I J : Type u} (U : I → X.left.Opens)
    (V : J → X.left.Opens) (φ : J → I) (h : ∀ j, V j ≤ U (φ j))
    (hrev : ∀ j, U (φ j) ≤ V j) {n : ℕ}
    (x : ((cechComplexFunctor U).obj (structureSections (k := k) X)).X n)
    (hx : ((resCech U V φ h).f n).hom x = 0) (t : Fin (n + 1) → J) :
    (π U (structureSections (k := k) X) n (φ ∘ t)).hom x = 0 := by
  have h₁ := congrArg (π V (structureSections (k := k) X) n t).hom hx
  rw [resCech_apply, map_zero] at h₁
  have h₂ := congrArg ((structureSections (k := k) X).map
    (homOfLE (subInter_comp_le hrev t)).op).hom h₁
  rw [sections_map_map, sections_map_self, map_zero] at h₂
  exact h₂

private theorem exists_tuple_of_avoid {I J : Type u} (φ : J → I) (j₀ : I)
    (hj₀ : ∀ j, j ≠ j₀ → ∃ i, φ i = j) {m : ℕ} (s : Fin m → I) (hs : j₀ ∉ Set.range s) :
    ∃ t : Fin m → J, φ ∘ t = s := by
  have h (a : Fin m) : s a ≠ j₀ := fun ha => hs ⟨a, ha⟩
  exact ⟨fun a => (hj₀ (s a) (h a)).choose, funext fun a => (hj₀ (s a) (h a)).choose_spec⟩

/-! #### Homology from a section and an exact kernel -/

private theorem d_d_apply' (C : CochainComplex (ModuleCat.{u} k) ℕ) (i j l : ℕ) (x : C.X i) :
    (C.d j l).hom ((C.d i j).hom x) = 0 :=
  congrArg (fun g => ModuleCat.Hom.hom g x) (C.d_comp_d i j l)

private theorem comm_apply' {C D : CochainComplex (ModuleCat.{u} k) ℕ} (φ : C ⟶ D)
    (i j : ℕ) (x : C.X i) :
    (φ.f j).hom ((C.d i j).hom x) = (D.d i j).hom ((φ.f i).hom x) :=
  (congrArg (fun g => ModuleCat.Hom.hom g x) (φ.comm i j)).symm

private theorem exists_cycles_of_d (C : CochainComplex (ModuleCat.{u} k) ℕ) (i : ℕ)
    (x : C.X i) (hx : (C.d i (i + 1)).hom x = 0) :
    ∃ c : C.cycles i, (C.iCycles i).hom c = x := by
  let f : ModuleCat.of k k ⟶ C.X i := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have hf : f ≫ C.d i (i + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (C.d i (i + 1)).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  have hnext : (ComplexShape.up ℕ).next i = i + 1 :=
    (ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk (α := ℕ) i (i + 1) rfl)
  refine ⟨(C.liftCycles f (i + 1) hnext hf).hom 1, ?_⟩
  have h := congrArg (fun g : ModuleCat.of k k ⟶ C.X i => g.hom 1)
    (C.liftCycles_i f (i + 1) hnext hf)
  change (C.iCycles i).hom ((C.liftCycles f (i + 1) hnext hf).hom 1) = (1 : k) • x at h
  exact h.trans (one_smul k x)

private theorem homologyπ_eq_zero_of_boundary (C : CochainComplex (ModuleCat.{u} k) ℕ)
    (i : ℕ) (c : C.cycles (i + 1)) (a : C.X i)
    (h : (C.iCycles (i + 1)).hom c = (C.d i (i + 1)).hom a) :
    (C.homologyπ (i + 1)).hom c = 0 := by
  have hc : c = (C.toCycles i (i + 1)).hom a := by
    apply (ModuleCat.mono_iff_injective (C.iCycles (i + 1))).mp inferInstance
    exact h.trans (congrArg (fun g => ModuleCat.Hom.hom g a) (C.toCycles_i i (i + 1))).symm
  rw [hc]
  exact congrArg (fun g => ModuleCat.Hom.hom g a) (C.toCycles_comp_homologyπ i (i + 1))

private theorem exists_d_of_homologyπ_eq_zero (C : CochainComplex (ModuleCat.{u} k) ℕ)
    (i : ℕ) (c : C.cycles (i + 1)) (hc : (C.homologyπ (i + 1)).hom c = 0) :
    ∃ b : C.X i, (C.d i (i + 1)).hom b = (C.iCycles (i + 1)).hom c := by
  let z : ModuleCat.of k k ⟶ C.cycles (i + 1) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ c)
  have hz : z ≫ C.homologyπ (i + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (C.homologyπ (i + 1)).hom (r • c) = 0
    rw [map_smul, hc, smul_zero]
  obtain ⟨A', π', hπ', x₁, hx⟩ := (C.comp_homologyπ_eq_zero_iff_up_to_refinements i (i + 1)
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)) z).mp hz
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective π').mp hπ' 1
  change π'.hom a = 1 at ha
  refine ⟨x₁.hom a, ?_⟩
  have h₁ := congrArg (fun g => ModuleCat.Hom.hom g a) hx
  change z.hom (π'.hom a) = (C.toCycles i (i + 1)).hom (x₁.hom a) at h₁
  rw [ha] at h₁
  change (1 : k) • c = _ at h₁
  rw [one_smul] at h₁
  rw [h₁]
  exact (congrArg (fun g => ModuleCat.Hom.hom g (x₁.hom a)) (C.toCycles_i i (i + 1))).symm

/-- A cochain map with a set-theoretic section, whose kernel is exact in positive
degrees, is bijective on positive-degree homology. -/
private theorem homologyMap_bijective_of_section {C D : CochainComplex (ModuleCat.{u} k) ℕ}
    (φ : C ⟶ D) (σ : ∀ n, D.X n → C.X n) (hσ : ∀ n y, (φ.f n).hom (σ n y) = y)
    (hN : ∀ (p : ℕ) (z : C.X (p + 1)), (C.d (p + 1) (p + 2)).hom z = 0 →
      (φ.f (p + 1)).hom z = 0 → ∃ a : C.X p, (φ.f p).hom a = 0 ∧ (C.d p (p + 1)).hom a = z)
    (n : ℕ) : Function.Bijective (HomologicalComplex.homologyMap φ (n + 1)).hom := by
  have hnat (c : C.cycles (n + 1)) :
      (HomologicalComplex.homologyMap φ (n + 1)).hom ((C.homologyπ (n + 1)).hom c) =
        (D.homologyπ (n + 1)).hom ((HomologicalComplex.cyclesMap φ (n + 1)).hom c) :=
    congrArg (fun g => ModuleCat.Hom.hom g c) (HomologicalComplex.homologyπ_naturality φ (n + 1))
  have hci (c : C.cycles (n + 1)) :
      (D.iCycles (n + 1)).hom ((HomologicalComplex.cyclesMap φ (n + 1)).hom c) =
        (φ.f (n + 1)).hom ((C.iCycles (n + 1)).hom c) :=
    congrArg (fun g => ModuleCat.Hom.hom g c) (HomologicalComplex.cyclesMap_i φ (n + 1))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (n + 1))).mp inferInstance x
    change (HomologicalComplex.homologyMap φ (n + 1)).hom ((C.homologyπ (n + 1)).hom c) = 0 at hx
    rw [hnat] at hx
    obtain ⟨b, hb⟩ := exists_d_of_homologyπ_eq_zero D n _ hx
    rw [hci] at hb
    have hdc : (C.d (n + 1) (n + 2)).hom ((C.iCycles (n + 1)).hom c) = 0 :=
      congrArg (fun g => ModuleCat.Hom.hom g c) (C.iCycles_d (n + 1) (n + 2))
    obtain ⟨a, -, ha⟩ := hN n ((C.iCycles (n + 1)).hom c - (C.d n (n + 1)).hom (σ n b))
      (by rw [map_sub, hdc, d_d_apply', sub_zero])
      (by rw [map_sub, ← hb, comm_apply', hσ, sub_self])
    change (C.homologyπ (n + 1)).hom c = 0
    apply homologyπ_eq_zero_of_boundary C n c (a + σ n b)
    rw [map_add, ha, sub_add_cancel]
  · intro y
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ (n + 1))).mp inferInstance y
    have hdb : (D.d (n + 1) (n + 1 + 1)).hom ((D.iCycles (n + 1)).hom b) = 0 :=
      congrArg (fun g => ModuleCat.Hom.hom g b) (D.iCycles_d (n + 1) (n + 1 + 1))
    obtain ⟨a, ha0, ha⟩ := hN (n + 1)
      ((C.d (n + 1) (n + 1 + 1)).hom (σ (n + 1) ((D.iCycles (n + 1)).hom b)))
      (d_d_apply' C (n + 1) (n + 1 + 1) (n + 1 + 2) _)
      (by rw [comm_apply', hσ]; exact hdb)
    obtain ⟨c, hc⟩ := exists_cycles_of_d C (n + 1)
      (σ (n + 1) ((D.iCycles (n + 1)).hom b) - a) (by rw [map_sub, ha, sub_self])
    refine ⟨(C.homologyπ (n + 1)).hom c, ?_⟩
    change (HomologicalComplex.homologyMap φ (n + 1)).hom ((C.homologyπ (n + 1)).hom c) =
      (D.homologyπ (n + 1)).hom b
    rw [hnat]
    congr 1
    apply (ModuleCat.mono_iff_injective (D.iCycles (n + 1))).mp inferInstance
    rw [hci, hc, map_sub, hσ, ha0, sub_zero]

/-! #### Local exactness on an affine chart -/

private theorem restrict_exact_apply (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) {W : X.left.Opens} (hW : IsAffineOpen W) (n : ℕ)
    (x : ((cechComplexFunctor (fun j => K.U j ⊓ W)).obj
      (structureSections (k := k) X)).X (n + 1))
    (hx : (((cechComplexFunctor (fun j => K.U j ⊓ W)).obj
      (structureSections (k := k) X)).d (n + 1) (n + 2)).hom x = 0) :
    ∃ y, (((cechComplexFunctor (fun j => K.U j ⊓ W)).obj
      (structureSections (k := k) X)).d n (n + 1)).hom y = x := by
  have hE := structureCech_affine_exactAt X (K.restrict X.hom hW) hW n
  have hprev := (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)
  have hnext :=
    (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (n + 1) (n + 2) from rfl)
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) hprev hnext,
    ShortComplex.moduleCat_exact_iff] at hE
  exact hE x hx

private theorem cover_inf_le {X : Over B} (L : X.left.OrderedAffineCover)
    (W : X.left.Opens) : W ≤ ⨆ i, L.U i ⊓ W := by
  intro x hx
  obtain ⟨i, hi⟩ := orderedAffineCover_chart_at L x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, TopologicalSpace.Opens.mem_inf.mpr ⟨hi, hx⟩⟩

/-- Over the omitted affine chart, a cocycle in the kernel of the restriction has a
primitive in the kernel of the restriction. -/
private theorem exists_local_primitive (X : Over B) [IsSeparated X.hom]
    (K L : X.left.OrderedAffineCover) (φ : L.ι → K.ι) (hinj : Function.Injective φ)
    (hopen : ∀ i, L.U i = K.U (φ i)) (j₀ : K.ι) (p : ℕ)
    (z : (structureCech X K).X (p + 1))
    (hz : ((structureCech X K).d (p + 1) (p + 2)).hom z = 0)
    (hρz : ((resCech K.U L.U φ (fun i => (hopen i).le)).f (p + 1)).hom z = 0) :
    ∃ a' : ((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
        (structureSections (k := k) X)).X p,
      (((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
          (structureSections (k := k) X)).d p (p + 1)).hom a' =
        ((resCech K.U (fun j => K.U j ⊓ K.U j₀) id (fun _ => inf_le_left)).f (p + 1)).hom z ∧
      ((resCech (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
        (fun i => inf_le_inf_right _ (hopen i).le)).f p).hom a' = 0 := by
  have hrz : (((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
      (structureSections (k := k) X)).d (p + 1) (p + 2)).hom
        (((resCech K.U (fun j => K.U j ⊓ K.U j₀) id (fun _ => inf_le_left)).f (p + 1)).hom z) =
      0 := by
    rw [← comm_apply', hz, map_zero]
  obtain ⟨aW, haW⟩ := restrict_exact_apply X K (K.isAffineOpen j₀) p _ hrz
  have hρr : ((resCech (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
      (fun i => inf_le_inf_right _ (hopen i).le)).f (p + 1)).hom
        (((resCech K.U (fun j => K.U j ⊓ K.U j₀) id (fun _ => inf_le_left)).f (p + 1)).hom z) =
      0 := by
    apply cechFamily_ext (fun i => L.U i ⊓ K.U j₀)
    intro t
    rw [resCech_apply, resCech_apply, sections_map_map, map_zero]
    have h₁ := congrArg (π L.U (structureSections (k := k) X) (p + 1) t).hom hρz
    rw [resCech_apply, map_zero] at h₁
    have h₂ := congrArg ((structureSections (k := k) X).map (homOfLE
      (subInter_le_comp (φ := id) (U := L.U) (V := fun i => L.U i ⊓ K.U j₀)
        (fun _ => inf_le_left) t)).op).hom h₁
    rw [sections_map_map, map_zero] at h₂
    exact (sections_map_congr _ _ _).trans h₂
  have hy : (((cechComplexFunctor (fun i => L.U i ⊓ K.U j₀)).obj
      (structureSections (k := k) X)).d p (p + 1)).hom
        (((resCech (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
          (fun i => inf_le_inf_right _ (hopen i).le)).f p).hom aW) = 0 := by
    rw [← comm_apply', haW, hρr]
  obtain ⟨e, he, hρe⟩ : ∃ e : ((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
      (structureSections (k := k) X)).X p,
      (((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
        (structureSections (k := k) X)).d p (p + 1)).hom e = 0 ∧
      ((resCech (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
        (fun i => inf_le_inf_right _ (hopen i).le)).f p).hom e =
      ((resCech (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
        (fun i => inf_le_inf_right _ (hopen i).le)).f p).hom aW := by
    cases p with
    | zero =>
      obtain ⟨g, hg, -⟩ := structureOpenZero_glue X (fun i => L.U i ⊓ K.U j₀)
        (fun _ => inf_le_right) (cover_inf_le L (K.U j₀)) _ hy
      refine ⟨(structureOpenAug X (fun j => K.U j ⊓ K.U j₀) (fun _ => inf_le_right)).hom g,
        congrArg (fun f => ModuleCat.Hom.hom f g)
          (structureOpenAug_comp_d X (fun j => K.U j ⊓ K.U j₀) (fun _ => inf_le_right)), ?_⟩
      apply cechFamily_ext (fun i => L.U i ⊓ K.U j₀)
      intro s
      have hg' : ((structureSections (k := k) X).map
          (homOfLE (tuple_le_open X (U := fun i => L.U i ⊓ K.U j₀)
            (fun _ => inf_le_right) s)).op).hom g =
          (π (fun i => L.U i ⊓ K.U j₀) (structureSections (k := k) X) 0 s).hom
            (((resCech (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
              (fun i => inf_le_inf_right _ (hopen i).le)).f 0).hom aW) := hg s
      rw [← hg', resCech_apply]
      have haug := congrArg (fun f => ModuleCat.Hom.hom f g)
        (structureOpenAug_π X (fun j => K.U j ⊓ K.U j₀) (fun _ => inf_le_right) (φ ∘ s))
      rw [show (π (fun j => K.U j ⊓ K.U j₀) (structureSections (k := k) X) 0 (φ ∘ s)).hom
          ((structureOpenAug X (fun j => K.U j ⊓ K.U j₀) (fun _ => inf_le_right)).hom g) = _
          from haug]
      exact (sections_map_map _ _ _).trans (sections_map_congr _ _ _)
    | succ q =>
      obtain ⟨e', he'⟩ := restrict_exact_apply X L (K.isAffineOpen j₀) q _ hy
      refine ⟨(((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
          (structureSections (k := k) X)).d q (q + 1)).hom
            (resCechSection (fun j => K.U j ⊓ K.U j₀) (fun i => L.U i ⊓ K.U j₀) φ
              (fun i => inf_le_inf_right _ (hopen i).ge) q e'),
        d_d_apply' _ _ _ _ _, ?_⟩
      rw [comm_apply', resCech_section _ _ φ hinj, he']
  refine ⟨aW - e, ?_, ?_⟩
  · rw [map_sub, haW, he, sub_zero]
  · rw [map_sub, hρe, sub_self]

/-- Extension by zero of a cochain on the omitted chart. -/
private noncomputable def extendCochain {X : Over B} {I : Type u} (U : I → X.left.Opens)
    (j₀ : I) (p : ℕ)
    (a' : ((cechComplexFunctor (fun j => U j ⊓ U j₀)).obj (structureSections (k := k) X)).X p) :
    ((cechComplexFunctor U).obj (structureSections (k := k) X)).X p := by
  classical
  exact famCochain U p fun s =>
    if h : j₀ ∈ Set.range s then
      ((structureSections (k := k) X).map (homOfLE (subInter_le_inf_of_mem U s h)).op).hom
        ((π (fun j => U j ⊓ U j₀) (structureSections (k := k) X) p s).hom a')
    else 0

private theorem extendCochain_π_of_mem {X : Over B} {I : Type u} (U : I → X.left.Opens)
    (j₀ : I) (p : ℕ)
    (a' : ((cechComplexFunctor (fun j => U j ⊓ U j₀)).obj (structureSections (k := k) X)).X p)
    (s : Fin (p + 1) → I) (h : j₀ ∈ Set.range s) :
    (π U (structureSections (k := k) X) p s).hom (extendCochain U j₀ p a') =
      ((structureSections (k := k) X).map (homOfLE (subInter_le_inf_of_mem U s h)).op).hom
        ((π (fun j => U j ⊓ U j₀) (structureSections (k := k) X) p s).hom a') := by
  rw [extendCochain, famCochain_π]
  exact dite_eq_left h

private theorem extendCochain_π_of_not_mem {X : Over B} {I : Type u} (U : I → X.left.Opens)
    (j₀ : I) (p : ℕ)
    (a' : ((cechComplexFunctor (fun j => U j ⊓ U j₀)).obj (structureSections (k := k) X)).X p)
    (s : Fin (p + 1) → I) (h : j₀ ∉ Set.range s) :
    (π U (structureSections (k := k) X) p s).hom (extendCochain U j₀ p a') = 0 := by
  rw [extendCochain, famCochain_π]
  exact dite_eq_right h

/-- The kernel of the restriction to a subcover omitting at most `j₀` is exact in
positive degrees. -/
private theorem step_kernel_exact (X : Over B) [IsSeparated X.hom]
    (K L : X.left.OrderedAffineCover) (φ : L.ι → K.ι) (hinj : Function.Injective φ)
    (hopen : ∀ i, L.U i = K.U (φ i)) (j₀ : K.ι) (hj₀ : ∀ j, j ≠ j₀ → ∃ i, φ i = j)
    (p : ℕ) (z : (structureCech X K).X (p + 1))
    (hz : ((structureCech X K).d (p + 1) (p + 2)).hom z = 0)
    (hρz : ((resCech K.U L.U φ (fun i => (hopen i).le)).f (p + 1)).hom z = 0) :
    ∃ a : (structureCech X K).X p,
      ((resCech K.U L.U φ (fun i => (hopen i).le)).f p).hom a = 0 ∧
        ((structureCech X K).d p (p + 1)).hom a = z := by
  obtain ⟨a', ha', hρa'⟩ := exists_local_primitive X K L φ hinj hopen j₀ p z hz hρz
  have hvan (s : Fin (p + 1) → K.ι) (hs : j₀ ∉ Set.range s) :
      (π (fun j => K.U j ⊓ K.U j₀) (structureSections (k := k) X) p s).hom a' = 0 := by
    obtain ⟨t, rfl⟩ := exists_tuple_of_avoid φ j₀ hj₀ s hs
    exact π_eq_zero_of_resCech _ _ φ _ (fun i => inf_le_inf_right _ (hopen i).ge) a' hρa' t
  refine ⟨extendCochain K.U j₀ p a', ?_, ?_⟩
  · apply cechFamily_ext L.U
    intro t
    rw [resCech_apply, map_zero]
    by_cases h : j₀ ∈ Set.range (φ ∘ t)
    · rw [extendCochain_π_of_mem K.U j₀ p a' _ h,
        π_eq_zero_of_resCech _ _ φ _ (fun i => inf_le_inf_right _ (hopen i).ge) a' hρa' t,
        map_zero, map_zero]
    · rw [extendCochain_π_of_not_mem K.U j₀ p a' _ h, map_zero]
  · apply cechFamily_ext K.U
    intro s
    rw [cech_d_apply]
    by_cases hs : j₀ ∈ Set.range s
    · have hterm (i : Fin (p + 2)) :
          ((structureSections (k := k) X).map (interMap K.U s i.succAbove).op).hom
              ((π K.U (structureSections (k := k) X) p (s ∘ i.succAbove)).hom
                (extendCochain K.U j₀ p a')) =
            ((structureSections (k := k) X).map
              (homOfLE (subInter_le_inf_of_mem K.U s hs)).op).hom
              (((structureSections (k := k) X).map
                (interMap (fun j => K.U j ⊓ K.U j₀) s i.succAbove).op).hom
                ((π (fun j => K.U j ⊓ K.U j₀) (structureSections (k := k) X) p
                  (s ∘ i.succAbove)).hom a')) := by
        by_cases hi : j₀ ∈ Set.range (s ∘ i.succAbove)
        · rw [extendCochain_π_of_mem K.U j₀ p a' _ hi, sections_map_map, sections_map_map]
          exact sections_map_congr _ _ _
        · rw [extendCochain_π_of_not_mem K.U j₀ p a' _ hi, hvan _ hi, map_zero, map_zero,
            map_zero]
      rw [show (π K.U (structureSections (k := k) X) (p + 1) s).hom z =
          ((structureSections (k := k) X).map
            (homOfLE (subInter_le_inf_of_mem K.U s hs)).op).hom
            ((π (fun j => K.U j ⊓ K.U j₀) (structureSections (k := k) X) (p + 1) s).hom
              ((((cechComplexFunctor (fun j => K.U j ⊓ K.U j₀)).obj
                (structureSections (k := k) X)).d p (p + 1)).hom a')) from ?_]
      · rw [cech_d_apply, map_sum]
        simp only [map_zsmul, hterm]
      · rw [ha', resCech_apply, sections_map_map]
        exact (sections_map_self _ _).symm
    · have hz0 : (π K.U (structureSections (k := k) X) (p + 1) s).hom z = 0 := by
        obtain ⟨t, rfl⟩ := exists_tuple_of_avoid φ j₀ hj₀ s hs
        exact π_eq_zero_of_resCech _ _ φ _ (fun i => (hopen i).ge) z hρz t
      rw [hz0]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : j₀ ∉ Set.range (s ∘ i.succAbove) :=
        fun ⟨m, hm⟩ => hs ⟨i.succAbove m, hm⟩
      rw [extendCochain_π_of_not_mem K.U j₀ p a' _ hi, map_zero, smul_zero]

/-- With an empty chart index, every cochain vanishes. -/
private theorem empty_kernel_exact (X : Over B) (K L : X.left.OrderedAffineCover)
    (φ : L.ι → K.ι) (hopen : ∀ i, L.U i = K.U (φ i)) (hK : IsEmpty K.ι)
    (p : ℕ) (z : (structureCech X K).X (p + 1))
    (_ : ((structureCech X K).d (p + 1) (p + 2)).hom z = 0)
    (_ : ((resCech K.U L.U φ (fun i => (hopen i).le)).f (p + 1)).hom z = 0) :
    ∃ a : (structureCech X K).X p,
      ((resCech K.U L.U φ (fun i => (hopen i).le)).f p).hom a = 0 ∧
        ((structureCech X K).d p (p + 1)).hom a = z :=
  ⟨0, map_zero _, by
    rw [map_zero]
    exact cechFamily_ext K.U fun s => (hK.false (s 0)).elim⟩

private theorem resCech_step_bijective (X : Over B)
    (K L : X.left.OrderedAffineCover) (φ : L.ι → K.ι) (hinj : Function.Injective φ)
    (hopen : ∀ i, L.U i = K.U (φ i))
    (hN : ∀ (p : ℕ) (z : (structureCech X K).X (p + 1)),
      ((structureCech X K).d (p + 1) (p + 2)).hom z = 0 →
      ((resCech K.U L.U φ (fun i => (hopen i).le)).f (p + 1)).hom z = 0 →
      ∃ a : (structureCech X K).X p,
        ((resCech K.U L.U φ (fun i => (hopen i).le)).f p).hom a = 0 ∧
          ((structureCech X K).d p (p + 1)).hom a = z) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (resCech K.U L.U φ (fun i => (hopen i).le)) (n + 1)).hom :=
  homologyMap_bijective_of_section _ (resCechSection K.U L.U φ (fun i => (hopen i).ge))
    (resCech_section K.U L.U φ hinj _ _) hN n

/-- Remove one chart from an ordered affine cover that still covers. -/
private def coverErase {V : Scheme.{u}} (K : V.OrderedAffineCover) (j₀ : K.ι)
    (hcov : ⨆ j : {j : K.ι // j ≠ j₀}, K.U j.1 = ⊤) : V.OrderedAffineCover where
  ι := {j : K.ι // j ≠ j₀}
  U j := K.U j.1
  isAffineOpen j := K.isAffineOpen j.1
  iSup_eq_top := hcov

private theorem resCech_bijective (X : Over B) [IsSeparated X.hom] (N : ℕ) :
    ∀ (K L : X.left.OrderedAffineCover), Fintype.card K.ι = N → ∀ (φ : L.ι → K.ι),
      Function.Injective φ → ∀ (hopen : ∀ i, L.U i = K.U (φ i)) (n : ℕ),
        Function.Bijective (HomologicalComplex.homologyMap
          (resCech K.U L.U φ (fun i => (hopen i).le)) (n + 1)).hom := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro K L hN φ hinj hopen n
    by_cases hA : ∃ j₀, ∀ j, j ≠ j₀ → ∃ i, φ i = j
    · obtain ⟨j₀, hj₀⟩ := hA
      exact resCech_step_bijective X K L φ hinj hopen
        (step_kernel_exact X K L φ hinj hopen j₀ hj₀) n
    · rcases isEmpty_or_nonempty K.ι with hK | ⟨⟨j₁⟩⟩
      · exact resCech_step_bijective X K L φ hinj hopen
          (empty_kernel_exact X K L φ hopen hK) n
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ i, φ i ≠ j₀ := by
          by_contra hc
          push_neg at hc
          exact hA ⟨j₁, fun j _ => hc j⟩
        have hcov : ⨆ j : {j : K.ι // j ≠ j₀}, K.U j.1 = ⊤ := by
          refine le_antisymm le_top ?_
          rw [← L.iSup_eq_top]
          exact iSup_le fun i => (hopen i).le.trans
            (le_iSup (fun j : {j : K.ι // j ≠ j₀} => K.U j.1) ⟨φ i, hj₀ i⟩)
        have hcard : Fintype.card (coverErase K j₀ hcov).ι < N :=
          lt_of_lt_of_eq (Fintype.card_subtype_lt (p := fun j => j ≠ j₀)
            (fun h : j₀ ≠ j₀ => h rfl)) hN
        have h₁ := resCech_step_bijective X K (coverErase K j₀ hcov) Subtype.val
          Subtype.val_injective (fun _ => rfl)
          (step_kernel_exact X K (coverErase K j₀ hcov) Subtype.val Subtype.val_injective
            (fun _ => rfl) j₀ (fun j hj => ⟨⟨j, hj⟩, rfl⟩)) n
        have h₂ := ih _ hcard (coverErase K j₀ hcov) L rfl
          (fun i => (⟨φ i, hj₀ i⟩ : {j : K.ι // j ≠ j₀}))
          (fun a b hab => hinj (congrArg Subtype.val hab)) (fun i => hopen i) n
        have hcomp : resCech K.U L.U φ (fun i => (hopen i).le) =
            resCech K.U (coverErase K j₀ hcov).U Subtype.val (fun _ => le_rfl) ≫
              resCech (coverErase K j₀ hcov).U L.U
                (fun i => (⟨φ i, hj₀ i⟩ : {j : K.ι // j ≠ j₀})) (fun i => (hopen i).le) :=
          (resCech_comp K.U (coverErase K j₀ hcov).U L.U Subtype.val
            (fun i => (⟨φ i, hj₀ i⟩ : {j : K.ι // j ≠ j₀})) (fun _ => le_rfl)
            (fun i => (hopen i).le) (fun i => (hopen i).le)).symm
        rw [hcomp, HomologicalComplex.homologyMap_comp]
        exact h₂.comp h₁

/-- The given pullback along the identity is the componentwise restriction. -/
private theorem cochain_eq_resCech {X : Over B} {K L : X.left.OrderedAffineCover}
    (R : CechPullback (𝟙 X) K L) (h : ∀ i, L.U i ≤ K.U (R.chart i)) :
    R.cochain = resCech K.U L.U R.chart h := by
  apply HomologicalComplex.hom_ext
  intro n
  apply Stacks.CategoryTheory.CechComplex.hom_ext L.U (structureSections (k := k) X)
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (π L.U (structureSections (k := k) X) n t).hom ((R.cochain.f n).hom x) =
    (π L.U (structureSections (k := k) X) n t).hom (((resCech K.U L.U R.chart h).f n).hom x)
  rw [R.component_apply, resCech_apply]
  rfl

end AffineSubcover

theorem structureCech_chartPrism_comm_aux {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (n : ℕ) :
    F.cochain.f n =
      dNext (C := structureCech X K) (D := structureCech Y L) n (structureCech_chartPrism F G) +
        prevD (C := structureCech X K) (D := structureCech Y L) n (structureCech_chartPrism F G) + G.cochain.f n := by
  apply Stacks.CategoryTheory.CechComplex.hom_ext L.U (structureSections Y)
  intro s
  rw [Preadditive.add_comp, Preadditive.add_comp, cochain_comp_π F, cochain_comp_π G,
    dNext_comp_π F G n s]
  cases n with
  | zero =>
    rw [prevD_eq_zero (structureCech_chartPrism F G) 0
        (fun h => by change _ + 1 = 0 at h; omega),
      Limits.zero_comp, add_zero]
    have key := prismSum_fin_zero (prismFaceCoord F G s) (mixCoord F G s)
      (prismFace_diag F G s 0 le_rfl) (prismFace_next F G s 0 le_rfl)
    rw [mixCoord_zero, mixCoord_last, eq_sub_iff_add_eq] at key
    rw [← key]
    abel
  | succ p =>
    rw [prevD_comp_π F G p s]
    have key := prismSum_fin (prismFaceCoord F G s) (prismInnerCoord F G s) (mixCoord F G s)
      (p + 1) (prismFace_low F G s) (prismFace_diag F G s) (prismFace_next F G s)
      (prismFace_high F G s)
    rw [mixCoord_zero, mixCoord_last, eq_sub_iff_add_eq] at key
    rw [← key]
    abel

theorem structureCech_affineSubcover_bijective_aux (X : Over B) [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L)
    (hinj : Function.Injective R.chart) (hopen : ∀ i, L.U i = K.U (R.chart i))
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective (R.onH n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Function.Bijective (HomologicalComplex.homologyMap R.cochain (m + 1)).hom
  rw [cochain_eq_resCech R (fun i => (hopen i).le)]
  exact resCech_bijective X _ K L rfl R.chart hinj hopen m

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
