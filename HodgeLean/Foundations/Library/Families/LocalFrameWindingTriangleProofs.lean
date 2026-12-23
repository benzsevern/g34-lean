module

public import HodgeLean.Foundations.Library.Families.LocalFrameWindingPrimitiveDefs
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! # Proofs for the local frame winding triangle -/

public section

open CategoryTheory Convexity HodgeLean.Adapters TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne.StageTwo
open scoped Simplicial

namespace HodgeLean.Foundations.Library.Families

theorem localFrameWindingPrimitive_triangle_aux
    {J : Type} {L X Y : Type*} [AddMonoid L] [Add Y] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(UnitAddTorus J, X)) (cover : Y → X) (lift : C((J → ℝ), Y))
    (deck : (J → ℤ) →+ L) (period : L → Y)
    (hcover : ∀ a : J → ℝ, cover (lift a) = p (fun j ↦ (a j : UnitAddCircle)))
    (hdeck : ∀ (a : J → ℝ) (l : J → ℤ),
      lift (a + fun j ↦ (l j : ℝ)) = lift a + period (deck l))
    (e f : L → Y → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l)) {U : Opens X}
    (frame : C({z : Y // cover z ∈ U}, {c : ℂ // c ≠ 0}))
    (hframe : ∀ l z (hz : cover z ∈ U) (hz' : cover (z + period l) ∈ U),
      (frame ⟨z + period l, hz'⟩).val = e l z * (frame ⟨z, hz⟩).val)
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v z,
      f (deck v) (z + period (deck w)) + f (deck w) z - f (deck v + deck w) z =
        (K w v : ℂ))
    (σ : (TopCat.toSSet.obj (TopCat.of (UnitAddTorus J))) _⦋2⦌)
    (hσ : ∀ s, p ((TopCat.of (UnitAddTorus J)).toSSetObjEquiv _ σ s) ∈ U) :
    let T := TopCat.of (UnitAddTorus J)
    let P (i : Fin 3) := localFrameWindingPrimitive p cover lift deck hcover f frame
      (T.toSSetObjEquiv _ ((TopCat.toSSet.obj T).δ i σ)) (fun s ↦ by
        have hface := TopCat.toSSetObjEquiv_δ_apply (n := 1) σ i s
        exact (congrArg (fun t ↦ p t ∈ U) hface).mpr (hσ (StdSimplex.map i.succAbove s)))
    let wind (i : Fin 3) (j : J) :=
      let proj : C(UnitAddTorus J, UnitAddCircle) := ⟨fun t ↦ t j, continuous_apply j⟩
      circleWinding ((TopCat.toSSet.map (TopCat.ofHom proj)).app _
        ((TopCat.toSSet.obj T).δ i σ))
    P 0 - P 1 + P 2 = -(K (wind 0) (wind 2) : ℚ) := by
  classical
  intro T P wind
  let q := T.toSSetObjEquiv _ σ
  let vertex (a : Fin 3) := StdSimplex.single (R := ℝ) a
  have hexists (j : J) := exists_lift_unitAddCircle
    (⟨fun s ↦ q s j, (continuous_apply j).comp q.continuous⟩ :
      C(StdSimplex ℝ (Fin 3), UnitAddCircle))
  choose F hF using hexists
  let A (j : J) : C(StdSimplex ℝ (Fin 3), ℝ) :=
    ⟨fun s ↦ F j s - (⌊F j (vertex 0)⌋ : ℝ), (F j).continuous.sub continuous_const⟩
  let m (a : Fin 3) (j : J) : ℤ := ⌊A j (vertex a)⌋
  let r (a : Fin 3) (j : J) : ℝ := Int.fract (A j (vertex a))
  have hm0 : m 0 = 0 := by
    funext j
    change ⌊F j (vertex 0) - (⌊F j (vertex 0)⌋ : ℝ)⌋ = 0
    rw [Int.floor_sub_intCast, sub_self]
  have hA (s : StdSimplex ℝ (Fin 3)) (j : J) : (A j s : UnitAddCircle) = q s j := by
    have hz : ((⌊F j (vertex 0)⌋ : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨⌊F j (vertex 0)⌋, by
        simp only [zsmul_eq_mul, mul_one]⟩
    change ((F j s - (⌊F j (vertex 0)⌋ : ℝ) : ℝ) : UnitAddCircle) = q s j
    rw [AddCircle.coe_sub, hz, sub_zero]
    exact hF j s
  let join : C(StdSimplex ℝ (Fin 3), J → ℝ) := ContinuousMap.pi A
  have hmem (s : StdSimplex ℝ (Fin 3)) : cover (lift (join s)) ∈ U := by
    rw [hcover, show (fun j ↦ (join s j : UnitAddCircle)) = q s from funext (hA s)]
    exact hσ s
  let lifted : C(StdSimplex ℝ (Fin 3), {y : Y // cover y ∈ U}) :=
    ⟨fun s ↦ ⟨lift (join s), hmem s⟩, (lift.continuous.comp join.continuous).subtype_mk _⟩
  let u := frame.comp lifted
  obtain ⟨g₀, hg₀⟩ :=
    normalizedExpCover_isAddQuotient.toIsQuotientMap.surjective (u (vertex 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    normalizedExpCover_isAddQuotient.isCoveringMap.existsUnique_continuousMap_lifts
      u (vertex 0) g₀ hg₀
  let R := rationalComplexRetraction
  let B (a : Fin 3) := R (G (vertex a)) - R (f (deck (m a)) (lift (r a)))
  have hedge (i : Fin 3) :
      wind i = m (i.succAbove 1) - m (i.succAbove 0) ∧
        P i = B (i.succAbove 1) - B (i.succAbove 0) - (K (wind i) (m (i.succAbove 0)) : ℚ) := by
    let a := i.succAbove (0 : Fin 2)
    let b := i.succAbove (1 : Fin 2)
    let face : C(StdSimplex ℝ (Fin 2), StdSimplex ℝ (Fin 3)) :=
      ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ i.succAbove⟩
    have hface (k : Fin 2) : face (StdSimplex.single k) = vertex (i.succAbove k) :=
      StdSimplex.map_single k i.succAbove
    let s := T.toSSetObjEquiv _ ((TopCat.toSSet.obj T).δ i σ)
    let proj (j : J) : C(UnitAddTorus J, UnitAddCircle) := ⟨fun t ↦ t j, continuous_apply j⟩
    let edge (j : J) :=
      ((TopCat.of UnitAddCircle).toSSetObjEquiv _).symm ((proj j).comp s)
    have hedge_map (j : J) : edge j =
        ((TopCat.toSSet.map (TopCat.ofHom (proj j))).app _ ((TopCat.toSSet.obj T).δ i σ)) := by
      apply ((TopCat.of UnitAddCircle).toSSetObjEquiv _).injective
      exact ((TopCat.of UnitAddCircle).toSSetObjEquiv _).apply_symm_apply _
    have hedge_eval (j : J) (t : StdSimplex ℝ (Fin 2)) :
        (TopCat.of UnitAddCircle).toSSetObjEquiv _ (edge j) t = s t j := by
      exact congrArg (fun φ : C(StdSimplex ℝ (Fin 2), UnitAddCircle) ↦ φ t)
        (((TopCat.of UnitAddCircle).toSSetObjEquiv _).apply_symm_apply ((proj j).comp s))
    let restriction (j : J) := (A j).comp face
    have hrestriction (j : J) (t : StdSimplex ℝ (Fin 2)) :
        (restriction j t : UnitAddCircle) = (TopCat.of UnitAddCircle).toSSetObjEquiv _ (edge j) t := by
      rw [hedge_eval]
      change (A j (face t) : UnitAddCircle) = s t j
      rw [hA]
      exact (congrArg (fun x : UnitAddTorus J ↦ x j)
        (TopCat.toSSetObjEquiv_δ_apply (n := 1) σ i t)).symm
    let w := wind i
    have hw : w = m b - m a := by
      funext j
      change circleWinding ((TopCat.toSSet.map (TopCat.ofHom (proj j))).app _
        ((TopCat.toSSet.obj T).δ i σ)) = _
      rw [← hedge_map, circleWinding_eq _ (restriction j) (hrestriction j)]
      change ⌊A j (face (StdSimplex.single 1))⌋ - ⌊A j (face (StdSimplex.single 0))⌋ =
        m b j - m a j
      rw [hface, hface]
    refine ⟨hw, ?_⟩
    have htranslations (j : J) :=
      lift_unitAddCircle_eq_add (circleSimplexLift (edge j)) (restriction j)
        (fun t ↦ (circleSimplexLift_spec (edge j) t).trans (hrestriction j t).symm)
        (StdSimplex.single 0)
    choose k hk using htranslations
    let normalized : C(StdSimplex ℝ (Fin 2), J → ℝ) := ContinuousMap.pi fun j ↦
      ⟨fun t ↦ circleSimplexLift (edge j) t -
          (⌊circleSimplexLift (edge j) (StdSimplex.single 0)⌋ : ℝ),
        (circleSimplexLift (edge j)).continuous.sub continuous_const⟩
    have hshift (t : StdSimplex ℝ (Fin 2)) :
        join (face t) = normalized t + fun j ↦ (m a j : ℝ) := by
      funext j
      have hk₀ : A j (vertex a) = circleSimplexLift (edge j) (StdSimplex.single 0) + k j := by
        simpa only [restriction, ContinuousMap.comp_apply, hface] using hk j (StdSimplex.single 0)
      change A j (face t) = circleSimplexLift (edge j) t -
        (⌊circleSimplexLift (edge j) (StdSimplex.single 0)⌋ : ℝ) + (⌊A j (vertex a)⌋ : ℝ)
      rw [show A j (face t) = _ from hk j t, hk₀, Int.floor_add_intCast, Int.cast_add]
      abel
    let terminal (j : J) := Int.fract (circleSimplexLift (edge j) (StdSimplex.single 1))
    have hterminal : terminal = r b := by
      funext j
      have hk₁ : A j (vertex b) = circleSimplexLift (edge j) (StdSimplex.single 1) + k j := by
        simpa only [restriction, ContinuousMap.comp_apply, hface] using hk j (StdSimplex.single 1)
      change _ = Int.fract (A j (vertex b))
      rw [hk₁, Int.fract_add_intCast]
    have hstart : normalized (StdSimplex.single 0) = r a := by
      funext j
      have h := congrFun (hshift (StdSimplex.single 0)) j
      change A j (face (StdSimplex.single 0)) = normalized (StdSimplex.single 0) j + (m a j : ℝ) at h
      rw [hface] at h
      exact eq_sub_of_add_eq h.symm
    have hend : normalized (StdSimplex.single 1) = r b + fun j ↦ (w j : ℝ) := by
      funext j
      have h := congrFun (hshift (StdSimplex.single 1)) j
      change A j (face (StdSimplex.single 1)) = normalized (StdSimplex.single 1) j + (m a j : ℝ) at h
      rw [hface] at h
      change normalized (StdSimplex.single 1) j = Int.fract (A j (vertex b)) + (w j : ℝ)
      rw [Int.fract, hw, Pi.sub_apply, Int.cast_sub]
      change A j (vertex b) = normalized (StdSimplex.single 1) j + (m a j : ℝ) at h
      change normalized (StdSimplex.single 1) j =
        A j (vertex b) - (m b j : ℝ) + ((m b j : ℝ) - (m a j : ℝ))
      linarith
    have hmemEdge (t : StdSimplex ℝ (Fin 2)) : cover (lift (normalized t)) ∈ U := by
      have hquot (j : J) : (normalized t j : UnitAddCircle) = s t j := by
        have hz : ((⌊circleSimplexLift (edge j) (StdSimplex.single 0)⌋ : ℝ) : UnitAddCircle) = 0 :=
          (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
            ⟨⌊circleSimplexLift (edge j) (StdSimplex.single 0)⌋, by
              simp only [zsmul_eq_mul, mul_one]⟩
        change ((circleSimplexLift (edge j) t -
          (⌊circleSimplexLift (edge j) (StdSimplex.single 0)⌋ : ℝ) : ℝ) : UnitAddCircle) = _
        rw [AddCircle.coe_sub, hz, sub_zero]
        exact (circleSimplexLift_spec (edge j) t).trans (hedge_eval j t)
      rw [hcover, funext hquot]
      exact (congrArg (fun x ↦ p x ∈ U) (TopCat.toSSetObjEquiv_δ_apply (n := 1) σ i t)).mpr
        (hσ (face t))
    let liftedEdge : C(StdSimplex ℝ (Fin 2), {y : Y // cover y ∈ U}) :=
      ⟨fun t ↦ ⟨lift (normalized t), hmemEdge t⟩,
        (lift.continuous.comp normalized.continuous).subtype_mk _⟩
    let edgeLog : C(StdSimplex ℝ (Fin 2), ℂ) := G.comp face -
      (⟨f (deck (m a)), hf _⟩ : C(Y, ℂ)).comp (lift.comp normalized)
    have heLog : normalizedExpCover ∘ edgeLog = frame.comp liftedEdge := by
      funext t
      have hpoint : lift (join (face t)) = lift (normalized t) + period (deck (m a)) :=
        (congrArg lift (hshift t)).trans (hdeck (normalized t) (m a))
      have ht' := (congrArg (fun y ↦ cover y ∈ U) hpoint).mp (hmem (face t))
      have hd := hframe (deck (m a)) (lift (normalized t)) (hmemEdge t) ht'
      have hvalue : (normalizedExpCover (G (face t))).val =
          (frame ⟨lift (normalized t) + period (deck (m a)), ht'⟩).val := by
        have h := congrArg Subtype.val (congrFun hG (face t))
        change _ = (frame ⟨lift (join (face t)), hmem (face t)⟩).val at h
        exact h.trans (congrArg (fun y ↦ (frame y).val) (Subtype.ext hpoint))
      apply Subtype.ext
      change Complex.exp ((2 * Real.pi * Complex.I) *
        (G (face t) - f (deck (m a)) (lift (normalized t)))) = _
      rw [mul_sub, Complex.exp_sub, ← hlog]
      change (normalizedExpCover (G (face t))).val / e (deck (m a)) (lift (normalized t)) = _
      rw [hvalue, hd, mul_comm (e (deck (m a)) (lift (normalized t)))]
      exact mul_div_cancel_right₀ _ (by rw [hlog]; exact Complex.exp_ne_zero _)
    have hval := logarithmicSimplexValue_of_log (frame.comp liftedEdge) edgeLog heLog
      (ContinuousMap.id _)
    change logarithmicSimplexValue frame liftedEdge =
      R (G (face (StdSimplex.single 1)) - f (deck (m a)) (lift (normalized (StdSimplex.single 1)))) -
      R (G (face (StdSimplex.single 0)) - f (deck (m a)) (lift (normalized (StdSimplex.single 0)))) at hval
    have hdeck_sum : deck (m a) + deck w = deck (m b) := by
      rw [← map_add, hw, add_comm (m a), sub_add_cancel]
    have hdefect := congrArg R (hK w (m a) (lift (r b)))
    have hcast : R (K w (m a) : ℂ) = (K w (m a) : ℚ) := by
      simpa only [Rat.cast_intCast] using rationalComplexRetraction_rat (K w (m a) : ℚ)
    change logarithmicSimplexValue frame liftedEdge - R (f (deck w) (lift terminal)) =
      B b - B a - (K w (m a) : ℚ)
    rw [hval, hface, hface, hstart, hend, hdeck, hterminal]
    simp only [map_sub, map_add, hdeck_sum, hcast] at hdefect
    simp only [B, map_sub]
    linarith only [hdefect]
  have hzero (w : J → ℤ) : K w 0 = K 0 0 := by
    let y := lift (r 0 + fun j ↦ (w j : ℝ))
    have hy : y = lift (r 0) + period (deck w) := hdeck _ _
    have hy₀ : y = y + period (deck 0) := by
      have hc : (fun j : J ↦ ((0 : J → ℤ) j : ℝ)) = 0 := by
        funext j
        simp only [Pi.zero_apply, Int.cast_zero]
      simpa only [hc, add_zero] using hdeck (r 0 + fun j ↦ (w j : ℝ)) 0
    have hleft : f 0 y = (K w 0 : ℂ) := by
      simpa only [map_zero, zero_add, add_sub_cancel_right, ← hy] using hK w 0 (lift (r 0))
    have hright : f 0 y = (K 0 0 : ℂ) := by
      have h := hK 0 0 y
      rw [← hy₀] at h
      simpa only [map_zero, add_zero, add_sub_cancel_right] using h
    exact Int.cast_inj.mp (hleft.symm.trans hright)
  have hw₂ := (hedge 2).1
  change wind 2 = m 1 - m 0 at hw₂
  rw [hm0, sub_zero] at hw₂
  have h₂ := (hedge 2).2
  have h₁ := (hedge 1).2
  have h₀ := (hedge 0).2
  change P 2 = B 1 - B 0 - (K (wind 2) (m 0) : ℚ) at h₂
  change P 1 = B 2 - B 0 - (K (wind 1) (m 0) : ℚ) at h₁
  change P 0 = B 2 - B 1 - (K (wind 0) (m 1) : ℚ) at h₀
  rw [h₀, h₁, h₂, hm0, hzero (wind 1), hzero (wind 2), hw₂]
  ring

#print axioms localFrameWindingPrimitive_triangle_aux

end HodgeLean.Foundations.Library.Families
