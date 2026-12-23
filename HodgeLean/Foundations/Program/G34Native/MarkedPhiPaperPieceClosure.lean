module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScopeDefs
import HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputsProofs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program
open scoped UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScope

open MarkedFullBaseCentredChart MarkedFullBaseGlobalSheet
open MarkedPaperBase (rootPolydisc)

/-- Radial shrinking fixes both endpoints and represents the path inside the smaller polydisc.
Source: G34 v1.5, §8.1, Lemma 8.2 (local punctured polydisc). -/
public theorem rootPolydisc_path_surjective_aux (r : ℝ) (hr1 : r ≤ 1) (w w' : rootPolydisc 17 r) :
    Function.Surjective (fun γ : Path w w' ↦
      Path.Homotopic.Quotient.mk (γ.map (rootInclusion hr1).continuous)) := by
  intro p
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have hX : ∀ (x : boundary_punctured 17) (k : Fin 17), 0 < ‖x.val k‖ ∧ ‖x.val k‖ < 1 :=
    fun x k ↦ (show ∀ j, x.val j ∈ e1_punctured from x.property) k
  -- Coordinatewise radii `s k = max ‖w k‖ ‖w' k‖`, strictly between `0` and `r`.
  obtain ⟨s, hs0, hsr, hws, hw's⟩ : ∃ s : Fin 17 → ℝ, (∀ k, 0 < s k) ∧ (∀ k, s k < r) ∧
      (∀ k, ‖w.val k‖ ≤ s k) ∧ ∀ k, ‖w'.val k‖ ≤ s k :=
    ⟨fun k ↦ max ‖w.val k‖ ‖w'.val k‖, fun k ↦ lt_max_of_lt_left (w.property k).1,
      fun k ↦ max_lt (w.property k).2 (w'.property k).2, fun k ↦ le_max_left _ _,
      fun k ↦ le_max_right _ _⟩
  -- The radial factor `m x k = min 1 (s k / ‖x k‖)`.
  obtain ⟨m, hmc, hm0, hm1, hms, hmend⟩ : ∃ m : boundary_punctured 17 → Fin 17 → ℝ,
      (∀ k, Continuous fun x ↦ m x k) ∧ (∀ x k, 0 < m x k) ∧ (∀ x k, m x k ≤ 1) ∧
      (∀ x k, m x k * ‖x.val k‖ ≤ s k) ∧ ∀ x k, ‖x.val k‖ ≤ s k → m x k = 1 :=
    ⟨fun x k ↦ min 1 (s k / ‖x.val k‖),
      fun k ↦ continuous_const.min (continuous_const.div
        ((continuous_apply k).comp continuous_subtype_val).norm fun x ↦ (hX x k).1.ne'),
      fun x k ↦ lt_min one_pos (div_pos (hs0 k) (hX x k).1),
      fun _ _ ↦ min_le_left _ _,
      fun x k ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_eq
        (div_mul_cancel₀ _ (hX x k).1.ne'),
      fun x k h ↦ min_eq_left ((one_le_div (hX x k).1).2 h)⟩
  have hscale : ∀ (c : ℝ) (z : ℂ), 0 ≤ c → ‖(c : ℂ) * z‖ = c * ‖z‖ := fun c z hc ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have hl : ∀ (t : unitInterval) (c : ℝ), 0 < c → c ≤ 1 →
      0 < 1 - (t : ℝ) + t * c ∧ 1 - (t : ℝ) + t * c ≤ 1 := fun t c hc0 hc1 ↦
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hc1)],
      by nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hc1)]⟩
  -- Each stage of the homotopy stays in the punctured unit polydisc.
  have hHmem : ∀ (t : unitInterval) (x : boundary_punctured 17),
      (fun k ↦ ((1 - (t : ℝ) + t * m x k : ℝ) : ℂ) * x.val k) ∈ boundary_punctured 17 :=
    fun t x k ↦ by
      obtain ⟨h0, h1⟩ := hl t (m x k) (hm0 x k) (hm1 x k)
      show 0 < ‖((1 - (t : ℝ) + t * m x k : ℝ) : ℂ) * x.val k‖ ∧
        ‖((1 - (t : ℝ) + t * m x k : ℝ) : ℂ) * x.val k‖ < 1
      rw [hscale _ _ h0.le]
      exact ⟨mul_pos h0 (hX x k).1,
        (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt (hX x k).2⟩
  -- The final stage lands in the punctured polydisc of radius `r`.
  have hRmem : ∀ x : boundary_punctured 17,
      (fun k ↦ ((m x k : ℝ) : ℂ) * x.val k) ∈ rootPolydisc 17 r := fun x k ↦ by
    show 0 < ‖((m x k : ℝ) : ℂ) * x.val k‖ ∧ ‖((m x k : ℝ) : ℂ) * x.val k‖ < r
    rw [hscale _ _ (hm0 x k).le]
    exact ⟨mul_pos (hm0 x k) (hX x k).1, (hms x k).trans_lt (hsr k)⟩
  let δ : Path w w' :=
    { toFun := fun t ↦ ⟨fun k ↦ ((m (γ t) k : ℝ) : ℂ) * (γ t).val k, hRmem (γ t)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
        exact (Complex.continuous_ofReal.comp ((hmc k).comp γ.continuous)).mul
          ((continuous_apply k).comp (continuous_subtype_val.comp γ.continuous))
      source' := by
        refine Subtype.ext (funext fun k ↦ ?_)
        show ((m (γ 0) k : ℝ) : ℂ) * (γ 0).val k = w.val k
        rw [γ.source, hmend (rootInclusion hr1 w) k (hws k), Complex.ofReal_one, one_mul]
        rfl
      target' := by
        refine Subtype.ext (funext fun k ↦ ?_)
        show ((m (γ 1) k : ℝ) : ℂ) * (γ 1).val k = w'.val k
        rw [γ.target, hmend (rootInclusion hr1 w') k (hw's k), Complex.ofReal_one, one_mul]
        rfl }
  refine ⟨δ, ?_⟩
  show Path.Homotopic.Quotient.mk (δ.map (rootInclusion hr1).continuous) =
    Path.Homotopic.Quotient.mk γ
  have hγ : Continuous fun q : unitInterval × unitInterval ↦ γ q.2 :=
    γ.continuous.comp continuous_snd
  have ht : Continuous fun q : unitInterval × unitInterval ↦ (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨
    { toFun := fun q ↦ ⟨fun k ↦ ((1 - (q.1 : ℝ) + q.1 * m (γ q.2) k : ℝ) : ℂ) * (γ q.2).val k,
        hHmem q.1 (γ q.2)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
        exact (Complex.continuous_ofReal.comp ((continuous_const.sub ht).add
          (ht.mul ((hmc k).comp hγ)))).mul
            ((continuous_apply k).comp (continuous_subtype_val.comp hγ))
      map_zero_left := fun t ↦ Subtype.ext (funext fun k ↦ by
        show ((1 - ((0 : unitInterval) : ℝ) + ((0 : unitInterval) : ℝ) * m (γ t) k : ℝ) : ℂ) *
          (γ t).val k = (γ t).val k
        simp)
      map_one_left := fun t ↦ Subtype.ext (funext fun k ↦ by
        show ((1 - ((1 : unitInterval) : ℝ) + ((1 : unitInterval) : ℝ) * m (γ t) k : ℝ) : ℂ) *
          (γ t).val k = ((m (γ t) k : ℝ) : ℂ) * (γ t).val k
        simp)
      prop' := fun t x hx ↦ by
        rcases hx with rfl | hx
        · refine Subtype.ext (funext fun k ↦ ?_)
          show ((1 - (t : ℝ) + t * m (γ 0) k : ℝ) : ℂ) * (γ 0).val k = (γ 0).val k
          rw [γ.source, hmend (rootInclusion hr1 w) k (hws k)]
          simp
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          refine Subtype.ext (funext fun k ↦ ?_)
          show ((1 - (t : ℝ) + t * m (γ 1) k : ℝ) : ℂ) * (γ 1).val k = (γ 1).val k
          rw [γ.target, hmend (rootInclusion hr1 w') k (hw's k)]
          simp }⟩)

/-- Subdivide a path inside the smaller polydisc into chart pieces with endpoints there.
Source: G34 v1.5, §8.1, Lemma 8.2 (local punctured polydisc). -/
public theorem paperPiece_closure_of_path_aux (r : ℝ) (hr1 : r ≤ 1) {w w' : rootPolydisc 17 r}
    (γ : Path w w') :
    (paperPiece r).multiplicativeClosure
      (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from
        Path.Homotopic.Quotient.mk (γ.map (rootInclusion hr1).continuous)) := by
  -- Subdivide the fixed representative along the printed windows; every subdivision point
  -- lies on `γ`, hence in the radius-`r` polydisc.
  let P := γ.map (rootInclusion hr1).continuous
  obtain ⟨t, ht, _, ⟨N, hN⟩, hsub⟩ :=
    exists_chart_subpaths P (MarkedPhiFullBasePieces.chartWindow global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
      (fun u ↦ ⟨P u, MarkedCompactTotal.MarkedCompactFibreSeam.canonicalPatchParameter (P u),
        Joined.refl _, rfl⟩)
  have segment (k : ℕ) : paperPiece r
      (show FundamentalGroupoid.mk (P (t k)) ⟶ FundamentalGroupoid.mk (P (t (k + 1)))
        from Path.Homotopic.Quotient.mk (P.subpath (t k) (t (k + 1)))) := by
    obtain ⟨c, hc⟩ := hsub k
    exact ⟨⟨P.subpath (t k) (t (k + 1)), c, rfl, hc⟩, (γ (t k)).property,
      (γ (t (k + 1))).property⟩
  have chain (k : ℕ) : (paperPiece r).multiplicativeClosure
      (show FundamentalGroupoid.mk (P 0) ⟶ FundamentalGroupoid.mk (P (t k))
        from Path.Homotopic.Quotient.mk (P.subpath 0 (t k))) := by
    induction k with
    | zero =>
      rw [ht, Path.subpath_self]
      exact MorphismProperty.multiplicativeClosure.id _
    | succ k ih =>
      have h := MorphismProperty.multiplicativeClosure.comp_of _ _ ih (segment k)
      have he := Path.Homotopic.mk_subpath_trans_mk_subpath P 0 (t k) (t (k + 1))
      exact he ▸ h
  have hf := chain N
  rw [hN N le_rfl, Path.subpath_zero_one] at hf
  have cast_mem {a a' z z' : boundary_punctured 17} (q : Path a z) (ha : a' = a) (hz : z' = z)
      (hq : (paperPiece r).multiplicativeClosure
        (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk z from
          Path.Homotopic.Quotient.mk q)) :
      (paperPiece r).multiplicativeClosure
        (show FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk z' from
          Path.Homotopic.Quotient.mk (q.cast ha hz)) := by
    subst a'
    subst z'
    exact hq
  exact cast_mem _ P.source.symm P.target.symm hf

/-- Represent the homotopy class by a concatenation of chart pieces inside the smaller polydisc.
Source: G34 v1.5, §8.1, Lemma 8.2 (local punctured polydisc). -/
public theorem paperPiece_closure_aux (r : ℝ) (hr1 : r ≤ 1) (w w' : rootPolydisc 17 r)
    (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')) :
    (paperPiece r).multiplicativeClosure
      (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') from p) := by
  obtain ⟨γ, rfl⟩ := rootPolydisc_path_surjective_aux r hr1 w w' p
  exact paperPiece_closure_of_path_aux r hr1 γ

#print axioms rootPolydisc_path_surjective_aux
#print axioms paperPiece_closure_of_path_aux
#print axioms paperPiece_closure_aux

end HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScope
