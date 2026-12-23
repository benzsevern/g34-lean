module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cRadial
public import HodgeLean.Foundations.Library.Families.TentMoveDefs

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cRadial.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open scoped Topology

/-- Port of `b6m_plane_eq_single`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_plane_eq_single` (`HurwitzFamilyMarkedB62cRadial.lean:30`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_plane_eq_single {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (i : Fin n) (z : ℂ) (hz : z ∈ Metric.closedBall (b i) r) :
    tentPlane b t r z = z + (max 0 (1 - dist z (b i) / r)) • (t i - b i) := by
  have hr := hb.1
  unfold tentPlane
  congr 1
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hj : r < dist z (b j) := by
      apply lt_of_not_ge
      intro hj
      exact Set.disjoint_left.mp (hb.2 hji) hj hz
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr hj.le)), zero_smul]
  · simp

/-- Port of `b6m_plane_eventually_id`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_plane_eventually_id` (`HurwitzFamilyMarkedB62cRadial.lean:45`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_plane_eventually_id {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (z : ℂ) (hz : ∀ i, r < dist z (b i)) :
    tentPlane b t r =ᶠ[𝓝 z] id := by
  have hr := hb.1
  have he : ∀ᶠ x in 𝓝 z, ∀ i, r < dist x (b i) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (hz i)
  filter_upwards [he] with x hx
  change x + ∑ i : Fin n, (max 0 (1 - dist x (b i) / r)) • (t i - b i) = x
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro i _
  rw [max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr (hx i).le)), zero_smul]

/-- Port of `b6m_plane_regular_orientation`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_plane_regular_orientation` (`HurwitzFamilyMarkedB62cRadial.lean:60`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_plane_regular_orientation {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (ht : t ∈ tentPolydisc b r) (z : ℂ)
    (hz : ∀ i, z ≠ b i ∧ dist z (b i) ≠ r) :
    DifferentiableAt ℝ (tentPlane b t r) z ∧ ∀ v w : ℂ,
      SignType.sign (b3_orient ℂ (fderiv ℝ (tentPlane b t r) z v)
        (fderiv ℝ (tentPlane b t r) z w)) = SignType.sign (b3_orient ℂ v w) := by
  have hr := hb.1
  by_cases hi : ∃ i, dist z (b i) < r
  · obtain ⟨i, hi⟩ := hi
    have he : tentPlane b t r =ᶠ[𝓝 z]
        (fun x : ℂ ↦ x + (max 0 (1 - dist x (b i) / r)) • (t i - b i)) := by
      have hn : Metric.ball (b i) (r) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hi
      filter_upwards [hn] with x hx
      exact tm_plane_eq_single b t hb i x (Metric.ball_subset_closedBall hx)
    have hd := b6m_radial_tent_differentiable (b i) z (r) hr (hz i).1 (hz i).2
    refine ⟨(differentiableAt_id.add (hd.smul_const (t i - b i))).congr_of_eventuallyEq he, ?_⟩
    intro v w
    rw [he.fderiv_eq]
    exact b6m_radial_shift_orientation (b i) z (t i - b i) (r) hr
      (hz i).1 (hz i).2 (by simpa only [Metric.mem_ball, dist_eq_norm] using ht i) v w
  · have hout : ∀ i, r < dist z (b i) := by
      intro i
      exact (lt_or_gt_of_ne (hz i).2).resolve_left (fun h ↦ hi ⟨i, h⟩)
    have he := tm_plane_eventually_id b t hb z hout
    refine ⟨differentiableAt_id.congr_of_eventuallyEq he, fun v w ↦ ?_⟩
    rw [he.fderiv_eq, fderiv_id]
    rfl

/-- Port of `b6m_plane_regular_derivative_injective`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_plane_regular_derivative_injective` (`HurwitzFamilyMarkedB62cRadial.lean:88`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_plane_regular_derivative_injective {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (ht : t ∈ tentPolydisc b r) (z : ℂ)
    (hz : ∀ i, z ≠ b i ∧ dist z (b i) ≠ r) :
    Function.Injective (fderiv ℝ (tentPlane b t r) z) := by
  change Function.Injective (fderiv ℝ (tentPlane b t r) z).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  change v = 0
  by_contra hv0
  have hs := (tm_plane_regular_orientation b t hb ht z hz).2 v (Complex.I • v)
  have hv' : fderiv ℝ (tentPlane b t r) z v = 0 := hv
  rw [hv'] at hs
  have hzero : b3_orient ℂ 0 (fderiv ℝ (tentPlane b t r) z (Complex.I • v)) = 0 := by
    simp [b3_orient]
  rw [hzero, sign_zero, sign_pos (b3A_orient_I v hv0)] at hs
  exact zero_ne_one hs


/-- The summed tent displacement is continuous (no B6 counterpart).
Source: `tentPlane` (`TentMoveDefs`), a finite sum of continuous maps. -/
theorem tm_plane_continuous {n : ℕ} (b t : Fin n → ℂ) (r : ℝ) :
    Continuous (tentPlane b t r) := by
  unfold tentPlane
  fun_prop

/-- The summed tent displacement is the identity off a compact set (no B6 counterpart).
Source: `tm_plane_eventually_id` and compactness of a finite union of closed discs. -/
theorem tm_plane_eventually_id_cocompact {n : ℕ} (b t : Fin n → ℂ) {r : ℝ}
    (hb : tentAdmissible b r) : tentPlane b t r =ᶠ[Filter.cocompact ℂ] id := by
  have hK : IsCompact (⋃ i, Metric.closedBall (b i) r) :=
    isCompact_iUnion fun i ↦ isCompact_closedBall _ _
  filter_upwards [hK.compl_mem_cocompact] with z hz
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Metric.mem_closedBall,
    not_le] at hz
  change z + ∑ i : Fin n, (max 0 (1 - dist z (b i) / r)) • (t i - b i) = z
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro i _
  rw [max_eq_left (sub_nonpos.mpr ((one_le_div hb.1).mpr (hz i).le)), zero_smul]

/-- The sphere extension of a tent move is continuous;
replaces the use of `b6t_homeomorph` in the B6 proofs.
Source: `OnePoint.continuous_map` with `tm_plane_eventually_id_cocompact`. -/
theorem tm_sphere_continuous {n : ℕ} (b t : Fin n → ℂ) {r : ℝ}
    (hb : tentAdmissible b r) : Continuous (tentSphere b t r) := by
  apply OnePoint.continuous_map (tm_plane_continuous b t r)
  rw [Filter.coclosedCompact_eq_cocompact]
  exact Filter.tendsto_id.congr' (tm_plane_eventually_id_cocompact b t hb).symm

end HodgeLean.Foundations.Library.Families.TentMovePort
