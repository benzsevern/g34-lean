module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Bornology.BoundedOperation
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-!
Proofs for the winding layer: the winding homomorphism of a continuous map into
`ℂ \ {0}` and the cross-ratio of four labelled points as a continuous unit on ordered
configurations in `OnePoint ℂ`.
Source: Hatcher, Algebraic Topology, §1.1 and §1.3; F. Brown, "Multiple zeta values and
periods of moduli spaces M̄₀,ₙ", Ann. Sci. Éc. Norm. Supér. (4) 42 (2009), §2.
-/

noncomputable section

namespace HodgeLean.Foundations.NonzeroWindingProofs

open Complex

/-- The exponential as a map `ℂ → ℂ \ {0}`.
Source: Mathlib `Complex.isCoveringMap_exp`. -/
abbrev expUnit : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨_, z.exp_ne_zero⟩

theorem expUnit_cov : IsCoveringMap expUnit := Complex.isCoveringMap_exp

theorem log_mem_fiber (y : {z : ℂ // z ≠ 0}) : Complex.log y ∈ expUnit ⁻¹' {y} :=
  Subtype.ext (Complex.exp_log y.2)

theorem exp_fiber {y : {z : ℂ // z ≠ 0}} (e : expUnit ⁻¹' {y}) : exp (e : ℂ) = y :=
  congrArg Subtype.val e.2

/-- Monodromy of `exp` commutes with the deck translations `+ 2πi m`. -/
theorem monodromy_shift {y y' : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient y y')
    (e e' : expUnit ⁻¹' {y}) (m : ℤ) (he : (e' : ℂ) = e + m * (2 * Real.pi * I)) :
    ((IsCoveringMap.monodromy expUnit_cov) γ e' : ℂ) =
      (IsCoveringMap.monodromy expUnit_cov) γ e + m * (2 * Real.pi * I) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk P => ?_
  have hP0 : P 0 = expUnit e := by rw [P.source]; exact e.2.symm
  let Γ := (IsCoveringMap.liftPath expUnit_cov) P e hP0
  let Γ' : C(unitInterval, ℂ) := ⟨fun t ↦ Γ t + m * (2 * Real.pi * I), by fun_prop⟩
  have hpΓ' : expUnit ∘ Γ' = P := by
    funext t
    apply Subtype.ext
    change exp (Γ t + m * (2 * Real.pi * I)) = (P t : ℂ)
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    exact congrArg Subtype.val (congrFun ((IsCoveringMap.liftPath_lifts expUnit_cov) P e hP0) t)
  have hΓ'0 : Γ' 0 = e' := by
    change Γ 0 + _ = _
    rw [(IsCoveringMap.liftPath_zero expUnit_cov), he]
  rw [(IsCoveringMap.monodromy_eq_apply_one expUnit_cov) hpΓ' hΓ'0,
    (IsCoveringMap.coe_monodromy_mk expUnit_cov)]
  rfl

theorem exists_loopWinding {y : {z : ℂ // z ≠ 0}} (q : Path.Homotopic.Quotient y y) :
    ∃ n : ℤ, ((IsCoveringMap.monodromy expUnit_cov) q ⟨_, log_mem_fiber y⟩ : ℂ) =
      Complex.log y + n * (2 * Real.pi * I) := by
  apply exp_eq_exp_iff_exists_int.mp
  rw [exp_fiber, exp_log y.2]

/-- The winding number of a loop class in `ℂ \ {0}`: the lift along `exp` from `log y`
ends at `log y + 2πi n`.
Source: Hatcher, Algebraic Topology, §1.1 and §1.3. -/
def loopWinding {y : {z : ℂ // z ≠ 0}} (q : Path.Homotopic.Quotient y y) : ℤ :=
  (exists_loopWinding q).choose

theorem two_pi_I_ne_zero' : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero

theorem monodromy_loop {y : {z : ℂ // z ≠ 0}} (q : Path.Homotopic.Quotient y y)
    (e : expUnit ⁻¹' {y}) :
    ((IsCoveringMap.monodromy expUnit_cov) q e : ℂ) = e + loopWinding q * (2 * Real.pi * I) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (e : ℂ) = Complex.log y + m * (2 * Real.pi * I) :=
    exp_eq_exp_iff_exists_int.mp (by rw [exp_fiber, exp_log y.2])
  rw [monodromy_shift q ⟨_, log_mem_fiber y⟩ e m hm, (exists_loopWinding q).choose_spec, hm]
  change _ = _ + ((exists_loopWinding q).choose : ℂ) * _
  ring

theorem loopWinding_eq {y : {z : ℂ // z ≠ 0}} (q : Path.Homotopic.Quotient y y)
    (e : expUnit ⁻¹' {y}) (n : ℤ)
    (h : ((IsCoveringMap.monodromy expUnit_cov) q e : ℂ) = e + n * (2 * Real.pi * I)) :
    loopWinding q = n := by
  rw [monodromy_loop] at h
  exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero' (add_left_cancel h)

theorem loopWinding_of_lift {y : {z : ℂ // z ≠ 0}} (P : Path y y) (θ : C(unitInterval, ℂ))
    (hθ : ∀ t, exp (θ t) = P t) (n : ℤ) (hn : θ 1 - θ 0 = n * (2 * Real.pi * I)) :
    loopWinding (Path.Homotopic.Quotient.mk P) = n := by
  have hmem : θ 0 ∈ expUnit ⁻¹' {y} := by
    apply Subtype.ext
    change exp (θ 0) = y
    rw [hθ 0, P.source]
  have hpθ : expUnit ∘ θ = P := by
    funext t
    exact Subtype.ext (hθ t)
  apply loopWinding_eq _ ⟨θ 0, hmem⟩ n
  rw [(IsCoveringMap.monodromy_eq_apply_one expUnit_cov) hpθ rfl]
  change θ 1 = θ 0 + _
  rw [← hn]
  ring

theorem loopWinding_trans {y : {z : ℂ // z ≠ 0}} (q r : Path.Homotopic.Quotient y y) :
    loopWinding (q.trans r) = loopWinding q + loopWinding r := by
  apply loopWinding_eq _ ⟨_, log_mem_fiber y⟩
  rw [(IsCoveringMap.monodromy_trans_apply expUnit_cov), monodromy_loop r, monodromy_loop q]
  push_cast
  ring

theorem quotient_map_trans {X : Type*} [TopologicalSpace X] (f : C(X, {z : ℂ // z ≠ 0}))
    {a b c : X} (γ : Path.Homotopic.Quotient a b) (δ : Path.Homotopic.Quotient b c) :
    (γ.trans δ).map f = (γ.map f).trans (δ.map f) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk R => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans P R f.continuous)

/-- The winding homomorphism of a continuous map into `ℂ \ {0}`.
Source: Hatcher, Algebraic Topology, §1.1 and §1.3. -/
def windingHom {X : Type*} [TopologicalSpace X] (f : C(X, {z : ℂ // z ≠ 0})) (x : X) :
    FundamentalGroup X x →* Multiplicative ℤ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (loopWinding ((FundamentalGroup.toPath g).map f)))
    fun g h ↦ by
      change Multiplicative.ofAdd (loopWinding
        (((FundamentalGroup.toPath h).trans (FundamentalGroup.toPath g)).map f)) = _
      rw [quotient_map_trans, loopWinding_trans, add_comm]
      rfl

/-- The chart `z ↦ 1 / (z - w)`, `∞ ↦ 0`, of `OnePoint ℂ \ {w}`.
Source: Ahlfors, Complex Analysis, ch. 1, §2.4 (the extended plane). -/
def chart (w : ℂ) (z : OnePoint ℂ) : ℂ := OnePoint.elim z 0 (fun x ↦ (x - w)⁻¹)

theorem continuousAt_chart (w : ℂ) (z : OnePoint ℂ) (hz : z ≠ (w : OnePoint ℂ)) :
    ContinuousAt (chart w) z := by
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    have h : Filter.Tendsto (fun x : ℂ ↦ (x - w)⁻¹) (Bornology.cobounded ℂ) (nhds 0) :=
      Filter.tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded w)
    exact h
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    have hx : x - w ≠ 0 := sub_ne_zero.mpr fun e ↦ hz (by rw [e])
    have h : ContinuousAt (fun y : ℂ ↦ (y - w)⁻¹) x :=
      (continuousAt_id.sub continuousAt_const).inv₀ hx
    exact h

theorem chart_inj (w : ℂ) {z z' : OnePoint ℂ} (hz : z ≠ (w : OnePoint ℂ))
    (hz' : z' ≠ (w : OnePoint ℂ)) (h : chart w z = chart w z') : z = z' := by
  induction z using OnePoint.rec with
  | infty =>
    induction z' using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hy : y - w ≠ 0 := sub_ne_zero.mpr fun e ↦ hz' (by rw [e])
      exact absurd h.symm (inv_ne_zero hy)
  | coe x =>
    have hx : x - w ≠ 0 := sub_ne_zero.mpr fun e ↦ hz (by rw [e])
    induction z' using OnePoint.rec with
    | infty => exact absurd h (inv_ne_zero hx)
    | coe y =>
      have h' : (x - w)⁻¹ = (y - w)⁻¹ := h
      rw [inv_inj, sub_left_inj] at h'
      rw [h']

/-- Changing the chart centre from `w` to `w'` is the Möbius map `s ↦ s / (1 + (w - w') s)`. -/
theorem chart_change (w w' : ℂ) (z : OnePoint ℂ) (hz : z ≠ (w : OnePoint ℂ))
    (hz' : z ≠ (w' : OnePoint ℂ)) :
    1 + (w - w') * chart w z ≠ 0 ∧ chart w' z = chart w z / (1 + (w - w') * chart w z) := by
  induction z using OnePoint.rec with
  | infty =>
    change 1 + (w - w') * 0 ≠ 0 ∧ (0 : ℂ) = 0 / (1 + (w - w') * 0)
    rw [mul_zero, add_zero, zero_div]
    exact ⟨one_ne_zero, rfl⟩
  | coe x =>
    have hx : x - w ≠ 0 := sub_ne_zero.mpr fun e ↦ hz (by rw [e])
    have hx' : x - w' ≠ 0 := sub_ne_zero.mpr fun e ↦ hz' (by rw [e])
    have hk : 1 + (w - w') * (x - w)⁻¹ = (x - w') / (x - w) := by
      field_simp
      ring
    change 1 + (w - w') * (x - w)⁻¹ ≠ 0 ∧ (x - w')⁻¹ = (x - w)⁻¹ / (1 + (w - w') * (x - w)⁻¹)
    rw [hk]
    refine ⟨div_ne_zero hx' hx, ?_⟩
    rw [div_div_eq_mul_div, inv_mul_cancel₀ hx, one_div]

/-- The affine cross-ratio `(a - c)(b - d) / ((a - d)(b - c))`. -/
def crs (sa sb sc sd : ℂ) : ℂ := (sa - sc) * (sb - sd) / ((sa - sd) * (sb - sc))

theorem sub_mobius {δ x y : ℂ} (hx : 1 + δ * x ≠ 0) (hy : 1 + δ * y ≠ 0) :
    x / (1 + δ * x) - y / (1 + δ * y) = (x - y) / ((1 + δ * x) * (1 + δ * y)) := by
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem crs_mobius (δ sa sb sc sd : ℂ) (ha : 1 + δ * sa ≠ 0) (hb : 1 + δ * sb ≠ 0)
    (hc : 1 + δ * sc ≠ 0) (hd : 1 + δ * sd ≠ 0) (had : sa - sd ≠ 0) (hbc : sb - sc ≠ 0) :
    crs (sa / (1 + δ * sa)) (sb / (1 + δ * sb)) (sc / (1 + δ * sc)) (sd / (1 + δ * sd)) =
      crs sa sb sc sd := by
  unfold crs
  rw [sub_mobius ha hc, sub_mobius hb hd, sub_mobius ha hd, sub_mobius hb hc,
    div_mul_div_comm, div_mul_div_comm, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) (mul_ne_zero hb hd))
      (mul_ne_zero had hbc)) (mul_ne_zero had hbc)]
  ring

theorem sub_inv_chart {w x y : ℂ} (hx : x - w ≠ 0) (hy : y - w ≠ 0) :
    (x - w)⁻¹ - (y - w)⁻¹ = (y - x) / ((x - w) * (y - w)) := by
  rw [inv_sub_inv hx hy]
  congr 1
  ring

theorem crs_chart (w za zb zc zd : ℂ) (ha : za - w ≠ 0) (hb : zb - w ≠ 0) (hc : zc - w ≠ 0)
    (hd : zd - w ≠ 0) (had : za - zd ≠ 0) (hbc : zb - zc ≠ 0) :
    crs (za - w)⁻¹ (zb - w)⁻¹ (zc - w)⁻¹ (zd - w)⁻¹ = crs za zb zc zd := by
  unfold crs
  rw [sub_inv_chart ha hc, sub_inv_chart hb hd, sub_inv_chart ha hd, sub_inv_chart hb hc]
  have hda : zd - za ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr had
  have hcb : zc - zb ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hbc
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) (mul_ne_zero hb hd))
      (mul_ne_zero hda hcb)) (mul_ne_zero had hbc)]
  ring

theorem exists_avoid {n : ℕ} (p : Fin n → OnePoint ℂ) : ∃ w : ℂ, ∀ i, p i ≠ (w : OnePoint ℂ) := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun i ↦ OnePoint.elim (p i) 0 id)
  refine ⟨w, fun i h ↦ hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
  rw [h]
  rfl

/-- The cross-ratio of the labels `a b c d` of a configuration, read in the chart centred
at `w`. -/
def crAt {n : ℕ} (a b c d : Fin n) (w : ℂ) (p : Fin n → OnePoint ℂ) : ℂ :=
  crs (chart w (p a)) (chart w (p b)) (chart w (p c)) (chart w (p d))

theorem crAt_indep {n : ℕ} {a b c d : Fin n} (had : a ≠ d) (hbc : b ≠ c)
    {p : Fin n → OnePoint ℂ} (hp : Function.Injective p) {w w' : ℂ}
    (hw : ∀ i, p i ≠ (w : OnePoint ℂ)) (hw' : ∀ i, p i ≠ (w' : OnePoint ℂ)) :
    crAt a b c d w' p = crAt a b c d w p := by
  obtain ⟨ka, ea⟩ := chart_change w w' (p a) (hw a) (hw' a)
  obtain ⟨kb, eb⟩ := chart_change w w' (p b) (hw b) (hw' b)
  obtain ⟨kc, ec⟩ := chart_change w w' (p c) (hw c) (hw' c)
  obtain ⟨kd, ed⟩ := chart_change w w' (p d) (hw d) (hw' d)
  unfold crAt
  rw [ea, eb, ec, ed]
  exact crs_mobius _ _ _ _ _ ka kb kc kd
    (sub_ne_zero.mpr fun h ↦ had (hp (chart_inj w (hw a) (hw d) h)))
    (sub_ne_zero.mpr fun h ↦ hbc (hp (chart_inj w (hw b) (hw c) h)))

theorem crAt_ne_zero {n : ℕ} {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) {p : Fin n → OnePoint ℂ} (hp : Function.Injective p) {w : ℂ}
    (hw : ∀ i, p i ≠ (w : OnePoint ℂ)) : crAt a b c d w p ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr fun h ↦ hac (hp (chart_inj w (hw a) (hw c) h)))
      (sub_ne_zero.mpr fun h ↦ hbd (hp (chart_inj w (hw b) (hw d) h))))
    (mul_ne_zero (sub_ne_zero.mpr fun h ↦ had (hp (chart_inj w (hw a) (hw d) h)))
      (sub_ne_zero.mpr fun h ↦ hbc (hp (chart_inj w (hw b) (hw c) h))))

theorem continuousAt_crAt {n : ℕ} {a b c d : Fin n} (had : a ≠ d) (hbc : b ≠ c) {w : ℂ}
    (p₀ : {p : Fin n → OnePoint ℂ // Function.Injective p})
    (hw : ∀ i, p₀.val i ≠ (w : OnePoint ℂ)) :
    ContinuousAt (fun p : {p : Fin n → OnePoint ℂ // Function.Injective p} ↦
      crAt a b c d w p.val) p₀ := by
  have hc : ∀ i, ContinuousAt
      (fun p : {p : Fin n → OnePoint ℂ // Function.Injective p} ↦ chart w (p.val i)) p₀ := by
    intro i
    have h1 : ContinuousAt
        (fun p : {p : Fin n → OnePoint ℂ // Function.Injective p} ↦ p.val i) p₀ :=
      ((continuous_apply i).comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (g := chart w)
      (f := fun p : {p : Fin n → OnePoint ℂ // Function.Injective p} ↦ p.val i)
      (continuousAt_chart w (p₀.val i) (hw i)) h1
  exact (((hc a).sub (hc c)).mul ((hc b).sub (hc d))).div
    (((hc a).sub (hc d)).mul ((hc b).sub (hc c)))
    (mul_ne_zero (sub_ne_zero.mpr fun h ↦ had (p₀.2 (chart_inj w (hw a) (hw d) h)))
      (sub_ne_zero.mpr fun h ↦ hbc (p₀.2 (chart_inj w (hw b) (hw c) h))))

end HodgeLean.Foundations.NonzeroWindingProofs

namespace HodgeLean.Foundations.NonzeroWinding

set_option maxHeartbeats 400000 in
theorem nonzero_winding_hom_aux {X : Type*} [TopologicalSpace X]
    (f : C(X, {z : ℂ // z ≠ 0})) (x : X) :
    ∃ w : FundamentalGroup X x →* Multiplicative ℤ,
      ∀ (γ : Path x x) (θ : C(unitInterval, ℂ)) (n : ℤ),
        (∀ t, ((f (γ t) : {z : ℂ // z ≠ 0}) : ℂ) = Complex.exp (θ t)) →
        θ 1 - θ 0 = (n : ℂ) * (2 * Real.pi * Complex.I) →
        w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          Multiplicative.ofAdd n := by
  refine ⟨HodgeLean.Foundations.NonzeroWindingProofs.windingHom f x, fun γ θ n hθ hn ↦ ?_⟩
  change Multiplicative.ofAdd (HodgeLean.Foundations.NonzeroWindingProofs.loopWinding
    (Path.Homotopic.Quotient.mk (γ.map f.continuous))) = _
  rw [HodgeLean.Foundations.NonzeroWindingProofs.loopWinding_of_lift _ θ
    (fun t ↦ (hθ t).symm) n hn]

set_option maxHeartbeats 400000 in
theorem cross_ratio_unit_aux {n : ℕ} (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ u : C({p : Fin n → OnePoint ℂ // Function.Injective p}, {z : ℂ // z ≠ 0}),
      ∀ (p : {p : Fin n → OnePoint ℂ // Function.Injective p}) (z : Fin n → ℂ),
        (∀ i, p.val i = (z i : OnePoint ℂ)) →
        ((u p : {z : ℂ // z ≠ 0}) : ℂ) =
          (z a - z c) * (z b - z d) / ((z a - z d) * (z b - z c)) := by
  classical
  let W : {p : Fin n → OnePoint ℂ // Function.Injective p} → ℂ := fun p ↦
    (HodgeLean.Foundations.NonzeroWindingProofs.exists_avoid p.val).choose
  have hW : ∀ p : {p : Fin n → OnePoint ℂ // Function.Injective p}, ∀ i,
      p.val i ≠ ((W p : ℂ) : OnePoint ℂ) := fun p ↦
    (HodgeLean.Foundations.NonzeroWindingProofs.exists_avoid p.val).choose_spec
  have hcont : Continuous (fun p : {p : Fin n → OnePoint ℂ // Function.Injective p} ↦
      HodgeLean.Foundations.NonzeroWindingProofs.crAt a b c d (W p) p.val) := by
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    refine (HodgeLean.Foundations.NonzeroWindingProofs.continuousAt_crAt had hbc p₀
      (hW p₀)).congr ?_
    have hopen : IsOpen (⋂ i, {p : {p : Fin n → OnePoint ℂ // Function.Injective p} |
        p.val i ≠ ((W p₀ : ℂ) : OnePoint ℂ)}) :=
      isOpen_iInter_of_finite fun i ↦
        isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
    filter_upwards [hopen.mem_nhds (Set.mem_iInter.mpr (hW p₀))] with p hp
    exact HodgeLean.Foundations.NonzeroWindingProofs.crAt_indep had hbc p.2 (hW p)
      (Set.mem_iInter.mp hp)
  refine ⟨⟨fun p ↦ ⟨HodgeLean.Foundations.NonzeroWindingProofs.crAt a b c d (W p) p.val,
    HodgeLean.Foundations.NonzeroWindingProofs.crAt_ne_zero hac had hbc hbd p.2 (hW p)⟩,
    hcont.subtype_mk _⟩, fun p z hz ↦ ?_⟩
  change HodgeLean.Foundations.NonzeroWindingProofs.crAt a b c d (W p) p.val = _
  have hzw : ∀ i, z i - W p ≠ 0 := fun i ↦ sub_ne_zero.mpr fun e ↦ hW p i (by rw [hz i, e])
  unfold HodgeLean.Foundations.NonzeroWindingProofs.crAt
  rw [hz a, hz b, hz c, hz d]
  exact HodgeLean.Foundations.NonzeroWindingProofs.crs_chart _ _ _ _ _ (hzw a) (hzw b) (hzw c)
    (hzw d) (sub_ne_zero.mpr fun e ↦ had (p.2 (by rw [hz a, hz d, e])))
    (sub_ne_zero.mpr fun e ↦ hbc (p.2 (by rw [hz b, hz c, e])))

end HodgeLean.Foundations.NonzeroWinding
