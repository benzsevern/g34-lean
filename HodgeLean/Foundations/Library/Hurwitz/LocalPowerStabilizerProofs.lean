module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerDefs

import all HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerDefs

public section

noncomputable section

open Set

namespace HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer

open Path.Homotopic.Quotient

private theorem mapConcat {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  refine Quotient.inductionOn₂ p q (fun P Q ↦ ?_)
  exact congrArg mk (Path.map_trans P Q f.continuous)

private theorem transportFixed {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {p : E → Y} (hp : IsCoveringMap p) (f : C(X, Y))
    {x y : X} (a : Path.Homotopic.Quotient x y) (l : Path.Homotopic.Quotient x x)
    (k : Path.Homotopic.Quotient y y) (h : a.trans k = l.trans a) (w : p ⁻¹' {f x}) :
    hp.monodromy (l.map f) w = w ↔
      hp.monodromy (k.map f) (hp.monodromy (a.map f) w) = hp.monodromy (a.map f) w := by
  have he := congrArg (fun q : Path.Homotopic.Quotient x y ↦ q.map f) h
  rw [mapConcat, mapConcat] at he
  have hm := congrArg (fun q ↦ hp.monodromy q w) he
  rw [hp.monodromy_trans_apply, hp.monodromy_trans_apply] at hm
  rw [hm]
  exact (hp.monodromy_bijective (a.map f)).1.eq_iff.symm

private def circlePower (n : ℕ) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨fun x ↦ n • x, continuous_id.nsmul n⟩

private theorem circlePowerCover (n : ℕ) [NeZero n] : IsCoveringMap (circlePower n) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap

private theorem circleFixed (n : ℕ) [NeZero n] {x : UnitAddCircle}
    (l : Path.Homotopic.Quotient x x) (u : circlePower n ⁻¹' {x}) :
    (circlePowerCover n).monodromy l u = u ↔
      (n : ℤ) ∣ AddCircle.windingNumber (FundamentalGroup.fromPath l) := by
  obtain ⟨L⟩ := l
  let q : ℝ → UnitAddCircle := fun a ↦ (a : UnitAddCircle)
  let cq : IsCoveringMap q := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  let b : ℝ := AddCircle.equivIco 1 0 u.val
  have hb : q b = u.val := AddCircle.coe_equivIco
  have hs : L 0 = q ((n : ℝ) * b) := by
    change L 0 = (((n : ℝ) * b : ℝ) : UnitAddCircle)
    rw [L.source, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    change x = n • q b
    rw [hb]
    exact u.property.symm
  let A := cq.liftPath L.toContinuousMap ((n : ℝ) * b) hs
  have hA := cq.liftPath_lifts L.toContinuousMap ((n : ℝ) * b) hs
  have hA₀ := cq.liftPath_zero L.toContinuousMap ((n : ℝ) * b) hs
  let V : C(unitInterval, UnitAddCircle) :=
    ⟨fun t ↦ q (A t / n), cq.continuous.comp (A.continuous.div_const _)⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hV : circlePower n ∘ V = L := by
    funext t
    change n • ((A t / n : ℝ) : UnitAddCircle) = L t
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn]
    exact congrFun hA t
  have hV₀ : V 0 = u.val := by
    change q (A 0 / n) = u.val
    rw [hA₀, mul_div_cancel_left₀ _ hn, hb]
  let k := AddCircle.windingNumber (FundamentalGroup.fromPath (mk L))
  have hk : (k : ℝ) = A 1 - A 0 := by
    simpa only [div_one] using AddCircle.windingNumber_eq_div L A hA
  have hmono : ((circlePowerCover n).monodromy (mk L) u).val = V 1 :=
    (circlePowerCover n).monodromy_eq_apply_one hV hV₀
  have hfixed : (circlePowerCover n).monodromy (mk L) u = u ↔ V 1 = q b :=
    ⟨fun he ↦ hmono.symm.trans ((congrArg Subtype.val he).trans hb.symm),
      fun he ↦ Subtype.ext (hmono.trans (he.trans hb))⟩
  apply hfixed.trans
  change ((A 1 / n : ℝ) : UnitAddCircle) = (b : UnitAddCircle) ↔ (n : ℤ) ∣ k
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  have hd : A 1 / n - b = (k : ℝ) / n := by
    rw [hk, hA₀, sub_div, mul_div_cancel_left₀ _ hn]
  rw [hd]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hn] at hm
    exact_mod_cast (hm.symm.trans (mul_comm (m : ℝ) (n : ℝ)))
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hn, mul_comm]
    exact_mod_cast hm.symm

private def polar {r : ℝ} (s : ℝ) (hs : 0 < s) (hr : s < r) :
    C(UnitAddCircle, PuncturedDisc r) :=
  ⟨fun u ↦ ⟨(s : ℂ) * AddCircle.toCircle u,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Circle.coe_ne_zero _), by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Circle.norm_coe,
        mul_one] using hr⟩,
    (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)).subtype_mk _⟩

private theorem angle_value {r : ℝ} (z : PuncturedDisc r) :
    (AddCircle.toCircle (angle r z) : ℂ) = z.val / (‖z.val‖ : ℂ) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he : e (angle r z) = direction z := e.apply_symm_apply _
  exact congrArg Subtype.val
    ((AddCircle.homeomorphCircle_apply one_ne_zero (angle r z)).symm.trans he)

private theorem polar_angle {r : ℝ} (s : ℝ) (hs : 0 < s) (hr : s < r)
    (z : PuncturedDisc r) (hz : ‖z.val‖ = s) : polar s hs hr (angle r z) = z := by
  apply Subtype.ext
  change (s : ℂ) * (AddCircle.toCircle (angle r z) : ℂ) = z.val
  rw [angle_value, hz, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

private theorem polar_injective {r : ℝ} (s : ℝ) (hs : 0 < s) (hr : s < r) :
    Function.Injective (polar s hs hr) := by
  intro x y h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (congrArg Subtype.val h)

private theorem radial_path {r : ℝ} {z : PuncturedDisc r} (L : Path z z)
    (s : ℝ) (hs : 0 < s) (hr : s < r) (hz : ‖z.val‖ = s) :
    ∃ R : Path z z, mk R = mk L ∧ ∀ t, R t = polar s hs hr (angle r (L t)) := by
  let P := polar s hs hr
  let R : Path z z :=
    ((L.map (angle r).continuous).map P.continuous).cast
      (polar_angle s hs hr z hz).symm (polar_angle s hs hr z hz).symm
  refine ⟨R, ?_, fun _ ↦ rfl⟩
  let rad (t : unitInterval × unitInterval) :=
    (1 - (t.1 : ℝ)) * ‖(L t.2).val‖ + (t.1 : ℝ) * s
  have bounds (t : unitInterval × unitInterval) : 0 < rad t ∧ rad t < r := by
    have hL := norm_pos_iff.mpr (L t.2).property.1
    have hU := (L t.2).property.2
    have ht := t.1.property
    have hc : (1 - (t.1 : ℝ)) + (t.1 : ℝ) = 1 := sub_add_cancel 1 _
    exact (convex_Ioo (𝕜 := ℝ) 0 r) (show ‖(L t.2).val‖ ∈ Ioo 0 r from ⟨hL, hU⟩)
      (show s ∈ Ioo 0 r from ⟨hs, hr⟩) (sub_nonneg.mpr ht.2) ht.1 hc
  let F : C(unitInterval × unitInterval, PuncturedDisc r) :=
    ⟨fun t ↦ polar (rad t) (bounds t).1 (bounds t).2 (angle r (L t.2)), by
      apply Continuous.subtype_mk
      change Continuous (fun t : unitInterval × unitInterval ↦
        (rad t : ℂ) * (AddCircle.toCircle (angle r (L t.2)) : ℂ))
      dsimp only [rad]
      fun_prop⟩
  symm
  apply Quotient.sound
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro t
    change polar (rad (0, t)) (bounds (0, t)).1 (bounds (0, t)).2 (angle r (L t)) = L t
    have hrad : rad (0, t) = ‖(L t).val‖ := by
      change (1 - 0) * ‖(L t).val‖ + 0 * s = ‖(L t).val‖
      rw [sub_zero, one_mul, zero_mul, add_zero]
    exact polar_angle (rad (0, t)) (bounds (0, t)).1 (bounds (0, t)).2 (L t) hrad.symm
  · intro t
    apply Subtype.ext
    change (rad (1, t) : ℂ) * (AddCircle.toCircle (angle r (L t)) : ℂ) =
      (s : ℂ) * (AddCircle.toCircle (angle r (L t)) : ℂ)
    have hrad : rad (1, t) = s := by
      change (1 - 1) * ‖(L t).val‖ + 1 * s = s
      rw [sub_self, zero_mul, one_mul, zero_add]
    rw [hrad]
  · intro t v hv
    have hv' : L v = z := by
      rcases hv with h | h
      · exact (congrArg L h).trans L.source
      · exact (congrArg L h).trans L.target
    change polar (rad (t, v)) (bounds (t, v)).1 (bounds (t, v)).2 (angle r (L v)) = L v
    apply polar_angle
    dsimp only [rad]
    rw [hv', hz]
    ring

theorem based_local_power_stabilizer_aux
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {r : ℝ} (f : C(PuncturedDisc r, X))
    (a : ℝ) (ha : 0 < a) (har : a ≤ r) (n : ℕ) (hn : 0 < n)
    (chart : C(PuncturedDisc 1, E)) (hinj : Function.Injective chart)
    (hchart : ∀ t, p (chart t) = f (scaledPower a ha har n hn t))
    (t : PuncturedDisc 1) {z : PuncturedDisc r} (w : p ⁻¹' {f z})
    (access : Path.Homotopic.Quotient z (scaledPower a ha har n hn t))
    (haccess : (hp.monodromy (access.map f) w).val = chart t)
    (l : Path.Homotopic.Quotient z z) :
    hp.monodromy (l.map f) w = w ↔ (n : ℤ) ∣ winding l := by
  let z' := scaledPower a ha har n hn t
  let k := access.symm.trans (l.trans access)
  have hcomm : access.trans k = l.trans access := by
    dsimp only [k]
    rw [← trans_assoc, trans_symm, refl_trans]
  letI : NeZero n := ⟨hn.ne'⟩
  let C := circlePowerCover n
  let u₀ := angle 1 t
  let ρ := ‖t.val‖
  have hρ : 0 < ρ := norm_pos_iff.mpr t.property.1
  let s := a * ρ ^ n
  have hs : 0 < s := mul_pos ha (pow_pos hρ _)
  have hz' : ‖z'.val‖ = s := by
    change ‖(a : ℂ) * t.val ^ n‖ = s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_pow]
  have hsr : s < r := hz' ▸ z'.property.2
  let P := polar ρ hρ t.property.2
  let R := polar s hs hsr
  have ht : P u₀ = t := polar_angle ρ hρ t.property.2 t rfl
  have hpower (u : UnitAddCircle) : scaledPower a ha har n hn (P u) = R (circlePower n u) := by
    apply Subtype.ext
    change (a : ℂ) * ((ρ : ℂ) * (AddCircle.toCircle u : ℂ)) ^ n =
      (s : ℂ) * (AddCircle.toCircle (n • u) : ℂ)
    rw [AddCircle.toCircle_nsmul, Circle.coe_pow, mul_pow]
    dsimp only [s]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  have hu₀ : circlePower n u₀ = angle r z' := by
    apply polar_injective s hs hsr
    rw [← hpower, ht]
    exact (polar_angle s hs hsr z' hz').symm
  let e : circlePower n ⁻¹' {angle r z'} := ⟨u₀, hu₀⟩
  let v := hp.monodromy (access.map f) w
  let e₀ : circlePower n ⁻¹' {angle r z} :=
    C.monodromy ((access.map (angle r)).symm) e
  have he : C.monodromy (access.map (angle r)) e₀ = e := by
    change C.monodromy (access.map (angle r))
      (C.monodromy ((access.map (angle r)).symm) e) = e
    rw [← C.monodromy_trans_apply, symm_trans]
    exact congrFun C.monodromy_refl e
  have hbase := transportFixed C (angle r) access l k hcomm e₀
  rw [he] at hbase
  have htest : (n : ℤ) ∣ winding l ↔ C.monodromy (k.map (angle r)) e = e :=
    (circleFixed n (l.map (angle r)) e₀).symm.trans hbase
  apply (transportFixed hp f access l k hcomm w).trans
  apply Iff.trans _ htest.symm
  generalize k = K
  obtain ⟨L⟩ := K
  obtain ⟨M, hM, hMval⟩ := radial_path L s hs hsr hz'
  let A := L.map (angle r).continuous
  let U := C.liftPath A.toContinuousMap u₀ (A.source.trans hu₀.symm)
  have hU := C.liftPath_lifts A.toContinuousMap u₀ (A.source.trans hu₀.symm)
  have hU₀ := C.liftPath_zero A.toContinuousMap u₀ (A.source.trans hu₀.symm)
  let lift := chart.comp (P.comp U)
  have hlift : p ∘ lift = M.map f.continuous := by
    funext j
    change p (chart (P (U j))) = f (M j)
    have hUj : circlePower n (U j) = angle r (L j) := congrFun hU j
    rw [hchart, hpower, hUj, hMval]
  have hlift₀ : lift 0 = v.val := by
    change chart (P (U 0)) = v.val
    rw [hU₀, ht]
    exact haccess.symm
  have hleft : (hp.monodromy ((mk L).map f) v).val = lift 1 := by
    rw [← hM, ← mk_map]
    exact hp.monodromy_eq_apply_one hlift hlift₀
  have hright : (C.monodromy ((mk L).map (angle r)) e).val = U 1 :=
    C.monodromy_eq_apply_one hU hU₀
  have hchartEndpoint : v.val = chart (P u₀) := haccess.trans (congrArg chart ht.symm)
  have hfixedLeft : hp.monodromy ((mk L).map f) v = v ↔ chart (P (U 1)) = chart (P u₀) :=
    ⟨fun he ↦ hleft.symm.trans ((congrArg Subtype.val he).trans hchartEndpoint),
      fun he ↦ Subtype.ext (hleft.trans (he.trans hchartEndpoint.symm))⟩
  have hfixedRight : C.monodromy ((mk L).map (angle r)) e = e ↔ U 1 = u₀ :=
    ⟨fun he ↦ hright.symm.trans (congrArg Subtype.val he),
      fun he ↦ Subtype.ext (hright.trans he)⟩
  exact hfixedLeft.trans ((hinj.comp (polar_injective ρ hρ t.property.2)).eq_iff.trans
    hfixedRight.symm)

#print axioms based_local_power_stabilizer_aux

end HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer
