module

public import HodgeLean.Foundations.Library.AlgebraicTopology.CircleMapWindingDefs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.CircleMapWinding

private theorem radial_power (n : ℤ) (z : Circle) :
    radial (powerMap n z) = z ^ n := by
  apply Subtype.ext
  change (↑(z ^ n) : ℂ) / (‖(↑(z ^ n) : ℂ)‖ : ℂ) = ↑(z ^ n)
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

private theorem signedTurn (n : ℤ) :
    normalizedLoop (powerMap n) = AddCircle.zsmulLoop (1 : ℝ) 0 n := by
  ext t
  apply periodOne.injective
  change periodOne (periodOne.symm (radial (powerMap n
    (periodOne (AddCircle.zsmulLoop (1 : ℝ) 0 1 t))) *
      (radial (powerMap n 1))⁻¹)) = periodOne (AddCircle.zsmulLoop (1 : ℝ) 0 n t)
  rw [periodOne.apply_symm_apply, radial_power, radial_power, one_zpow, inv_one, mul_one]
  have turns : n • (AddCircle.zsmulLoop (1 : ℝ) 0 1 t) =
      AddCircle.zsmulLoop (1 : ℝ) 0 n t := by
    rw [AddCircle.zsmulLoop_apply (1 : ℝ) 0 1 t, AddCircle.zsmulLoop_apply (1 : ℝ) 0 n t]
    simp only [AddCircle.coe_zero, add_zero, one_zsmul, AddCircle.coe_zsmul]
  rw [periodOne, AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
    ← AddCircle.toCircle_zsmul, turns]

theorem wind_powerMap_aux (n : ℤ) : wind (powerMap n) = n := by
  unfold wind
  rw [signedTurn]
  exact AddCircle.windingNumber_zsmulLoop (p := 1) 0 n

private abbrev Punctured := {z : ℂ // z ≠ 0}

open unitInterval

namespace Proofs

/-- Radial projection preserves complex multiplication away from zero. -/
theorem radial_mul (a b : {z : ℂ // z ≠ 0}) :
    radial ⟨(a : ℂ) * b, mul_ne_zero a.property b.property⟩ = radial a * radial b := by
  apply Subtype.ext
  change (a : ℂ) * b / (‖(a : ℂ) * b‖ : ℂ) =
    ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) * ((b : ℂ) / (‖(b : ℂ)‖ : ℂ))
  rw [norm_mul, Complex.ofReal_mul, div_mul_div_comm]

end Proofs

private theorem radial_inv (a : Punctured) :
    radial ⟨(a : ℂ)⁻¹, inv_ne_zero a.property⟩ = (radial a)⁻¹ := by
  apply Subtype.ext
  change (a : ℂ)⁻¹ / (‖(a : ℂ)⁻¹‖ : ℂ) = ((radial a)⁻¹ : Circle).val
  rw [Circle.coe_inv, norm_inv, Complex.ofReal_inv]
  change (a : ℂ)⁻¹ / (‖(a : ℂ)‖ : ℂ)⁻¹ = ((a : ℂ) / (‖(a : ℂ)‖ : ℂ))⁻¹
  rw [div_inv_eq_mul, inv_div, div_eq_mul_inv, mul_comm]

private theorem periodOne_add (a b : UnitAddCircle) :
    periodOne (a + b) = periodOne a * periodOne b := by
  simp only [periodOne, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

private theorem periodOne_neg (a : UnitAddCircle) :
    periodOne (-a) = (periodOne a)⁻¹ := by
  simp only [periodOne, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_neg]

private def turn : Path (0 : UnitAddCircle) 0 :=
  AddCircle.zsmulLoop 1 0 1

private theorem turn_apply (t : I) : turn t = ((t : ℝ) : UnitAddCircle) := by
  calc
    turn t = (((1 : ℤ) • ((t : ℝ) * 1) + 0 : ℝ) : UnitAddCircle) :=
      AddCircle.zsmulLoop_apply (1 : ℝ) 0 1 t
    _ = ((t : ℝ) : UnitAddCircle) := by rw [mul_one, one_zsmul, add_zero]

private def normalized (f : C(Circle, Punctured)) : C(Circle, Circle) :=
  ⟨fun z ↦ radial (f z) * (radial (f 1))⁻¹,
    (radial.continuous.comp f.continuous).mul continuous_const⟩

private theorem normalizedLoop_apply (f : C(Circle, Punctured)) (t : I) :
    normalizedLoop f t = periodOne.symm (normalized f (periodOne (turn t))) := rfl

private theorem normalized_mul (f g : C(Circle, Punctured)) (z : Circle) :
    normalized (mulMap f g) z = normalized f z * normalized g z := by
  change radial (mulMap f g z) * (radial (mulMap f g 1))⁻¹ = _
  rw [show radial (mulMap f g z) = radial (f z) * radial (g z) from Proofs.radial_mul ..,
    show radial (mulMap f g 1) = radial (f 1) * radial (g 1) from Proofs.radial_mul ..]
  change _ = (radial (f z) * (radial (f 1))⁻¹) * (radial (g z) * (radial (g 1))⁻¹)
  rw [mul_inv_rev]
  ac_rfl

private theorem normalized_inv (f : C(Circle, Punctured)) (z : Circle) :
    normalized (invMap f) z = (normalized f z)⁻¹ := by
  change radial (invMap f z) * (radial (invMap f 1))⁻¹ = _
  rw [show radial (invMap f z) = (radial (f z))⁻¹ from radial_inv _,
    show radial (invMap f 1) = (radial (f 1))⁻¹ from radial_inv _]
  change _ = (radial (f z) * (radial (f 1))⁻¹)⁻¹
  rw [mul_inv_rev, mul_comm]

private theorem exists_real_lift (p : Path (0 : UnitAddCircle) 0) :
    ∃ L : C(I, ℝ), (fun x : ℝ ↦ (x : UnitAddCircle)) ∘ L = p ∧ L 0 = 0 :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap.exists_path_lifts
    p.toContinuousMap 0 (p.source.trans (AddCircle.coe_zero (1 : ℝ)).symm)

private theorem wind_eq_increment (f : C(Circle, Punctured)) (L : C(I, ℝ))
    (hL : (fun x : ℝ ↦ (x : UnitAddCircle)) ∘ L = normalizedLoop f) :
    (wind f : ℝ) = L 1 - L 0 := by
  simpa only [wind, div_one] using AddCircle.windingNumber_eq_div (normalizedLoop f) L hL

theorem wind_mul_inv_aux (f g : C(Circle, {z : ℂ // z ≠ 0})) :
    wind (mulMap f g) = wind f + wind g ∧ wind (invMap f) = -wind f := by
  obtain ⟨F, hF, _⟩ := exists_real_lift (normalizedLoop f)
  obtain ⟨G, hG, _⟩ := exists_real_lift (normalizedLoop g)
  have fLift (t : I) : ((F t : ℝ) : UnitAddCircle) = normalizedLoop f t :=
    congr_fun hF t
  have gLift (t : I) : ((G t : ℝ) : UnitAddCircle) = normalizedLoop g t :=
    congr_fun hG t
  let sumLift : C(I, ℝ) := ⟨fun t ↦ F t + G t, F.continuous.add G.continuous⟩
  let negLift : C(I, ℝ) := ⟨fun t ↦ -F t, F.continuous.neg⟩
  have hAdd : (fun x : ℝ ↦ (x : UnitAddCircle)) ∘ sumLift =
      normalizedLoop (mulMap f g) := by
    funext t
    apply periodOne.injective
    change periodOne (((F t + G t : ℝ) : UnitAddCircle)) = _
    rw [AddCircle.coe_add, periodOne_add, fLift t, gLift t]
    simp only [normalizedLoop_apply, Homeomorph.apply_symm_apply, normalized_mul]
  have hNeg : (fun x : ℝ ↦ (x : UnitAddCircle)) ∘ negLift = normalizedLoop (invMap f) := by
    funext t
    apply periodOne.injective
    change periodOne (((-F t : ℝ) : UnitAddCircle)) = _
    rw [QuotientAddGroup.mk_neg, periodOne_neg, fLift t]
    simp only [normalizedLoop_apply, Homeomorph.apply_symm_apply, normalized_inv]
  constructor
  · apply (show Function.Injective (Int.cast : ℤ → ℝ) from Int.cast_injective)
    rw [Int.cast_add, wind_eq_increment _ _ hAdd, wind_eq_increment _ _ hF,
      wind_eq_increment _ _ hG]
    change F 1 + G 1 - (F 0 + G 0) = _
    ring
  · apply (show Function.Injective (Int.cast : ℤ → ℝ) from Int.cast_injective)
    rw [Int.cast_neg, wind_eq_increment _ _ hNeg, wind_eq_increment _ _ hF]
    change -F 1 - -F 0 = _
    ring

namespace Proofs

/-- Normalizing a free homotopy gives an endpoint-fixed homotopy of the winding loops. -/
theorem wind_eq_of_homotopic (f g : C(Circle, {z : ℂ // z ≠ 0})) (h : f.Homotopic g) :
    wind f = wind g := by
  obtain ⟨H⟩ := h
  let N : I × I → UnitAddCircle := fun x ↦ periodOne.symm
    (radial (H (x.1, periodOne (turn x.2))) * (radial (H (x.1, 1)))⁻¹)
  have hN : Continuous N :=
    periodOne.symm.continuous.comp
      ((radial.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk ((periodOne.continuous.comp turn.continuous).comp continuous_snd)))).mul
        ((radial.continuous.comp (H.continuous.comp (continuous_fst.prodMk continuous_const))).inv))
  have hEnd (t : I) (u : I) (hu : turn u = 0) : N (t, u) = 0 := by
    change periodOne.symm
      (radial (H (t, periodOne (turn u))) * (radial (H (t, 1)))⁻¹) = 0
    rw [hu, periodOne_zero, mul_inv_cancel, ← periodOne_zero, periodOne.symm_apply_apply]
  have hp : (normalizedLoop f).Homotopic (normalizedLoop g) := ⟨{
    toHomotopy := {
      toContinuousMap := ⟨N, hN⟩
      map_zero_left := fun t ↦ by
        change N (0, t) = normalizedLoop f t
        simp only [N, H.apply_zero, normalizedLoop_apply] <;> rfl
      map_one_left := fun t ↦ by
        change N (1, t) = normalizedLoop g t
        simp only [N, H.apply_one, normalizedLoop_apply] <;> rfl }
    prop' := by
      intro t u hu
      rcases hu with hu | hu
      · subst u
        exact (hEnd t 0 turn.source).trans (normalizedLoop f).source.symm
      · have hu' : u = 1 := hu
        subst u
        exact (hEnd t 1 turn.target).trans (normalizedLoop f).target.symm }⟩
  unfold wind
  rw [Path.Homotopic.Quotient.eq.mpr hp]

end Proofs

private theorem turn_surjective : Function.Surjective turn := by
  intro z
  let x := AddCircle.equivIco (1 : ℝ) 0 z
  refine ⟨⟨x, x.property.1, ?_⟩, ?_⟩
  · simpa only [zero_add] using x.property.2.le
  · rw [turn_apply]
    exact AddCircle.coe_equivIco

private theorem turn_eq_cases {a b : I} (h : turn a = turn b) :
    a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
  have same (a b : I) (ha : a ≠ 1) (hb : b ≠ 1) (h : turn a = turn b) : a = b := by
    have hmem (t : I) (ht : t ≠ 1) : (t : ℝ) ∈ Set.Ico 0 (0 + 1) :=
      ⟨t.property.1, by
        rw [zero_add]
        exact lt_of_le_of_ne t.property.2 (fun e ↦ ht (Subtype.ext e))⟩
    rw [turn_apply, turn_apply] at h
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1)
      (hmem a ha) (hmem b hb)).mp h)
  by_cases ha : a = 1
  · subst a
    by_cases hb : b = 1
    · exact Or.inl hb.symm
    · exact Or.inr (Or.inr ⟨rfl, same b 0 hb zero_ne_one
        (h.symm.trans (turn.target.trans turn.source.symm))⟩)
  · by_cases hb : b = 1
    · subst b
      exact Or.inr (Or.inl ⟨same a 0 ha zero_ne_one
        (h.trans (turn.target.trans turn.source.symm)), rfl⟩)
    · exact Or.inl (same a b ha hb h)

private theorem normalized_homotopic (f g : C(Circle, Punctured))
    (h : (normalizedLoop f).Homotopic (normalizedLoop g)) :
    (normalized f).Homotopic (normalized g) := by
  obtain ⟨H⟩ := h
  let circleMap : C(UnitAddCircle, Circle) := ⟨periodOne, periodOne.continuous⟩
  let q : C(I × I, I × Circle) :=
    (ContinuousMap.id I).prodMap (circleMap.comp turn.toContinuousMap)
  have hs : Function.Surjective q := by
    rintro ⟨t, z⟩
    obtain ⟨u, hu⟩ := turn_surjective (periodOne.symm z)
    exact ⟨(t, u), Prod.ext rfl ((congrArg periodOne hu).trans (periodOne.apply_symm_apply z))⟩
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  let K : C(I × I, Circle) := circleMap.comp H.toHomotopy.toContinuousMap
  have hK : Function.FactorsThrough K q := by
    rintro ⟨s, a⟩ ⟨t, b⟩ e
    have est : s = t := congrArg Prod.fst e
    subst t
    have eab : turn a = turn b := periodOne.injective (congrArg Prod.snd e)
    rcases turn_eq_cases eab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst b
      rfl
    · exact congrArg periodOne ((Path.Homotopy.source H s).trans (Path.Homotopy.target H s).symm)
    · exact congrArg periodOne ((Path.Homotopy.target H s).trans (Path.Homotopy.source H s).symm)
  have eval (t u : I) : hq.lift K hK (t, periodOne (turn u)) = K (t, u) :=
    ContinuousMap.congr_fun (hq.lift_comp K hK) (t, u)
  refine ⟨⟨hq.lift K hK, ?_, ?_⟩⟩
  · intro z
    obtain ⟨u, hu⟩ := turn_surjective (periodOne.symm z)
    change hq.lift K hK (0, z) = normalized f z
    rw [← periodOne.apply_symm_apply z, ← hu]
    calc
      hq.lift K hK (0, periodOne (turn u)) = K (0, u) := eval 0 u
      _ = periodOne (normalizedLoop f u) := congrArg periodOne (H.toHomotopy.apply_zero u)
      _ = normalized f (periodOne (turn u)) := by
        rw [normalizedLoop_apply, periodOne.apply_symm_apply]
  · intro z
    obtain ⟨u, hu⟩ := turn_surjective (periodOne.symm z)
    change hq.lift K hK (1, z) = normalized g z
    rw [← periodOne.apply_symm_apply z, ← hu]
    calc
      hq.lift K hK (1, periodOne (turn u)) = K (1, u) := eval 1 u
      _ = periodOne (normalizedLoop g u) := congrArg periodOne (H.toHomotopy.apply_one u)
      _ = normalized g (periodOne (turn u)) := by
        rw [normalizedLoop_apply, periodOne.apply_symm_apply]

private def includeCircle : C(Circle, Punctured) :=
  ⟨fun z ↦ ⟨z.val, Circle.coe_ne_zero z⟩, continuous_subtype_val.subtype_mk _⟩

private theorem homotopic_normalized (f : C(Circle, Punctured)) :
    f.Homotopic (includeCircle.comp (normalized f)) := by
  let A : Path (radial (f 1)) 1 := PathConnectedSpace.somePath _ _
  let R : I × Circle → ℝ := fun x ↦ (1 - (x.1 : ℝ)) * ‖(f x.2 : ℂ)‖ + x.1
  have hR (x : I × Circle) : 0 < R x := by
    have hn : 0 < ‖(f x.2 : ℂ)‖ := norm_pos_iff.mpr (f x.2).property
    rcases eq_or_lt_of_le x.1.property.1 with ht | ht
    · simpa only [R, ← ht, sub_zero, one_mul, add_zero] using hn
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr x.1.property.2) hn.le) ht
  let M : I × Circle → ℂ := fun x ↦ (R x : ℂ) *
    ((normalized f x.2 * A x.1 : Circle) : ℂ)
  have hM (x : I × Circle) : M x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hR x).ne') (Circle.coe_ne_zero _)
  have hcR : Continuous R :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp (f.continuous.comp continuous_snd)).norm)).add
      (continuous_subtype_val.comp continuous_fst)
  have hcM : Continuous M :=
    (Complex.continuous_ofReal.comp hcR).mul (continuous_subtype_val.comp
      ((normalized f).continuous.comp continuous_snd |>.mul (A.continuous.comp continuous_fst)))
  refine ⟨⟨⟨fun x ↦ ⟨M x, hM x⟩, hcM.subtype_mk hM⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    change M (0, z) = (f z : ℂ)
    have hrad : normalized f z * radial (f 1) = radial (f z) := inv_mul_cancel_right _ _
    simp only [M, R, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, A.source, hrad]
    change (‖(f z : ℂ)‖ : ℂ) * ((f z : ℂ) / (‖(f z : ℂ)‖ : ℂ)) = _
    rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (f z).property))]
  · intro z
    apply Subtype.ext
    change M (1, z) = ((normalized f z : Circle) : ℂ)
    simp only [M, R, Set.Icc.coe_one, sub_self, zero_mul, zero_add, Complex.ofReal_one,
      A.target, mul_one, one_mul]

theorem homotopic_iff_wind_eq_aux (f g : C(Circle, {z : ℂ // z ≠ 0})) :
    ContinuousMap.Homotopic f g ↔ wind f = wind g := by
  constructor
  · exact Proofs.wind_eq_of_homotopic f g
  · intro h
    have h' : (normalizedLoop f).Homotopic (normalizedLoop g) := by
      apply Path.Homotopic.Quotient.eq.mp
      have hclass : (.of (.mk (normalizedLoop f)) : FundamentalGroup UnitAddCircle 0) =
          .of (.mk (normalizedLoop g)) := by
        apply (AddCircle.windingNumberIso (0 : UnitAddCircle)).injective
        unfold wind at h
        exact congrArg Multiplicative.ofAdd h
      exact congrArg (fun c : FundamentalGroup UnitAddCircle 0 ↦ c.asHom) hclass
    have hh := normalized_homotopic f g h'
    exact (homotopic_normalized f).trans
      (((ContinuousMap.Homotopic.refl includeCircle).comp hh).trans (homotopic_normalized g).symm)

#print axioms Proofs.radial_mul
#print axioms Proofs.wind_eq_of_homotopic
#print axioms wind_powerMap_aux
#print axioms wind_mul_inv_aux
#print axioms homotopic_iff_wind_eq_aux

end HodgeLean.Foundations.CircleMapWinding
