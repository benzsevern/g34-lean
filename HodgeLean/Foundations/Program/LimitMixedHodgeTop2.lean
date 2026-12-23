module

public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import HodgeLean.Foundations.Program.MonodromyLinear
public import HodgeLean.Foundations.Program.VariationHodgePeriod
public import Mathlib.RingTheory.Nilpotent.Exp

@[expose] public section

/-! # Supporting lemmas for E1 limits -/

noncomputable section

open Filter Topology
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

theorem LimitMixedHodgeTop2.commute_monodromyLog
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : Module.End K W) : Commute T (e1_monodromyLog T) := by
  unfold e1_monodromyLog
  split
  · apply Commute.smul_right
    unfold e1_logUnipotent
    apply Commute.sum_right
    intro j hj
    apply Commute.smul_right
    exact (((Commute.refl T).pow_right _).sub_right (Commute.one_right T)).pow_right _
  · exact Commute.zero_right T

theorem LimitMixedHodgeTop2.commute_expNil
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {x y : Module.End K W} (h : Commute x y) : Commute (e1_expNil x) y := by
  unfold e1_expNil
  apply Commute.sum_left
  intro j hj
  exact (h.pow_left _).smul_left _

theorem LimitMixedHodgeTop2.baseChange_expNil
    {K A W : Type*} [Field K] [Field A] [Algebra K A]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (x : Module.End K W) :
    (e1_expNil x).baseChange A = e1_expNil (x.baseChange A) := by
  unfold e1_expNil
  rw [Module.finrank_baseChange]
  induction Finset.range (Module.finrank K W) using Finset.induction_on with
  | empty => simp [LinearMap.baseChange_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, LinearMap.baseChange_add, ih, Finset.sum_insert hj,
      LinearMap.baseChange_smul, LinearMap.baseChange_pow]
    congr 1
    simp only [Algebra.smul_def]
    have hs : (algebraMap K A) ((j.factorial : K)⁻¹) = (j.factorial : A)⁻¹ := by simp
    rw [← hs, IsScalarTower.algebraMap_apply K A]

theorem LimitMixedHodgeTop2.liftPath_vadd (z₀ z : ℍ) :
    (Path.Homotopic.Quotient.mk
        ((PathConnectedSpace.somePath ((1 : ℝ) +ᵥ z) z₀).map e1_cover.continuous)).cast
          (e1_cover_vadd z).symm rfl =
      (Path.Homotopic.Quotient.mk
          ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous)).trans
        (Path.Homotopic.Quotient.mk (e1_loop z₀)).symm := by
  let τ : C(ℍ, ℍ) :=
    ⟨fun w ↦ (1 : ℝ) +ᵥ w, (UpperHalfPlane.isometry_real_vadd 1).continuous⟩
  let a := PathConnectedSpace.somePath z z₀
  let b := PathConnectedSpace.somePath z₀ ((1 : ℝ) +ᵥ z₀)
  let c := PathConnectedSpace.somePath ((1 : ℝ) +ᵥ z) z₀
  have hmapa : (a.map τ.continuous).map e1_cover.continuous =
      (a.map e1_cover.continuous).cast
        (show e1_cover (τ z) = e1_cover z by simpa [τ] using e1_cover_vadd z)
        (show e1_cover (τ z₀) = e1_cover z₀ by simpa [τ] using e1_cover_vadd z₀) := by
    ext t
    exact congrArg Subtype.val (e1_cover_vadd (a t))
  have hm := (SimplyConnectedSpace.paths_homotopic c
    ((a.map τ.continuous).trans b.symm)).map e1_cover
  have hmc := hm.pathCast (e1_cover_vadd z).symm rfl
  rcases hmc with ⟨hmc⟩
  apply Path.Homotopic.Quotient.eq.2
  refine ⟨hmc.cast rfl ?_⟩
  rw [Path.map_trans, hmapa]
  ext t
  rfl

section Exponential

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

theorem LimitMixedHodgeTop2.nilpotent_pow_finrank_eq_zero
    {x : Module.End K W} (hx : IsNilpotent x) :
    x ^ Module.finrank K W = 0 := by
  rw [← @Polynomial.aeval_X_pow K (Module.End K W) _ _ _ x,
    ← hx.charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]

local instance LimitMixedHodgeTop2.moduleRatEnd : Module ℚ (Module.End K W) :=
  Module.compHom _ ((algebraMap K (Module.End K W)).comp (algebraMap ℚ K))

theorem LimitMixedHodgeTop2.expNil_eq_exp {x : Module.End K W} (hx : IsNilpotent x) :
    e1_expNil x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum (LimitMixedHodgeTop2.nilpotent_pow_finrank_eq_zero hx)]
  unfold e1_expNil
  apply Finset.sum_congr rfl
  intro i hi
  change ((i.factorial : K)⁻¹) • x ^ i =
    (algebraMap K (Module.End K W)) (algebraMap ℚ K ((i.factorial : ℚ)⁻¹)) * x ^ i
  rw [Algebra.smul_def]
  simp

theorem LimitMixedHodgeTop2.expNil_isUnit {x : Module.End K W} (hx : IsNilpotent x) :
    IsUnit (e1_expNil x) := by
  rw [LimitMixedHodgeTop2.expNil_eq_exp hx]
  exact hx.isUnit_exp

theorem LimitMixedHodgeTop2.expNil_add_of_commute {x y : Module.End K W}
    (hxy : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    e1_expNil (x + y) = e1_expNil x * e1_expNil y := by
  rw [LimitMixedHodgeTop2.expNil_eq_exp (hxy.isNilpotent_add hx hy),
    LimitMixedHodgeTop2.expNil_eq_exp hx, LimitMixedHodgeTop2.expNil_eq_exp hy,
    IsNilpotent.exp_add_of_commute hxy hx hy]

theorem LimitMixedHodgeTop2.twist_vadd {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (N : Module.End ℚ V) (hN : IsNilpotent N) (z : ℂ) :
    e1_twist N (z + 1) = e1_expNil (N.baseChange ℂ) * e1_twist N z := by
  have hNb : IsNilpotent (N.baseChange ℂ) := by
    obtain ⟨n, hn⟩ := hN
    refine ⟨n, ?_⟩
    rw [← LinearMap.baseChange_pow, hn, LinearMap.baseChange_zero]
  rw [e1_twist, e1_twist]
  have hadd : (z + 1) • N.baseChange ℂ = N.baseChange ℂ + z • N.baseChange ℂ := by
    module
  rw [hadd, LimitMixedHodgeTop2.expNil_add_of_commute]
  · rw [commute_iff_eq]
    ext x
    simp [Module.End.mul_apply]
  · exact hNb
  · exact hNb.smul z

theorem LimitMixedHodgeTop2.expNil_isometry_complex
    {W' : Type*} [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    (Q : LinearMap.BilinForm ℂ W') {x : Module.End ℂ W'} (hx : IsNilpotent x)
    (hskew : ∀ u v, Q (x u) v + Q u (x v) = 0) :
    ∀ u v, Q (e1_expNil x u) (e1_expNil x v) = Q u v := by
  have hpow (n : ℕ) (u v : W') : Q ((x ^ n) u) v = Q u (((-x) ^ n) v) := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      rw [eq_neg_of_add_eq_zero_left (hskew ((x ^ n) u) v), ih]
      simp [pow_succ, Module.End.mul_apply]
  have hadj (u v : W') :
      Q (IsNilpotent.exp x u) v = Q u (IsNilpotent.exp (-x) v) := by
    obtain ⟨n, hn⟩ := hx
    have hneg : (-x) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
    rw [IsNilpotent.exp_eq_sum hn, IsNilpotent.exp_eq_sum hneg]
    simp only [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro d hd
    change Q ((algebraMap ℚ ℂ (d.factorial : ℚ)⁻¹) • (x ^ d) u) v =
      Q u ((algebraMap ℚ ℂ (d.factorial : ℚ)⁻¹) • ((-x) ^ d) v)
    simp [hpow]
  intro u v
  rw [LimitMixedHodgeTop2.expNil_eq_exp hx, hadj]
  rw [← Module.End.mul_apply, IsNilpotent.exp_neg_mul_exp_self hx]
  rfl

end Exponential

variable {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

theorem LimitMixedHodgeTop2.finrank_of_subspaceTendsto
    {G : X → Submodule ℂ H} {l : Filter X} {A : Submodule ℂ H}
    (hA : e1_SubspaceTendsto G l A) :
    ∃ r : ℕ, Module.finrank ℂ A = r := by
  obtain ⟨r, σ, σlim, hli, hspan, hG, hlim⟩ := hA
  refine ⟨r, ?_⟩
  rw [← hspan, finrank_span_eq_card hli]
  simp

theorem LimitMixedHodgeTop2.eventually_linearIndependent
    {l : Filter X} {r : ℕ} {v : Fin r → X → H} {vlim : Fin r → H}
    (hli : LinearIndependent ℂ vlim)
    (hlim : ∀ i, Tendsto (fun x ↦ d1_coord H (v i x)) l (nhds (d1_coord H (vlim i)))) :
    ∀ᶠ x in l, LinearIndependent ℂ (fun i ↦ v i x) := by
  have ht : Tendsto (fun x i ↦ d1_coord H (v i x)) l
      (nhds (fun i ↦ d1_coord H (vlim i))) := tendsto_pi_nhds.mpr hlim
  have hi : LinearIndependent ℂ (fun i ↦ d1_coord H (vlim i)) := by
    simpa [Function.comp_def] using hli.map' (d1_coord H).toLinearMap (by simp)
  filter_upwards [ht.eventually hi.eventually] with x hx
  simpa [Function.comp_def] using
    hx.map' (d1_coord H).symm.toLinearMap (by simp)

theorem LimitMixedHodgeTop2.finrank_eq_of_subspaceTendsto
    {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot] {A : Submodule ℂ H} {d : ℕ}
    (hA : e1_SubspaceTendsto G l A)
    (hd : ∀ᶠ x in l, Module.finrank ℂ (G x) = d) :
    Module.finrank ℂ A = d := by
  obtain ⟨r, v, vlim, hli, hspan, hG, hlim⟩ := hA
  have hev := LimitMixedHodgeTop2.eventually_linearIndependent hli hlim
  obtain ⟨x, hxG, hxd, hxli⟩ :=
    Filter.Eventually.exists (hG.and (hd.and hev))
  have ha : Module.finrank ℂ A = r := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hxrank : Module.finrank ℂ (G x) = r := by
    rw [← hxG, finrank_span_eq_card hxli, Fintype.card_fin]
  omega

theorem LimitMixedHodgeTop2.finrank_map_of_injective {H' : Type*} [AddCommGroup H'] [Module ℂ H']
    (f : H →ₗ[ℂ] H') (hf : Function.Injective f) (A : Submodule ℂ H) :
    Module.finrank ℂ (A.map f) = Module.finrank ℂ A := by
  exact (LinearEquiv.ofBijective (f.submoduleMap A)
    ⟨LinearMap.submoduleMap_injective hf A, LinearMap.submoduleMap_surjective f A⟩).finrank_eq.symm

theorem LimitMixedHodgeTop2.tendsto_bilin_of_coord
    (Q : LinearMap.BilinForm ℂ H) {l : Filter X} {u v : X → H} {u₀ v₀ : H}
    (hu : Tendsto (fun x ↦ d1_coord H (u x)) l (nhds (d1_coord H u₀)))
    (hv : Tendsto (fun x ↦ d1_coord H (v x)) l (nhds (d1_coord H v₀))) :
    Tendsto (fun x ↦ Q (u x) (v x)) l (nhds (Q u₀ v₀)) := by
  let e := d1_coord H
  let b : Fin (Module.finrank ℂ H) → H := fun i ↦ e.symm (Pi.single i 1)
  have expand (w : H) : w = ∑ i, (e w i) • b i := by
    apply e.injective
    ext j
    simp only [map_sum, map_smul, b, LinearEquiv.apply_symm_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change e w j = ∑ i, e w i * (Pi.single i (1 : ℂ) : Fin (Module.finrank ℂ H) → ℂ) j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j ≠ i := Ne.symm hij
      simp [Pi.single, hji]
    · simp
  have formula (w z : H) : Q w z = ∑ j, ∑ i, e w i * e z j * Q (b i) (b j) := by
    conv_lhs => rw [expand w, expand z]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rw [show (fun x ↦ Q (u x) (v x)) =
      (fun x ↦ ∑ j, ∑ i, e (u x) i * e (v x) j * Q (b i) (b j)) by
        funext x; rw [formula], formula]
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro i _
  exact (((tendsto_pi_nhds.mp hu i).mul (tendsto_pi_nhds.mp hv j)).mul_const _)

theorem LimitMixedHodgeTop2.isotropic_of_subspaceTendsto
    {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot] {A : Submodule ℂ H}
    (Q : LinearMap.BilinForm ℂ H) (hA : e1_SubspaceTendsto G l A)
    (hQ : ∀ x u, u ∈ G x → ∀ v, v ∈ G x → Q u v = 0) :
    ∀ u ∈ A, ∀ v ∈ A, Q u v = 0 := by
  obtain ⟨r, σ, σlim, hli, hspan, hG, hlim⟩ := hA
  have hframe (i j : Fin r) : Q (σlim i) (σlim j) = 0 := by
    have hz : ∀ᶠ x in l, Q (σ i x) (σ j x) = 0 := by
      filter_upwards [hG] with x hx
      apply hQ x
      · rw [← hx]
        exact Submodule.subset_span (Set.mem_range_self i)
      · rw [← hx]
        exact Submodule.subset_span (Set.mem_range_self j)
    exact tendsto_nhds_unique
      (LimitMixedHodgeTop2.tendsto_bilin_of_coord Q (hlim i) (hlim j))
      (tendsto_const_nhds.congr' (hz.mono fun _ hx ↦ hx.symm))
  intro u hu v hv
  rw [← hspan] at hu hv
  refine Submodule.span_induction (p := fun u _ ↦ Q u v = 0) ?_ (by simp) ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦ Q (σlim i) v = 0) ?_ (by simp) ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      exact hframe i j
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro c x _ hx
      simp [hx]
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

end HodgeLean.Foundations.Program
