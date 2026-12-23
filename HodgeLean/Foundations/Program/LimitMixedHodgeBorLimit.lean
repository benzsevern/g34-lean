module

public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSiegel

@[expose] public section

/-!
# Limits of Lagrangian subspaces from limits of their Siegel functions

Track E1, stage LIM1. Let `L` be a real Lagrangian of `V = ℂ ⊗ W` and `Ψ(z)` a
family of `Q_ℂ`-isotropic complements of `L`, with projections `π_z` onto `Ψ(z)` along `L`. If
for every real vector `v` the number `Q_ℂ(v, π_z v)` converges as `Im z → ∞` with error
`O(e^{-2π Im z / m})`, then `Ψ(z)` converges in the sense of frames (`e1_SubspaceApprox`) with
the same error (`e1bor_subspaceApprox_of_conv`).

* The bilinear form `B_z(u, v) = Q_ℂ(u, π_z v)` satisfies `B_z(u, v) - B_z(v, u) = Q_ℂ(u, v)`,
  because `Ψ(z)` and `L` are isotropic; so `B_z` converges on all pairs once its diagonal
  converges on a real basis (`1 ⊗ eᵢ`).
* For a complement `L'` of `L` with basis `x_j`, the frame `π_z x_j = x_j + A_z x_j` of `Ψ(z)` has
  `A_z x_j ∈ L` determined by the pairings `Q_ℂ(x_i, A_z x_j) = B_z(x_i, x_j) - Q_ℂ(x_i, x_j)`,
  since `Q_ℂ` pairs `L` and `L'` perfectly.

`e1bor_ExpConv m φ ℓ` is the exponential convergence used throughout.
-/

noncomputable section

open Set Filter Topology Module
open scoped TensorProduct UpperHalfPlane Real

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section ExpConv

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Exponential convergence along `Im z → ∞`: `‖φ z - ℓ‖ ≤ C e^{-2π Im z / m}` for `Im z ≥ R`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.12 (the estimates of the nilpotent orbit
theorem). -/
def e1bor_ExpConv (m : ℝ) (φ : ℍ → E) (ℓ : E) : Prop :=
  ∃ C R : ℝ, ∀ z : ℍ, R ≤ z.im → ‖φ z - ℓ‖ ≤ C * Real.exp (-2 * π * z.im / m)

example (m : ℝ) (a : E) : e1bor_ExpConv m (fun _ ↦ a) a := ⟨0, 0, fun _ _ ↦ by simp⟩

theorem e1bor_ExpConv.const (m : ℝ) (a : E) : e1bor_ExpConv m (fun _ ↦ a) a :=
  ⟨0, 0, fun _ _ ↦ by simp⟩

theorem e1bor_ExpConv.add {m : ℝ} {φ ψ : ℍ → E} {a b : E} (h₁ : e1bor_ExpConv m φ a)
    (h₂ : e1bor_ExpConv m ψ b) : e1bor_ExpConv m (fun z ↦ φ z + ψ z) (a + b) := by
  obtain ⟨C₁, R₁, h₁⟩ := h₁
  obtain ⟨C₂, R₂, h₂⟩ := h₂
  refine ⟨C₁ + C₂, max R₁ R₂, fun z hz ↦ ?_⟩
  have e₁ := h₁ z ((le_max_left _ _).trans hz)
  have e₂ := h₂ z ((le_max_right _ _).trans hz)
  calc ‖φ z + ψ z - (a + b)‖ = ‖(φ z - a) + (ψ z - b)‖ := by congr 1; abel
    _ ≤ ‖φ z - a‖ + ‖ψ z - b‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add e₁ e₂

theorem e1bor_ExpConv.neg {m : ℝ} {φ : ℍ → E} {a : E} (h : e1bor_ExpConv m φ a) :
    e1bor_ExpConv m (fun z ↦ -φ z) (-a) := by
  obtain ⟨C, R, h⟩ := h
  exact ⟨C, R, fun z hz ↦ by rw [← neg_sub', norm_neg]; exact h z hz⟩

theorem e1bor_ExpConv.sub {m : ℝ} {φ ψ : ℍ → E} {a b : E} (h₁ : e1bor_ExpConv m φ a)
    (h₂ : e1bor_ExpConv m ψ b) : e1bor_ExpConv m (fun z ↦ φ z - ψ z) (a - b) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem e1bor_ExpConv.sum {ι : Type*} (s : Finset ι) {m : ℝ} {φ : ι → ℍ → E} {a : ι → E}
    (h : ∀ i ∈ s, e1bor_ExpConv m (φ i) (a i)) :
    e1bor_ExpConv m (fun z ↦ ∑ i ∈ s, φ i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e1bor_ExpConv.const m (0 : E)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem e1bor_ExpConv.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {m : ℝ} {φ : ℍ → E}
    {a : E} (c : 𝕜) (h : e1bor_ExpConv m φ a) :
    e1bor_ExpConv m (fun z ↦ c • φ z) (c • a) := by
  obtain ⟨C, R, h⟩ := h
  refine ⟨‖c‖ * C, R, fun z hz ↦ ?_⟩
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)

theorem e1bor_ExpConv.map {F : Type*} [SeminormedAddCommGroup F] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) {m : ℝ}
    {φ : ℍ → E} {a : E} (h : e1bor_ExpConv m φ a) :
    e1bor_ExpConv m (fun z ↦ T (φ z)) (T a) := by
  obtain ⟨C, R, h⟩ := h
  refine ⟨‖T‖ * C, R, fun z hz ↦ ?_⟩
  rw [← map_sub, mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _))

theorem e1bor_ExpConv.pi {ι : Type*} [Fintype ι] {m : ℝ} {φ : ι → ℍ → E} {a : ι → E}
    (h : ∀ i, e1bor_ExpConv m (φ i) (a i)) :
    e1bor_ExpConv m (fun z i ↦ φ i z) a := by
  classical
  choose C R hCR using h
  refine ⟨∑ i, |C i|, ∑ i, |R i|, fun z hz ↦ ?_⟩
  have hexp := Real.exp_pos (-2 * π * z.im / m)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hRi : R i ≤ z.im := (le_abs_self _).trans
    ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (R j)) (Finset.mem_univ i)).trans hz)
  refine (hCR i z hRi).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hexp.le
  exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j))
    (Finset.mem_univ i))

theorem e1bor_ExpConv.component {ι : Type*} [Fintype ι] {m : ℝ} {φ : ℍ → ι → E} {a : ι → E}
    (h : e1bor_ExpConv m φ a) (i : ι) : e1bor_ExpConv m (fun z ↦ φ z i) (a i) := by
  obtain ⟨C, R, h⟩ := h
  exact ⟨C, R, fun z hz ↦ (norm_le_pi_norm (φ z - a) i).trans (h z hz)⟩

end ExpConv

section Tendsto

variable {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Approximation with an error tending to zero gives convergence of subspaces. -/
theorem e1bor_subspaceTendsto_of_approx {G : X → Submodule ℂ H} {l : Filter X}
    {Glim : Submodule ℂ H} {ε : X → ℝ} (h : e1_SubspaceApprox G l Glim ε)
    (hε : Tendsto ε l (𝓝 0)) : e1_SubspaceTendsto G l Glim := by
  obtain ⟨r, σ, σlim, hli, hsp, hev⟩ := h
  refine ⟨r, σ, σlim, hli, hsp, hev.mono fun x hx ↦ hx.1, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hev.mono fun x hx ↦ hx.2 i) hε

/-- A constant family of subspaces converges to its value. -/
theorem e1bor_subspaceTendsto_const (G : Submodule ℂ H) (l : Filter X) :
    e1_SubspaceTendsto (fun _ : X ↦ G) l G := by
  set b := Module.finBasis ℂ G
  have hli : LinearIndependent ℂ fun i ↦ (b i : H) := b.linearIndependent.map' G.subtype
    (Submodule.ker_subtype G)
  have hsp : Submodule.span ℂ (Set.range fun i ↦ (b i : H)) = G := by
    have : Set.range (fun i ↦ (b i : H)) = G.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨_, fun i _ ↦ (b i : H), fun i ↦ (b i : H), hli, hsp, Eventually.of_forall fun _ ↦ hsp,
    fun _ ↦ tendsto_const_nhds⟩

omit [Module.Finite ℂ H] in
/-- Determinants of converging families converge. -/
theorem e1bor_tendsto_det {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℂ H)
    {l : Filter X} {F : X → ι → H} {Flim : ι → H}
    (hF : ∀ i, Tendsto (fun x ↦ e.equivFun (F x i)) l (𝓝 (e.equivFun (Flim i)))) :
    Tendsto (fun x ↦ e.det (F x)) l (𝓝 (e.det Flim)) := by
  simp only [Module.Basis.det_apply]
  have hcont : Continuous fun M : Matrix ι ι ℂ ↦ M.det := continuous_id.matrix_det
  refine (hcont.tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply]
  exact ((continuous_apply k).tendsto _).comp (hF i)

/-- **Limits of subspaces are unique** (the Grassmannian is Hausdorff). Proved by Cramer's rule:
complete the limit frame of `A` to a basis by a basis of a complement; the complement
coordinates of any frame vector of `G x` vanish, and so do those of their limits.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5. -/
theorem e1bor_subspaceTendsto_le {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot]
    {A B : Submodule ℂ H} (hA : e1_SubspaceTendsto G l A) (hB : e1_SubspaceTendsto G l B) :
    B ≤ A := by
  classical
  obtain ⟨r, σ, σlim, hli, hspA, hevA, htA⟩ := hA
  obtain ⟨s, τ, τlim, -, hspB, hevB, htB⟩ := hB
  rw [← hspB, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  -- a complement of `A` and the combined limit basis
  obtain ⟨A', hAA'⟩ := Submodule.exists_isCompl A
  set k := finrank ℂ A'
  set u : Fin k → H := fun i ↦ (Module.finBasis ℂ A' i : H)
  have huli : LinearIndependent ℂ u :=
    (Module.finBasis ℂ A').linearIndependent.map' A'.subtype (Submodule.ker_subtype A')
  have husp : Submodule.span ℂ (Set.range u) = A' := by
    have : Set.range u = A'.subtype '' Set.range (Module.finBasis ℂ A') := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis ℂ A').span_eq, Submodule.map_top,
      Submodule.range_subtype]
  set βlim : Fin r ⊕ Fin k → H := Sum.elim σlim u
  have hβli : LinearIndependent ℂ βlim :=
    hli.sum_type huli (by rw [hspA, husp]; exact hAA'.disjoint)
  have hβsp : ⊤ ≤ Submodule.span ℂ (Set.range βlim) := by
    rw [Set.Sum.elim_range, Submodule.span_union, hspA, husp, hAA'.sup_eq_top]
  have hcard : r + k = finrank ℂ H := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hAA'
    have h2 : finrank ℂ A = r := by
      rw [← hspA, finrank_span_eq_card hli, Fintype.card_fin]
    omega
  set eqv : Fin (finrank ℂ H) ≃ Fin r ⊕ Fin k := (finCongr hcard.symm).trans finSumFinEquiv.symm
  set e : Module.Basis (Fin r ⊕ Fin k) ℂ H := (Module.finBasis ℂ H).reindex eqv
  have he : ∀ v i, e.equivFun v i = d1_coord H v (eqv.symm i) := fun v i ↦ by
    simp [e, d1_coord, Module.Basis.equivFun_apply]
  have hcoord : ∀ {φ : X → H} {v : H}, Tendsto (fun x ↦ d1_coord H (φ x)) l (𝓝 (d1_coord H v)) →
      Tendsto (fun x ↦ e.equivFun (φ x)) l (𝓝 (e.equivFun v)) := by
    intro φ v h
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [he]
    exact ((continuous_apply _).tendsto _).comp h
  set β : X → Fin r ⊕ Fin k → H := fun x ↦ Sum.elim (fun i ↦ σ i x) u
  have hβt : ∀ i, Tendsto (fun x ↦ e.equivFun (β x i)) l (𝓝 (e.equivFun (βlim i))) := by
    rintro (i | i)
    · exact hcoord (htA i)
    · exact tendsto_const_nhds
  have hDlim : e.det βlim ≠ 0 :=
    ((Module.Basis.is_basis_iff_det e).mp ⟨hβli, eq_top_iff.mpr hβsp⟩).ne_zero
  -- the complement coordinates of `τ j x` vanish eventually, hence in the limit
  have hzero : ∀ i : Fin k, e.det (Function.update βlim (Sum.inr i) (τlim j)) = 0 := by
    intro i
    have ht : Tendsto (fun x ↦ e.det (Function.update (β x) (Sum.inr i) (τ j x))) l
        (𝓝 (e.det (Function.update βlim (Sum.inr i) (τlim j)))) := by
      refine e1bor_tendsto_det e fun i' ↦ ?_
      by_cases hi : i' = Sum.inr i
      · subst hi; simpa using hcoord (htB j)
      · simpa [Function.update_of_ne hi] using hβt i'
    have hD : ∀ᶠ x in l, e.det (β x) ≠ 0 :=
      (e1bor_tendsto_det e hβt).eventually (isOpen_ne.mem_nhds hDlim)
    have hev : ∀ᶠ x in l, e.det (Function.update (β x) (Sum.inr i) (τ j x)) = 0 := by
      filter_upwards [hD, hevA, hevB] with x hx hxA hxB
      have hbasis := (Module.Basis.is_basis_iff_det e).mpr (isUnit_iff_ne_zero.mpr hx)
      set Bx := Module.Basis.mk hbasis.1 (eq_top_iff.mp hbasis.2)
      have hmem : τ j x ∈ Submodule.span ℂ (Set.range fun i ↦ σ i x) := by
        rw [hxA, ← hxB]; exact Submodule.subset_span ⟨j, rfl⟩
      have hkey : ∀ v ∈ Submodule.span ℂ (Set.range fun i ↦ σ i x),
          Bx.repr v (Sum.inr i) = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨i', rfl⟩ := h
          have : (fun i ↦ σ i x) i' = Bx (Sum.inl i') := by simp [Bx, β]
          rw [this, Module.Basis.repr_self, Finsupp.single_apply, if_neg (by simp)]
        | zero => simp
        | add _ _ _ _ ha hb => simp [ha, hb]
        | smul _ _ _ h => simp [h]
      have := congrArg (fun f ↦ f (τ j x))
        (e.det_smul_mk_coord_eq_det_update hbasis.1 (eq_top_iff.mp hbasis.2) (Sum.inr i))
      simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply] at this
      calc _ = e.det (β x) * Bx.repr (τ j x) (Sum.inr i) := this.symm
        _ = 0 := by rw [hkey _ hmem, mul_zero]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun x hx ↦ hx.symm))
  -- so `τlim j` lies in the span of the limit frame of `A`
  set Bl := Module.Basis.mk hβli hβsp
  have hcoef : ∀ i : Fin k, Bl.repr (τlim j) (Sum.inr i) = 0 := by
    intro i
    have := congrArg (fun f ↦ f (τlim j)) (e.det_smul_mk_coord_eq_det_update hβli hβsp (Sum.inr i))
    simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] at this
    exact (mul_eq_zero.mp (this.trans (hzero i))).resolve_left hDlim
  have hsum := Bl.sum_repr (τlim j)
  rw [Fintype.sum_sum_type] at hsum
  simp only [hcoef, zero_smul, Finset.sum_const_zero, add_zero] at hsum
  rw [← hspA, ← hsum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
  simp [Bl, βlim]

theorem e1bor_subspaceTendsto_unique {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot]
    {A B : Submodule ℂ H} (hA : e1_SubspaceTendsto G l A) (hB : e1_SubspaceTendsto G l B) :
    A = B :=
  le_antisymm (e1bor_subspaceTendsto_le hB hA) (e1bor_subspaceTendsto_le hA hB)

end Tendsto

theorem e1bor_tendsto_exp_atImInfty {m : ℝ} (hm : 0 < m) (C : ℝ) :
    Tendsto (fun z : ℍ ↦ C * Real.exp (-2 * π * z.im / m)) UpperHalfPlane.atImInfty (𝓝 0) := by
  have h1 : Tendsto (fun z : ℍ ↦ 2 * π / m * z.im) UpperHalfPlane.atImInfty atTop :=
    (tendsto_comap.const_mul_atTop (by positivity))
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [mul_zero] at h2
  refine h2.congr fun z ↦ ?_
  simp only [Function.comp_apply]
  congr 2
  ring

section Graph

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable {Q : LinearMap.BilinForm ℚ W} (hQ : ∀ x y, Q x y = -Q y x)
include hQ

omit [FiniteDimensional ℚ W] in
/-- For isotropic complements `Ψ`, `L` with projection `π` onto `Ψ` along `L`:
`Q(x, π y) - Q(y, π x) = Q(x, y)`. -/
theorem e1bor_proj_skew {Ψ L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hc : IsCompl Ψ L)
    (hΨ : ∀ x ∈ Ψ, ∀ y ∈ Ψ, Q.baseChange ℂ x y = 0)
    (hL : ∀ x ∈ L, ∀ y ∈ L, Q.baseChange ℂ x y = 0) (x y : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ x (Ψ.projection L hc y) - Q.baseChange ℂ y (Ψ.projection L hc x) =
      Q.baseChange ℂ x y := by
  set B := Q.baseChange ℂ
  set px := Ψ.projection L hc x
  set py := Ψ.projection L hc y
  have hpx : px ∈ Ψ := Submodule.projection_apply_mem _ _
  have hpy : py ∈ Ψ := Submodule.projection_apply_mem _ _
  have ha : x - px ∈ L := e1bor_sub_proj_mem hc x
  have hb : y - py ∈ L := e1bor_sub_proj_mem hc y
  have h1 : B px py = 0 := hΨ _ hpx _ hpy
  have h2 : B (x - px) (y - py) = 0 := hL _ ha _ hb
  have h3 : B y px = -B px y := e1bor_qc_antisymm hQ y px
  have h4 : B (y - py) px = -B px (y - py) := e1bor_qc_antisymm hQ _ _
  simp only [map_sub, LinearMap.sub_apply] at h2 h4 ⊢
  linear_combination -h2 + h1 - h3

omit [FiniteDimensional ℚ W] in
theorem e1bor_proj_polarization {Ψ L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hc : IsCompl Ψ L)
    (hΨ : ∀ x ∈ Ψ, ∀ y ∈ Ψ, Q.baseChange ℂ x y = 0)
    (hL : ∀ x ∈ L, ∀ y ∈ L, Q.baseChange ℂ x y = 0) (x y : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ x (Ψ.projection L hc y) =
      (1 / 2 : ℂ) * (Q.baseChange ℂ (x + y) (Ψ.projection L hc (x + y)) -
        Q.baseChange ℂ x (Ψ.projection L hc x) - Q.baseChange ℂ y (Ψ.projection L hc y) +
        Q.baseChange ℂ x y) := by
  have h := e1bor_proj_skew hQ hc hΨ hL x y
  simp only [map_add, LinearMap.add_apply]
  linear_combination (1 / 2 : ℂ) * h

omit hQ [FiniteDimensional ℚ W] in
theorem e1bor_one_tmul_real' (w : W) : sigmaQ W ((1 : ℂ) ⊗ₜ[ℚ] w) = (1 : ℂ) ⊗ₜ[ℚ] w := by
  change sigmaQR _ _ = _
  rw [sigmaQ_tmul, map_one]

variable (hnd : Q.Nondegenerate)
include hnd

/-- **Convergence of Lagrangian complements.** If `Ψ(z)` are isotropic complements of a real
Lagrangian `L` and `Q_ℂ(v, π_z v)` converges exponentially for every real `v`, then `Ψ(z)`
converges in the sense of frames, with the same exponential error.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (affine charts of the
Grassmannian); Siegel, Amer. J. Math. 65 (1943), §2 (the period matrix of a Lagrangian
transverse to a fixed one). -/
theorem e1bor_subspaceApprox_of_conv {L : Submodule ℂ (ℂ ⊗[ℚ] W)}
    (hL : e1bor_IsRealLagrangian Q L) (Ψ : ℍ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (hc : ∀ z, IsCompl (Ψ z) L) (hΨ : ∀ z, ∀ x ∈ Ψ z, ∀ y ∈ Ψ z, Q.baseChange ℂ x y = 0)
    {m : ℝ} (hconv : ∀ v, sigmaQ W v = v → ∃ ℓ, e1bor_ExpConv m
      (fun z ↦ Q.baseChange ℂ v ((Ψ z).projection L (hc z) v)) ℓ) :
    ∃ (C : ℝ) (G : Submodule ℂ (ℂ ⊗[ℚ] W)),
      e1_SubspaceApprox Ψ UpperHalfPlane.atImInfty G
        (fun z ↦ C * Real.exp (-2 * π * z.im / m)) := by
  classical
  set B := Q.baseChange ℂ
  set P : ℍ → (ℂ ⊗[ℚ] W) →ₗ[ℂ] (ℂ ⊗[ℚ] W) := fun z ↦ (Ψ z).projection L (hc z)
  -- step 1: `B u (P z v)` converges for all `u`, `v`
  set bV := (Module.finBasis ℚ W).baseChange ℂ
  have hbV : ∀ i, sigmaQ W (bV i) = bV i := fun i ↦ by
    simp only [bV, Module.Basis.baseChange_apply]; exact e1bor_one_tmul_real' _
  have hbasis : ∀ i j, ∃ ℓ, e1bor_ExpConv m (fun z ↦ B (bV i) (P z (bV j))) ℓ := by
    intro i j
    obtain ⟨ℓ₁, h₁⟩ := hconv (bV i + bV j) (by rw [map_add, hbV, hbV])
    obtain ⟨ℓ₂, h₂⟩ := hconv (bV i) (hbV i)
    obtain ⟨ℓ₃, h₃⟩ := hconv (bV j) (hbV j)
    refine ⟨(1 / 2 : ℂ) * (ℓ₁ - ℓ₂ - ℓ₃ + B (bV i) (bV j)), ?_⟩
    have h := ((h₁.sub h₂).sub h₃).add (e1bor_ExpConv.const m (B (bV i) (bV j)))
    have h' := h.smul (1 / 2 : ℂ)
    refine (funext fun z ↦ ?_ : (fun z ↦ B (bV i) (P z (bV j))) = _) ▸ h'
    simp only [smul_eq_mul]
    exact e1bor_proj_polarization hQ (hc z) (hΨ z) hL.isotropic _ _
  choose ℓb hℓb using hbasis
  have hall : ∀ u v, e1bor_ExpConv m (fun z ↦ B u (P z v))
      (∑ i, ∑ j, (bV.repr u i * bV.repr v j) * ℓb i j) := by
    intro u v
    have hexp : ∀ z, B u (P z v) =
        ∑ i, ∑ j, (bV.repr u i * bV.repr v j) * B (bV i) (P z (bV j)) := by
      intro z
      conv_lhs => rw [← bV.sum_repr u, ← bV.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [show (fun z ↦ B u (P z v)) = fun z ↦ ∑ i, ∑ j, (bV.repr u i * bV.repr v j) *
        B (bV i) (P z (bV j)) from funext hexp]
    refine e1bor_ExpConv.sum _ fun i _ ↦ e1bor_ExpConv.sum _ fun j _ ↦ ?_
    simpa [smul_eq_mul] using (hℓb i j).smul (bV.repr u i * bV.repr v j)
  -- step 2: a complement `L'` of `L` with a basis `x`
  obtain ⟨L', hLL'⟩ := Submodule.exists_isCompl L
  set k := finrank ℂ L'
  set x : Fin k → ℂ ⊗[ℚ] W := fun j ↦ (Module.finBasis ℂ L' j : ℂ ⊗[ℚ] W)
  have hxli : LinearIndependent ℂ x :=
    (Module.finBasis ℂ L').linearIndependent.map' L'.subtype (Submodule.ker_subtype L')
  have hxsp : Submodule.span ℂ (Set.range x) = L' := by
    have : Set.range x = L'.subtype '' Set.range (Module.finBasis ℂ L') := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis ℂ L').span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hxL' : ∀ j, x j ∈ L' := fun j ↦ (Module.finBasis ℂ L' j).2
  -- step 3: the pairing `Θ : L → ℂᵏ`, `ℓ ↦ (Q(x_i, ℓ))_i`, is a linear equivalence
  set Θ : L →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i ↦ (B (x i)).comp L.subtype with hΘ
  have hBnd := e1bor_nondegenerate_baseChange hnd
  have hΘinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ℓ hℓ
    have h1 : ∀ i, B (x i) ℓ = 0 := fun i ↦ congrFun (LinearMap.mem_ker.mp hℓ) i
    have h2 : ∀ u ∈ L', B u ℓ = 0 := by
      intro u hu
      rw [← hxsp] at hu
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact h1 i
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul _ _ _ h => simp [h]
    have h3 : ∀ u, B u ℓ = 0 := by
      intro u
      have hu : u ∈ L ⊔ L' := hLL'.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      rw [map_add, LinearMap.add_apply, hL.isotropic a ha ℓ ℓ.2, h2 b hb, add_zero]
    have : (ℓ : ℂ ⊗[ℚ] W) = 0 := hBnd.2 ℓ h3
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  have hdim : finrank ℂ L = finrank ℂ (Fin k → ℂ) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hLL'
    have h2 := hL.finrank
    rw [Module.finrank_fin_fun]
    omega
  set Θe : L ≃ₗ[ℂ] (Fin k → ℂ) := LinearEquiv.ofBijective Θ
    ⟨hΘinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΘinj⟩
  -- step 4: the graph `A_z x_j = π_z x_j - x_j ∈ L` in the coordinates `Θ`
  have hmemL : ∀ z j, P z (x j) - x j ∈ L := fun z j ↦ by
    have := L.neg_mem (e1bor_sub_proj_mem (hc z) (x j))
    rwa [neg_sub] at this
  set a : ℍ → Fin k → Fin k → ℂ := fun z j ↦ Θ ⟨P z (x j) - x j, hmemL z j⟩
  set ainf : Fin k → Fin k → ℂ := fun j i ↦
    (∑ i', ∑ j', (bV.repr (x i) i' * bV.repr (x j) j') * ℓb i' j') - B (x i) (x j)
  have ha : ∀ j, e1bor_ExpConv m (fun z ↦ a z j) (ainf j) := by
    intro j
    refine e1bor_ExpConv.pi fun i ↦ ?_
    have h := (hall (x i) (x j)).sub (e1bor_ExpConv.const m (B (x i) (x j)))
    refine (funext fun z ↦ ?_ : (fun z ↦ a z j i) = _) ▸ h
    simp [a, Θ, map_sub]
  -- step 5: frames
  set Lin : (Fin k → ℂ) →ₗ[ℂ] (Fin (finrank ℂ (ℂ ⊗[ℚ] W)) → ℂ) :=
    (d1_coord (ℂ ⊗[ℚ] W)).toLinearMap ∘ₗ L.subtype ∘ₗ Θe.symm.toLinearMap
  set σ : Fin k → ℍ → ℂ ⊗[ℚ] W := fun j z ↦ P z (x j)
  set σinf : Fin k → ℂ ⊗[ℚ] W := fun j ↦ x j + (Θe.symm (ainf j) : ℂ ⊗[ℚ] W)
  have hσ : ∀ j z, d1_coord _ (σ j z) = d1_coord _ (x j) + Lin (a z j) := by
    intro j z
    have h1 : (Θe.symm (a z j) : ℂ ⊗[ℚ] W) = P z (x j) - x j := by
      have : Θe ⟨P z (x j) - x j, hmemL z j⟩ = a z j := rfl
      rw [← this, LinearEquiv.symm_apply_apply]
    simp only [Lin, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, h1,
      ← map_add]
    congr 1
    abel
  have hσinf : ∀ j, d1_coord _ (σinf j) = d1_coord _ (x j) + Lin (ainf j) := by
    intro j
    simp [σinf, Lin, map_add]
  have hconvσ : e1bor_ExpConv m (fun z j ↦ d1_coord _ (σ j z)) (fun j ↦ d1_coord _ (σinf j)) := by
    refine e1bor_ExpConv.pi fun j ↦ ?_
    have h := (e1bor_ExpConv.const m (d1_coord _ (x j))).add ((ha j).map
      (LinearMap.toContinuousLinearMap Lin))
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    rw [hσinf, show (fun z ↦ d1_coord _ (σ j z)) = fun z ↦ d1_coord _ (x j) + Lin (a z j) from
      funext (hσ j)]
    exact h
  obtain ⟨C, R, hCR⟩ := hconvσ
  -- step 6: assembly
  refine ⟨C, Submodule.span ℂ (Set.range σinf), k, σ, σinf, ?_, rfl, ?_⟩
  · -- the limit frame is independent: project to `L'` along `L`
    refine LinearIndependent.of_comp (L'.projection L hLL'.symm) ?_
    have : (L'.projection L hLL'.symm) ∘ σinf = x := by
      funext j
      simp only [Function.comp_apply, σinf, map_add]
      rw [Submodule.projection_apply_of_mem_left _ (hxL' j),
        Submodule.projection_apply_of_mem_right _ (Θe.symm (ainf j)).2, add_zero]
    rw [this]; exact hxli
  · refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨R, fun z hz ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · -- the frame spans `Ψ z`
      have hr : Set.range (fun i ↦ σ i z) = P z '' Set.range x := by
        rw [← Set.range_comp]; rfl
      rw [hr, ← Submodule.map_span, hxsp]
      refine le_antisymm ?_ ?_
      · rintro _ ⟨u, -, rfl⟩
        exact Submodule.projection_apply_mem _ _
      · intro w hw
        have hu : w ∈ L ⊔ L' := hLL'.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨a', ha', b', hb', hab⟩ := Submodule.mem_sup.mp hu
        refine ⟨b', hb', ?_⟩
        have h1 : P z w = w := Submodule.projection_apply_of_mem_left _ hw
        rw [← hab, map_add, Submodule.projection_apply_of_mem_right _ ha', zero_add] at h1
        exact h1.trans hab
    · exact (norm_le_pi_norm (fun j ↦ d1_coord _ (σ j z) - d1_coord _ (σinf j)) i).trans
        (hCR z hz)

end Graph

end HodgeLean.Foundations.Program
