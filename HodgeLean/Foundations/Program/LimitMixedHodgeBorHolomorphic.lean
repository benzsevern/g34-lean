module

public import HodgeLean.Foundations.Program.VariationHodgeDefs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

@[expose] public section

/-!
# Holomorphic projections along a holomorphic family of subspaces over `ℍ`

Track E1, stage BOR. Let `G : ℍ → Submodule ℂ H` be a holomorphic family in
D1's sense (`d1_IsHolomorphicFamilyOn`: locally spanned by linearly independent holomorphic
frames), and let `L` be a fixed complement of every `G z`. For a fixed vector `v` and a linear
form `g`, the function `z ↦ g (π_z v)`, where `π_z` is the projection onto `G z` along `L`, is
holomorphic on `ℍ` (`e1bor_mdifferentiable_projection`).

Near a point, the frame of `G z` and a basis of `L` form a basis `b(z)` of `H`; by Cramer's rule
the coordinates of `v` in `b(z)` are quotients of determinants of matrices with holomorphic
entries (`Module.Basis.det_smul_mk_coord_eq_det_update`), with nonvanishing denominator.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold UpperHalfPlane ContDiff

namespace HodgeLean.Foundations.Program

/-- The determinant of a matrix with entries differentiable at `z` is differentiable at `z`.
Source: the Leibniz formula `Matrix.det_apply'`. -/
theorem e1bor_differentiableAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ}
    {z : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun w ↦ M w i j) z) :
    DifferentiableAt ℂ (fun w ↦ (M w).det) z := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun i _ ↦ h _ _)

example : DifferentiableAt ℂ (fun _ : ℂ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ).det) 0 :=
  e1bor_differentiableAt_det fun _ _ ↦ differentiableAt_const _

/-- The projection onto `p` along `q` of `x + y` with `x ∈ p`, `y ∈ q` is `x`. -/
theorem e1bor_projection_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {p q : Submodule ℂ E}
    (h : IsCompl p q) {v x y : E} (hx : x ∈ p) (hy : y ∈ q) (hv : v = x + y) :
    p.projection q h v = x := by
  rw [hv, map_add, Submodule.projection_apply_of_mem_left h hx,
    Submodule.projection_apply_of_mem_right h hy, add_zero]

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- A linear form is a linear combination of the coordinates `d1_coord`. -/
theorem e1bor_linear_eq_sum (g : H →ₗ[ℂ] ℂ) (x : H) :
    g x = ∑ m, d1_coord H x m * g (Module.finBasis ℂ H m) := by
  have h := congrArg g ((Module.finBasis ℂ H).sum_repr x)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [d1_coord, Module.Basis.equivFun_apply]
  exact h.symm

/-- Coordinates of a `d1`-holomorphic map on an open subset of `ℍ`, in the chart
`UpperHalfPlane.ofComplex`, are complex differentiable. -/
theorem e1bor_differentiableAt_coord {σ : ℍ → H} {W : Set ℍ} (hW : IsOpen W)
    (hσ : d1_IsHolomorphicOn ℂ σ W) {z : ℍ} (hz : z ∈ W) (m : Fin (finrank ℂ H)) :
    DifferentiableAt ℂ ((fun z ↦ d1_coord H (σ z) m) ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (finrank ℂ H) → ℂ) ω (d1_coord H ∘ σ) z :=
    hσ.contMDiffAt (hW.mem_nhds hz)
  have h2 := (h1.mdifferentiableAt (by simp))
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ d1_coord H (σ z) m) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (finrank ℂ H) ↦ ℂ) m).mdifferentiableAt.comp
      z h2
  exact UpperHalfPlane.mdifferentiableAt_iff.mp h3

/-- **Holomorphic projections.** If `G` is a holomorphic family of subspaces over `ℍ` and `L` is
a complement of every `G z`, then `z ↦ g (π_z v)` is holomorphic, where `π_z` is the projection
onto `G z` along `L`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (holomorphic charts of
the Grassmannian); Cramer's rule. -/
theorem e1bor_mdifferentiable_projection (G : ℍ → Submodule ℂ H)
    (hG : d1_IsHolomorphicFamilyOn ℂ G Set.univ) (L : Submodule ℂ H)
    (hc : ∀ z, IsCompl (G z) L) (g : H →ₗ[ℂ] ℂ) (v : H) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ g ((G z).projection L (hc z) v)) := by
  classical
  intro z₁
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  obtain ⟨Wo, hWo, hz₁, -, r, σ, hσ, hfr⟩ := hG z₁ (Set.mem_univ _)
  set s := finrank ℂ L
  let ℓ : Fin s → H := fun j ↦ (Module.finBasis ℂ L j : H)
  have hℓli : LinearIndependent ℂ ℓ :=
    (Module.finBasis ℂ L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hℓsp : Submodule.span ℂ (Set.range ℓ) = L := by
    have : Set.range ℓ = L.subtype '' Set.range (Module.finBasis ℂ L) := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis ℂ L).span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let b : ℍ → Fin r ⊕ Fin s → H := fun z ↦ Sum.elim (fun i ↦ σ i z) ℓ
  have hli : ∀ z ∈ Wo, LinearIndependent ℂ (b z) := fun z hz ↦
    ((hfr z hz).1.sum_type hℓli (by rw [(hfr z hz).2, hℓsp]; exact (hc z).disjoint))
  have hsp : ∀ z ∈ Wo, ⊤ ≤ Submodule.span ℂ (Set.range (b z)) := fun z hz ↦ by
    rw [Set.Sum.elim_range, Submodule.span_union, (hfr z hz).2, hℓsp, (hc z).sup_eq_top]
  have hcard : r + s = finrank ℂ H := by
    have h1 := Submodule.finrank_add_eq_of_isCompl (hc z₁)
    have h2 : finrank ℂ (G z₁) = r := by
      rw [← (hfr z₁ hz₁).2, finrank_span_eq_card (hfr z₁ hz₁).1, Fintype.card_fin]
    omega
  let eqv : Fin (finrank ℂ H) ≃ Fin r ⊕ Fin s := (finCongr hcard.symm).trans finSumFinEquiv.symm
  let e : Module.Basis (Fin r ⊕ Fin s) ℂ H := (Module.finBasis ℂ H).reindex eqv
  have he : ∀ x k, e.repr x k = d1_coord H x (eqv.symm k) := fun x k ↦ by
    simp [e, d1_coord, Module.Basis.equivFun_apply]
  -- determinants of families with differentiable coordinates
  have hdet : ∀ F : ℍ → Fin r ⊕ Fin s → H,
      (∀ j k, DifferentiableAt ℂ ((fun z ↦ d1_coord H (F z j) k) ∘ UpperHalfPlane.ofComplex)
        (z₁ : ℂ)) →
      DifferentiableAt ℂ ((fun z ↦ e.det (F z)) ∘ UpperHalfPlane.ofComplex) (z₁ : ℂ) := by
    intro F hF
    simp only [Function.comp_def, Module.Basis.det_apply]
    refine e1bor_differentiableAt_det fun k j ↦ ?_
    simp only [Module.Basis.toMatrix_apply, he]
    exact hF j (eqv.symm k)
  have hb : ∀ j k, DifferentiableAt ℂ ((fun z ↦ d1_coord H (b z j) k) ∘
      UpperHalfPlane.ofComplex) (z₁ : ℂ) := by
    intro j k
    rcases j with i | j
    · simpa [b] using e1bor_differentiableAt_coord hWo (hσ i) hz₁ k
    · simp only [b, Sum.elim_inr]
      exact differentiableAt_const _
  have hbu : ∀ i j k, DifferentiableAt ℂ
      ((fun z ↦ d1_coord H (Function.update (b z) (Sum.inl i) v j) k) ∘
        UpperHalfPlane.ofComplex) (z₁ : ℂ) := by
    intro i j k
    by_cases hj : j = Sum.inl i
    · subst hj
      simp only [Function.update_self]
      exact differentiableAt_const _
    · simp only [Function.update_of_ne hj]
      exact hb j k
  -- the Cramer expression
  let D : ℍ → ℂ := fun z ↦ e.det (b z)
  let N : ℍ → Fin r → ℂ := fun z i ↦ e.det (Function.update (b z) (Sum.inl i) v)
  let cr : ℍ → ℂ := fun z ↦ ∑ i, N z i / D z * g (σ i z)
  have hD0 : ∀ z ∈ Wo, D z ≠ 0 := fun z hz ↦
    ((Module.Basis.is_basis_iff_det e).mp ⟨hli z hz, eq_top_iff.mpr (hsp z hz)⟩).ne_zero
  have hformula : ∀ z ∈ Wo, g ((G z).projection L (hc z) v) = cr z := by
    intro z hz
    set B := Module.Basis.mk (hli z hz) (hsp z hz)
    have hD : ∀ k, D z * B.repr v k = e.det (Function.update (b z) k v) := by
      intro k
      have := congrArg (fun f ↦ f v) (e.det_smul_mk_coord_eq_det_update (hli z hz) (hsp z hz) k)
      simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply] at this
      exact this
    have hsum := B.sum_repr v
    rw [Fintype.sum_sum_type] at hsum
    simp only [B, Module.Basis.mk_apply, b, Sum.elim_inl, Sum.elim_inr] at hsum
    have hproj : (G z).projection L (hc z) v = ∑ i, B.repr v (Sum.inl i) • σ i z := by
      refine e1bor_projection_eq (hc z) (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
          hsum.symm
      · rw [← (hfr z hz).2]; exact Submodule.subset_span ⟨i, rfl⟩
      · rw [← hℓsp]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [hproj, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, eq_div_of_mul_eq (hD0 z hz) ((mul_comm _ _).trans (hD _))]
  -- differentiability of the Cramer expression
  have hcr : DifferentiableAt ℂ (cr ∘ UpperHalfPlane.ofComplex) (z₁ : ℂ) := by
    have hDz : (D ∘ UpperHalfPlane.ofComplex) (z₁ : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.ofComplex_apply] using hD0 z₁ hz₁
    simp only [cr, Function.comp_def]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    refine ((hdet _ (hbu i)).div (hdet _ hb) hDz).mul ?_
    have hg : DifferentiableAt ℂ (fun w ↦ ∑ m, d1_coord H (σ i (UpperHalfPlane.ofComplex w)) m *
        g (Module.finBasis ℂ H m)) (z₁ : ℂ) :=
      DifferentiableAt.fun_sum fun m _ ↦
        (e1bor_differentiableAt_coord hWo (hσ i) hz₁ m).mul (differentiableAt_const _)
    exact hg.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ e1bor_linear_eq_sum g _)
  refine hcr.congr_of_eventuallyEq ?_
  have hS : UpperHalfPlane.coe '' Wo ∈ 𝓝 (z₁ : ℂ) :=
    (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap Wo hWo).mem_nhds ⟨z₁, hz₁, rfl⟩
  filter_upwards [hS] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  exact hformula z hz

end HodgeLean.Foundations.Program
