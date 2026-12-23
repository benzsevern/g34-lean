module

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalLeftPatchDefs

import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersProofs
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySplitFramePatch
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLocalPeriodAndEigenTransport

@[expose] public section

noncomputable section
open Filter Topology Manifold HodgeLean.Papers
open scoped BigOperators Matrix UpperHalfPlane ContDiff
namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)

variable {W : TopologicalSpace.Opens Base}
  {s : marked_smoothing_domain W → PrintedCoverIndex}
  (D : MarkedDiagonalIntegralData W s)

local notation "zRef" => (fun _ : Fin 17 ↦ D.reference)
local notation "bRef" => (boundary_cover 17 zRef)
local notation "Ref" => (D.variation.L.cFiber bRef)
local notation "A" => (marked_diagonal_operator D : Module.End ℂ Ref)

private lemma patchGraph_le (b : Bool) (Γ : Base → Fin (4 ^ 2) → ℂ) (z : ℍ) :
    markedDiagonalPatchGraph D b Γ z ≤
      Module.End.eigenspace A (if b then hp_embed QuadraticAlgebra.omega else -hp_embed QuadraticAlgebra.omega) := by
  rintro _ ⟨v, _, rfl⟩
  exact (MarkedFullSlitFrame.mark D b v).property

private lemma patchGraph_holomorphic
    (Γ : Base → Fin (4 ^ 2) → ℂ) {T : TopologicalSpace.Opens Base}
    (hΓ : AnalyticOnNhd ℂ Γ T) {U : Set ℍ} (hU : IsOpen U)
    (hUT : ∀ z ∈ U, marked_diagonal_parameter D z ∈ T) :
    d1_IsHolomorphicFamilyOn ℂ (markedDiagonalPatchGraph D true Γ) U := by
  let f (z : ℍ) := Matrix.toLin' (wtr_toMat 4 (Γ (marked_diagonal_parameter D z)))
  let embed := MarkedFullSlitFrame.embed D true
  let g (z : ℍ) := embed ∘ₗ LinearMap.id.prod (f z)
  let σ (k : Fin 4) (z : ℍ) := g z (Pi.basisFun ℂ (Fin 4) k)
  have hembed : Function.Injective embed :=
    Subtype.val_injective.comp (MarkedFullSlitFrame.mark D true).injective
  intro b hb
  refine ⟨U, hU, hb, subset_rfl, 4, σ, ?_, ?_⟩
  · intro k z hz
    let param (w : ℂ) : Base :=
      fun _ ↦ (D.radius : ℂ) * Complex.exp (2 * Real.pi * Complex.I * w / (1 : ℝ))
    have hparam : AnalyticAt ℂ param (z : ℂ) := by
      apply analyticAt_pi_iff.mpr
      intro j
      exact analyticAt_const.mul (analyticAt_cexp.comp
        ((analyticAt_const.mul analyticAt_id).div_const))
    have hΓz : AnalyticAt ℂ (Γ ∘ param) (z : ℂ) :=
      (hΓ (param z) (hUT z hz)).comp hparam
    let v := Pi.basisFun ℂ (Fin 4) k
    have htail : AnalyticAt ℂ
        (fun w ↦ Matrix.toLin' (wtr_toMat 4 (Γ (param w))) v) (z : ℂ) := by
      dsimp only [v]
      rw [Pi.basisFun_apply]
      simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
      exact analyticAt_pi_iff.mpr fun j ↦
        (analyticAt_pi_iff.mp hΓz) (Fin.cast (sq 4).symm (finProdFinEquiv (j, k)))
    let L := ((d1_coord Ref).toLinearMap ∘ₗ embed).toContinuousLinearMap
    let col (w : ℂ) := (v, Matrix.toLin' (wtr_toMat 4 (Γ (param w))) v)
    have hcol : AnalyticAt ℂ col (z : ℂ) := analyticAt_const.prod htail
    have hcoord : AnalyticAt ℂ (L ∘ col) (z : ℂ) := (L.analyticAt (col z)).comp hcol
    change ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ, Fin (Module.finrank ℂ Ref) → ℂ) ω
      ((L ∘ col) ∘ ((↑) : ℍ → ℂ)) U z
    exact (hcoord.contDiffAt.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)).contMDiffWithinAt
  · intro z hz
    have hg : Function.Injective (g z) := by
      intro x y hxy
      exact congrArg Prod.fst (hembed hxy)
    refine ⟨(Pi.basisFun ℂ (Fin 4)).linearIndependent.map' (g z)
      (LinearMap.ker_eq_bot.mpr hg), ?_⟩
    change Submodule.span ℂ (Set.range (g z ∘ Pi.basisFun ℂ (Fin 4))) =
      (f z).graph.map embed
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq,
      ← LinearMap.range_eq_map, LinearMap.graph_eq_range_prod, ← LinearMap.range_comp]

theorem marked_left_graph_diagonal_patch_aux
    (J : ∀ b, Module.End ℚ (D.variation.L.fiber b))
    (hJ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : D.variation.L.fiber b),
      D.variation.L.transport γ (J b x) = J c (D.variation.L.transport γ x))
    (hmark : (J bRef).baseChange ℂ = A)
    (T : TopologicalSpace.Opens Base) (h0 : (0 : Base) ∈ T)
    (Γ : Bool → Base → Fin (4 ^ 2) → ℂ)
    (hΓ : ∀ b, AnalyticOnNhd ℂ (Γ b) T)
    (hsplit : ∀ z : ℍ, marked_diagonal_parameter D z ∈ T →
      boundary_untwisted D.variation zRef (fun _ ↦ z) 1 =
        markedDiagonalPatchGraph D true (Γ true) z ⊔
          markedDiagonalPatchGraph D false (Γ false) z) :
    ∃ Y : ℝ,
      let U : Set ℍ := {z | Y < z.im}
      let S : Set ℍ := U ∩ {z | |z.re| < 1 / 4}
      IsOpen U ∧ IsPreconnected U ∧ IsOpen S ∧ S.Nonempty ∧ S ⊆ U ∧
        (∀ᶠ z in UpperHalfPlane.atImInfty, z ∈ U) ∧
        d1_IsHolomorphicFamilyOn ℂ (markedDiagonalPatchLifted D) U ∧
        d1_IsHolomorphicFamilyOn ℂ (markedDiagonalPatchGraph D true (Γ true)) U ∧
        Set.EqOn (markedDiagonalPatchLifted D) (markedDiagonalPatchGraph D true (Γ true)) S := by
  have hT : ∀ᶠ z in UpperHalfPlane.atImInfty, marked_diagonal_parameter D z ∈ T :=
    (MarkedDiagonalSuppliersProofs.diagonalParameter_tendsto D) (T.isOpen.mem_nhds h0)
  obtain ⟨R, hR⟩ := (UpperHalfPlane.atImInfty_mem _).mp hT
  let Y := max R 0 + 1
  let U : Set ℍ := {z | Y < z.im}
  let S : Set ℍ := U ∩ {z | |z.re| < 1 / 4}
  have hY : 0 < Y := by dsimp [Y]; linarith [le_max_right R (0 : ℝ)]
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp UpperHalfPlane.continuous_coe)
  have hS : IsOpen S := hU.inter
    (isOpen_lt (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).abs continuous_const)
  have hconn : IsPreconnected U := by
    apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.isPreconnected_image.mp
    have himage : ((↑) : ℍ → ℂ) '' U = {w | Y < w.im} := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hw
        exact ⟨⟨w, hY.trans hw⟩, hw, rfl⟩
    rw [himage]
    exact (convex_halfSpace_gt Complex.imLm.isLinear Y).isPreconnected
  let zi : ℍ := ⟨⟨0, Y + 1⟩, by linarith⟩
  have hne : S.Nonempty := ⟨zi, by
    change Y < Y + 1 ∧ |(0 : ℝ)| < 1 / 4
    exact ⟨by linarith, by norm_num⟩⟩
  have hUT : ∀ z ∈ U, marked_diagonal_parameter D z ∈ T := by
    intro z hz
    apply hR
    change Y < z.im at hz
    dsimp [Y] at hz
    linarith [le_max_left R (0 : ℝ)]
  let a : ℂ := hp_embed QuadraticAlgebra.omega
  have hsq : a ^ 2 = (-3 : ℂ) := by
    dsimp only [a]
    rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero, map_neg, map_ofNat]
  have hneRoot : a ≠ -a := by
    intro h
    rw [CharZero.eq_neg_self_iff.mp h] at hsq
    norm_num at hsq
  have hdisj : Disjoint (Module.End.eigenspace A a) (Module.End.eigenspace A (-a)) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    have he := (Module.End.mem_eigenspace_iff.mp hx).symm.trans
      (Module.End.mem_eigenspace_iff.mp hy)
    have hz : (a - (-a)) • x = 0 := by rw [sub_smul, he, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hneRoot)
  have hpatch := (boundary_splitFrame_patch (Module.End.eigenspace A a) (Module.End.eigenspace A (-a)) hdisj
    (fun z : ℍ ↦ boundary_untwisted D.variation zRef (fun _ ↦ z) 1)
    (markedDiagonalPatchGraph D true (Γ true))
    (markedDiagonalPatchGraph D false (Γ false)) U
    (fun z _ ↦ patchGraph_le D true (Γ true) z)
    (fun z _ ↦ patchGraph_le D false (Γ false) z)
    (fun z hz ↦ hsplit z (hUT z hz))).1
  have heq : Set.EqOn (markedDiagonalPatchLifted D)
      (markedDiagonalPatchGraph D true (Γ true)) U := by
    intro z hz
    have h := boundary_untwisted_inf_eigenspace_of_flat D.variation J hJ 1
      zRef (fun _ ↦ z) a
    rw [hmark] at h
    exact h.symm.trans (hpatch hz)
  have hQ := patchGraph_holomorphic D (Γ true) (hΓ true) hU hUT
  have hP : d1_IsHolomorphicFamilyOn ℂ (markedDiagonalPatchLifted D) U := by
    intro z hz
    obtain ⟨V, hV, hzV, hVU, n, σ, hσ, hspan⟩ := hQ z hz
    refine ⟨V, hV, hzV, hVU, n, σ, hσ, fun w hw ↦ ?_⟩
    exact ⟨(hspan w hw).1, (hspan w hw).2.trans (heq (hVU hw)).symm⟩
  exact ⟨Y, hU, hconn, hS, hne, Set.inter_subset_left,
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨Y + 1, fun z hz ↦ show Y < z.im by linarith⟩,
    hP, hQ, heq.mono Set.inter_subset_left⟩

#print axioms marked_left_graph_diagonal_patch_aux

end HodgeLean.Foundations.Program.G34Native
