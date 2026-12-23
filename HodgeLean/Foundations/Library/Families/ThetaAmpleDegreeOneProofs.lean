module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneAtlas
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneLattice
public import HodgeLean.Foundations.DivisorClassHodgeDefs
public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian8CurvatureProofsPart2
import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneCoordinates
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
import HodgeLean.Foundations.AutomorphyChernClass
import HodgeLean.Foundations.DivisorClassHodge
import HodgeLean.Foundations.Program.TorusAlgebraization
import Mathlib.Analysis.RCLike.Extend

/-! # Proof of the degree-one core (units C2-C6 and the core wrapper)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Adapters HodgeLean.Foundations.AppellHumbert
open HodgeLean.Foundations.AutomorphyChernClass
open scoped TensorProduct Topology

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

theorem MarkedUniformization.atlasRiemannForm_pos_aux (u : MarkedUniformization X)
    (A : bh8_ProjectiveAtlas u.dim u.lattice) :
    ∃ (E : u.lattice →+ u.lattice →+ ℤ)
      (B : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ),
      (∀ l, E l l = 0) ∧ (∀ l m : u.lattice, B l m = E l m) ∧
      IsTypeOneOne (fun v w ↦ B v w) ∧ (∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) ∧
      ∀ l m : u.lattice,
        (E l m : ℝ) = bh8_surfacePeriod u.dim (bh8_curvature u.dim u.lattice A) 0 l m := by
  obtain ⟨hform, hper, halt, h11, hp, hc⟩ := bh8_curvature_geometry_aux u.dim u.lattice A
  have hrank : Module.finrank ℤ u.lattice = 2 * u.dim := by
    rw [ZLattice.rank ℝ u.lattice, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
    exact congrArg (· * u.dim) Complex.finrank_real_complex
  haveI := ZLattice.module_finite ℝ u.lattice
  haveI := ZLattice.module_free ℝ u.lattice
  let b : Module.Basis (Fin (2 * u.dim)) ℤ u.lattice := Module.finBasisOfFinrankEq ℤ u.lattice hrank
  obtain ⟨hperiod, ha, ht, hpos⟩ := bh8_averaging_aux u.dim u.lattice b
    (bh8_curvature _ _ A) hform hper halt h11 hp hc
  let B := bh8_bilinear u.dim (bh8_average u.dim u.lattice b (bh8_curvature _ _ A))
  have hi (l m : u.lattice) : ∃ k : ℤ, B l m = k := by
    obtain ⟨k, hk⟩ := bh8_chern_periods_aux u.dim u.lattice A 0 l m
    exact ⟨k, (hperiod l m).trans hk⟩
  let E := bh8_integralRestriction u.dim u.lattice B hi
  have he (l m : u.lattice) : B l m = (E l m : ℝ) := by
    obtain ⟨k, hk⟩ := hi l m
    change B l m = (⌊B l m⌋ : ℝ)
    rw [hk, Int.floor_intCast]
  refine ⟨E, B, fun l ↦ ?_, he, ht, hpos, fun l m ↦ (he l m).symm.trans (hperiod l m)⟩
  have h : (E l l : ℝ) = 0 := (he l l).symm.trans (ha l)
  exact_mod_cast h

theorem exists_atlasFactor_aux {n : ℕ} (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (S : (Fin n → ℂ) → (Fin (A.N + 1) → ℂ))
    (hS : AnalyticOnNhd ℂ S Set.univ) (v : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p)) (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0)
    (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z) :
    ∃ a : Λ → (Fin n → ℂ) → ℂ, (∀ l, Differentiable ℂ (a l)) ∧ (∀ l z, a l z ≠ 0) ∧
      (∀ (l m : Λ) z, a (l + m) z = a l (z + m) * a m z) ∧
      ∀ (l : Λ) z, S (z + l) = a l z • S z := by
  have hSne : ∀ z, S z ≠ 0 := fun z ↦ by
    rw [hSv z z (A.anchor z)]
    exact smul_ne_zero (hv0 z z (A.anchor z)) (A.nonzero z z (A.anchor z))
  have htrans (l : Λ) (z : Fin n → ℂ) :
      ∃ e : (Fin n → ℂ) → ℂ, AnalyticAt ℂ e z ∧ e z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, S (w + l) = e w • S w := by
    obtain ⟨e, he, he0, heq⟩ := A.transition l z (z + l) z (A.anchor z) (A.anchor (z + l))
    let e' := fun w ↦ v (z + l) (w + l) * e w / v z w
    have hvq : AnalyticAt ℂ (fun w ↦ v (z + l) (w + l)) z :=
      (hv (z + l) (z + l) (A.anchor (z + l))).comp
        (f := fun w ↦ w + (l : Fin n → ℂ)) (x := z) (analyticAt_id.add analyticAt_const)
    have hvp := hv z z (A.anchor z)
    refine ⟨e', (hvq.mul he).div hvp (hv0 z z (A.anchor z)),
      div_ne_zero (mul_ne_zero (hv0 (z + l) (z + l) (A.anchor (z + l))) he0)
        (hv0 z z (A.anchor z)), ?_⟩
    have hq : ∀ᶠ w in 𝓝 z, w + (l : Fin n → ℂ) ∈ A.U (z + l) :=
      (show Continuous (fun w : Fin n → ℂ ↦ w + (l : Fin n → ℂ)) from
        continuous_id.add continuous_const).continuousAt.eventually
        ((A.open_U (z + l)).mem_nhds (A.anchor (z + l)))
    filter_upwards [heq, (A.open_U z).mem_nhds (A.anchor z), hq] with w hw hp hq
    rw [hSv (z + l) (w + l) hq, hSv z w hp, hw]
    dsimp only [e']
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hv0 z w hp)]
  choose e he he0 heq using htrans
  let a : Λ → (Fin n → ℂ) → ℂ := fun l z ↦ e l z z
  have hSa : ∀ (l : Λ) z, S (z + l) = a l z • S z := fun l z ↦ (heq l z).self_of_nhds
  have hloc : ∀ (l : Λ) z, a l =ᶠ[𝓝 z] e l z := by
    intro l z
    filter_upwards [heq l z] with w hw
    exact bh8_chern_transition_unique (S w) (hSne w) ((hSa l w).symm.trans hw)
  refine ⟨a, fun l z ↦ (he l z).differentiableAt.congr_of_eventuallyEq (hloc l z),
    fun l z ↦ he0 l z, ?_, hSa⟩
  intro l m z
  apply bh8_chern_transition_unique (S z) (hSne z)
  rw [← hSa (l + m) z, mul_smul, ← hSa m z, ← hSa l (z + m)]
  congr 1
  rw [Submodule.coe_add]
  abel

theorem MarkedUniformization.hasCocycleCoordinates_of_sectionAtlas_aux
    (u : MarkedUniformization X) {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M) {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj]
    (A : bh8_ProjectiveAtlas u.dim u.lattice)
    (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)) (hA : u.IsSectionAtlas 𝔓 A i)
    (S : (Fin u.dim → ℂ) → (Fin (A.N + 1) → ℂ)) (hS : AnalyticOnNhd ℂ S Set.univ)
    (v : (Fin u.dim → ℂ) → (Fin u.dim → ℂ) → ℂ) (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p))
    (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0) (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z)
    (a : u.lattice → (Fin u.dim → ℂ) → ℂ) (ha : ∀ (l : u.lattice) z, S (z + l) = a l z • S z) :
    Nonempty (HasCocycleCoordinates X M u (fun l z ↦ a (u.latticePoint l) z)) := by
  obtain ⟨hN, hmem, heval⟩ := hA
  subst hN
  have hSd : Differentiable ℂ S := fun z ↦ (hS z (Set.mem_univ z)).differentiableAt
  have hS1 : ∀ z k, S z k = v z z * u.chartLift 𝔓 (i z) z k := by
    intro z k
    have h1 := heval z z (A.anchor z) k
    rw [Fin.cast_eq_self] at h1
    rw [hSv z z (A.anchor z), Pi.smul_apply, smul_eq_mul, h1]
    rfl
  have hov : ∀ j z, z ∈ u.chartDomain 𝔓 j → ∀ k,
      u.chartLift 𝔓 (i z) z k = u.chartLift 𝔓 (i z) z j * u.chartLift 𝔓 j z k :=
    fun j z hj k ↦ congrFun (u.chartLift_overlap 𝔓 j (i z) hj (hmem z z (A.anchor z))) k
  refine u.nonempty_hasCocycleCoordinates_of_lift 𝔓 S (fun l z ↦ a (u.latticePoint l) z)
    (fun j ↦ differentiable_pi.mp hSd j) (fun l z ↦ ha (u.latticePoint l) z) ?_ ?_
  · intro j z hj
    rw [hS1]
    refine mul_ne_zero (hv0 z z (A.anchor z)) fun h0 ↦ ?_
    have h1 := hov j z hj (i z)
    rw [u.chartLift_apply_self 𝔓 (i z) (hmem z z (A.anchor z)), h0, zero_mul] at h1
    exact one_ne_zero h1
  · intro j k z hj
    change u.chartLift 𝔓 j z k * S z j = S z k
    rw [hS1 z j, hS1 z k, hov j z hj k]
    ring

theorem chernForm_atlasFactor_aux {n : ℕ} (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (S : (Fin n → ℂ) → (Fin (A.N + 1) → ℂ))
    (hS : AnalyticOnNhd ℂ S Set.univ) (v : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p)) (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0)
    (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z)
    (a : Λ → (Fin n → ℂ) → ℂ) (ha : ∀ l, Differentiable ℂ (a l)) (ha0 : ∀ l z, a l z ≠ 0)
    (hSa : ∀ (l : Λ) z, S (z + l) = a l z • S z) (l m : Λ) :
    (chernForm (dc1_factorLog a) l m : ℝ) = -bh8_surfacePeriod n (bh8_curvature n Λ A) 0 l m := by
  have hSne : ∀ z, S z ≠ 0 := fun z ↦ by
    rw [hSv z z (A.anchor z)]
    exact smul_ne_zero (hv0 z z (A.anchor z)) (A.nonzero z z (A.anchor z))
  have han : ∀ f : (Fin n → ℂ) → ℂ, Differentiable ℂ f → ∀ z, AnalyticAt ℂ f z :=
    fun f hf z ↦
      HodgeLean.Foundations.AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn
        isOpen_univ hf.differentiableOn z (Set.mem_univ z)
  have hF := dc1_factorLog_spec Λ a ha ha0
  have hcoc : ∀ (l m : Λ) z, a (l + m) z = a l (z + m) * a m z := by
    intro l m z
    apply bh8_chern_transition_unique (S z) (hSne z)
    rw [← hSa (l + m) z, mul_smul, ← hSa m z, ← hSa l (z + m)]
    congr 1
    rw [Submodule.coe_add]
    abel
  have hlog := spec_logForm_eq_chernForm a (dc1_factorLog a) hcoc (fun l z ↦ (hF l).2 z)
    (fun l ↦ (hF l).1.continuous) 0 l m
  have himm (z w : Fin n → ℂ) (c : ℂ) (he : fderiv ℂ S z w = c • S z) : w = 0 := by
    have hlocal : S =ᶠ[𝓝 z] (fun w ↦ v z w • A.s z w) := by
      filter_upwards [(A.open_U z).mem_nhds (A.anchor z)] with w hw using hSv z w hw
    rw [hlocal.fderiv_eq, hSv z z (A.anchor z)] at he
    exact bh8_chern_gauge_immersion (A.s z) (v z) z
      (A.analytic z z (A.anchor z)).differentiableAt
      (hv z z (A.anchor z)).differentiableAt (hv0 z z (A.anchor z))
      (A.immersion z z (A.anchor z)) w c he
  let B : bh8_ProjectiveAtlas n Λ :=
    { N := A.N
      U := fun _ ↦ Set.univ
      s := fun _ ↦ S
      open_U := fun _ ↦ isOpen_univ
      anchor := fun _ ↦ Set.mem_univ _
      analytic := fun _ ↦ hS
      nonzero := fun _ z _ ↦ hSne z
      immersion := fun _ z _ w c ↦ himm z w c
      transition := fun l _ _ z _ _ ↦
        ⟨a l, han (a l) (ha l) z, ha0 l z, Filter.Eventually.of_forall fun w ↦ hSa l w⟩ }
  have hcurv : bh8_curvature n Λ A = bh8_curvature n Λ B := by
    funext z
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousLinearMap.ext
    intro t
    obtain ⟨g, hg, he⟩ := bh8_chern_local_log (v z) z
      (hv z z (A.anchor z)) (hv0 z z (A.anchor z))
    have hpot : bh8_potential n Λ B z =ᶠ[𝓝 z]
        (fun x ↦ bh8_potential n Λ A z x + (2 * g x).re) := by
      filter_upwards [(A.open_U z).mem_nhds (A.anchor z), he] with x hx hexp
      change Real.log (∑ j, Complex.normSq (S x j)) =
        Real.log (∑ j, Complex.normSq (A.s z x j)) + (2 * g x).re
      rw [hSv z x hx, bh8_chern_log_normSq_smul _ (A.nonzero z x hx) _ (hv0 z x hx),
        ← hexp, bh8_chern_log_normSq_exp]
      simp [Complex.mul_re, add_comm]
    have hH := bh8_chern_hessian_gauge (bh8_potential n Λ A z)
      (bh8_potential n Λ B z) (fun x ↦ 2 * g x) z w t
      (bh8_chern_potential_contDiffAt n Λ A z z (A.anchor z))
      (analyticAt_const.mul hg) hpot
    rw [bh8_chern_curvature_in_chart n Λ B z z w t (Set.mem_univ _),
      bh8_chern_curvature_in_chart n Λ A z z w t (A.anchor z), hH]
  have hedge (z : Fin n → ℂ) (l' : Λ) (u : Fin n → ℂ) :
      (∫ t in Set.Icc (0 : Fin 1 → ℝ) 1, -(1 / (4 * Real.pi)) *
          fderiv ℝ (bh8_potential n Λ B 0) (z + l' + t 0 • u) (Complex.I • u)) -
        (∫ t in Set.Icc (0 : Fin 1 → ℝ) 1, -(1 / (4 * Real.pi)) *
          fderiv ℝ (bh8_potential n Λ B 0) (z + t 0 • u) (Complex.I • u)) =
        (dc1_factorLog a l' (z + u)).re - (dc1_factorLog a l' z).re := by
    let G : (Fin n → ℂ) → ℂ := fun w ↦ 2 * Real.pi * Complex.I * dc1_factorLog a l' w
    have hG : ∀ w, AnalyticAt ℂ G w := han G ((hF l').1.const_mul _)
    have hPeq (w : Fin n → ℂ) : bh8_potential n Λ B 0 (w + l') =
        bh8_potential n Λ B 0 w + 2 * (G w).re := by
      change Real.log (∑ j, Complex.normSq (S (w + l') j)) =
        Real.log (∑ j, Complex.normSq (S w j)) + 2 * (G w).re
      rw [hSa l' w, bh8_chern_log_normSq_smul _ (hSne w) _ (ha0 l' w), (hF l').2 w,
        bh8_chern_log_normSq_exp]
      exact add_comm _ _
    have hpt (t : Fin 1 → ℝ) :
        -(1 / (4 * Real.pi)) * fderiv ℝ (bh8_potential n Λ B 0) (z + l' + t 0 • u)
            (Complex.I • u) -
          -(1 / (4 * Real.pi)) * fderiv ℝ (bh8_potential n Λ B 0) (z + t 0 • u)
            (Complex.I • u) =
        (fderiv ℂ G (z + t 0 • u) u).im / (2 * Real.pi) := by
      rw [add_right_comm z]
      exact bh8_chern_connection_gauge (bh8_potential n Λ B 0) (bh8_potential n Λ B 0) G l'
        (z + t 0 • u) u
        ((bh8_chern_potential_contDiffAt n Λ B 0 _ (Set.mem_univ _)).differentiableAt
          (by norm_num))
        (hG _) (Filter.Eventually.of_forall hPeq)
    have him (w : Fin n → ℂ) : (G w).im = 2 * Real.pi * (dc1_factorLog a l' w).re := by
      simp only [G, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [← MeasureTheory.integral_sub
        (bh8_chern_connection_edge_integrable n Λ B 0 (z + l') u u fun _ _ ↦ Set.mem_univ _)
        (bh8_chern_connection_edge_integrable n Λ B 0 z u u fun _ _ ↦ Set.mem_univ _),
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ hpt t,
      bh8_chern_phase_edge G z u fun t _ ↦ hG _, him, him]
    field_simp
  have hGr := bh8_chern_surfacePeriod_in_chart n Λ B 0 0 (l : Fin n → ℂ) (m : Fin n → ℂ)
    fun _ _ ↦ Set.mem_univ _
  dsimp only at hGr
  have htop : (∫ t in Set.Icc (0 : Fin 1 → ℝ) 1, -(1 / (4 * Real.pi)) *
        fderiv ℝ (bh8_potential n Λ B 0) (0 + t 0 • (l : Fin n → ℂ) + m)
          (Complex.I • (l : Fin n → ℂ))) =
      ∫ t in Set.Icc (0 : Fin 1 → ℝ) 1, -(1 / (4 * Real.pi)) *
        fderiv ℝ (bh8_potential n Λ B 0) (0 + (m : Fin n → ℂ) + t 0 • (l : Fin n → ℂ))
          (Complex.I • (l : Fin n → ℂ)) := by
    congr 1
    funext t
    rw [add_right_comm]
  have hre := congrArg Complex.re hlog
  rw [Complex.intCast_re] at hre
  rw [hcurv, hGr, htop, hedge 0 l m, hedge 0 m l, ← hre]
  simp only [logForm, Complex.sub_re, Complex.add_re]
  ring

theorem isRiemannForm_of_positive_typeOneOne_aux (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : ∀ l, Q l l = 0)
    (B : b5_V Λ F →ₗ[ℝ] b5_V Λ F →ₗ[ℝ] ℝ)
    (hB : ∀ l m, B (b5_lattice Λ F l) (b5_lattice Λ F m) = Q l m)
    (hB11 : IsTypeOneOne (fun v w ↦ B v w)) (hBpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) :
    b2_IsRiemannForm Λ F Q := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : b5_V Λ F → ℂ ⊗[ℤ] Λ,
      ∀ v, R v = b2_conj Λ (b5_lift Λ F hF v) + b5_lift Λ F hF v := ⟨_, fun _ ↦ rfl⟩
  have hRadd (v w : b5_V Λ F) : R (v + w) = R v + R w := by
    simp only [hR, map_add]
    abel
  have hRsmul (t : ℝ) (v : b5_V Λ F) : R (t • v) = (t : ℂ) • R v := by
    simp only [hR]
    rw [← Complex.coe_smul, map_smul, b2a_conj_smul, Complex.conj_ofReal, smul_add]
  have hRlat (l : Λ) : R (b5_lattice Λ F l) = (1 : ℂ) ⊗ₜ[ℤ] l :=
    (hR _).trans (b5_lift_lattice_decomposition Λ F hF l).symm
  obtain ⟨c, hc⟩ := b2_latticeMap_basis (Module.Free.chooseBasis ℤ Λ) F hF
  let d : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℝ (b5_V Λ F) :=
    c.map ((b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ F)).restrictScalars ℝ)
  have hd (i : Module.Free.ChooseBasisIndex ℤ Λ) :
      d i = b5_lattice Λ F (Module.Free.chooseBasis ℤ Λ i) := by
    simp only [d, Module.Basis.map_apply, LinearEquiv.restrictScalars_apply, hc]
    rfl
  let L₁ : b5_V Λ F →ₗ[ℝ] b5_V Λ F →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun v w ↦ Q.baseChange ℂ (R v) (R w))
      (fun v v' w ↦ by rw [hRadd, map_add, LinearMap.add_apply])
      (fun t v w ↦ by
        rw [hRsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.real_smul])
      (fun v w w' ↦ by rw [hRadd, map_add])
      (fun t v w ↦ by rw [hRsmul, map_smul, smul_eq_mul, Complex.real_smul])
  let L₂ : b5_V Λ F →ₗ[ℝ] b5_V Λ F →ₗ[ℝ] ℂ := B.compr₂ Complex.ofRealCLM.toLinearMap
  have hL : L₁ = L₂ := LinearMap.ext_basis d d fun i j ↦ by
    change Q.baseChange ℂ (R (d i)) (R (d j)) = ((B (d i) (d j) : ℝ) : ℂ)
    rw [hd, hd, hRlat, hRlat, hB, LinearMap.BilinForm.baseChange_tmul, mul_one, zsmul_eq_mul,
      mul_one]
    norm_cast
  have hK (v w : b5_V Λ F) : Q.baseChange ℂ (R v) (R w) = (B v w : ℂ) :=
    LinearMap.congr_fun₂ hL v w
  have hR1 (v : b5_V Λ F) :
      R v = (1 : ℂ) • b2_conj Λ (b5_lift Λ F hF v) + (1 : ℂ) • b5_lift Λ F hF v := by
    simp only [hR, one_smul]
  have hRI (v : b5_V Λ F) : R (Complex.I • v) =
      (-Complex.I) • b2_conj Λ (b5_lift Λ F hF v) + Complex.I • b5_lift Λ F hF v := by
    simp only [hR, map_smul, b2a_conj_smul, Complex.conj_I]
  have hexp (v w : b5_V Λ F) (p q r s : ℂ) :
      Q.baseChange ℂ (p • b2_conj Λ (b5_lift Λ F hF v) + q • b5_lift Λ F hF v)
          (r • b2_conj Λ (b5_lift Λ F hF w) + s • b5_lift Λ F hF w) =
        p * r * Q.baseChange ℂ (b2_conj Λ (b5_lift Λ F hF v)) (b2_conj Λ (b5_lift Λ F hF w)) +
        p * s * Q.baseChange ℂ (b2_conj Λ (b5_lift Λ F hF v)) (b5_lift Λ F hF w) +
        q * r * Q.baseChange ℂ (b5_lift Λ F hF v) (b2_conj Λ (b5_lift Λ F hF w)) +
        q * s * Q.baseChange ℂ (b5_lift Λ F hF v) (b5_lift Λ F hF w) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have htype (v w : b5_V Λ F) : B (Complex.I • v) w = -B v (Complex.I • w) := by
    have h : B (Complex.I • Complex.I • v) (Complex.I • w) = B (Complex.I • v) w :=
      hB11 (Complex.I • v) w
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h
    linarith
  have hiso (v w : b5_V Λ F) :
      Q.baseChange ℂ (b2_conj Λ (b5_lift Λ F hF v)) (b2_conj Λ (b5_lift Λ F hF w)) = 0 ∧
        Q.baseChange ℂ (b5_lift Λ F hF v) (b5_lift Λ F hF w) = 0 := by
    have E1 := hK v w
    have E2 := hK (Complex.I • v) (Complex.I • w)
    have E3 := hK v (Complex.I • w)
    have E4 := hK (Complex.I • v) w
    rw [hR1 v, hR1 w, hexp] at E1
    rw [hRI v, hRI w, hexp] at E2
    rw [hR1 v, hRI w, hexp] at E3
    rw [hRI v, hR1 w, hexp] at E4
    have hT1 : (B (Complex.I • v) (Complex.I • w) : ℂ) = B v w :=
      congrArg Complex.ofReal (hB11 v w)
    have hT2 : (B (Complex.I • v) w : ℂ) = -(B v (Complex.I • w) : ℂ) := by
      rw [htype v w, Complex.ofReal_neg]
    set a := Q.baseChange ℂ (b2_conj Λ (b5_lift Λ F hF v)) (b2_conj Λ (b5_lift Λ F hF w))
    set b := Q.baseChange ℂ (b2_conj Λ (b5_lift Λ F hF v)) (b5_lift Λ F hF w)
    set c := Q.baseChange ℂ (b5_lift Λ F hF v) (b2_conj Λ (b5_lift Λ F hF w))
    set d := Q.baseChange ℂ (b5_lift Λ F hF v) (b5_lift Λ F hF w)
    constructor
    · linear_combination
        (E1 - E2 - hT1 + Complex.I * E3 + Complex.I * E4 + Complex.I * hT2) / 4 -
          (-3 * a + b + c + d) / 4 * Complex.I_sq
    · linear_combination
        (E1 - E2 - hT1 - Complex.I * E3 - Complex.I * E4 - Complex.I * hT2) / 4 -
          (a + b + c - 3 * d) / 4 * Complex.I_sq
  have hsurj (x : ℂ ⊗[ℤ] Λ) (hx : x ∈ F) : ∃ v, b2_conj Λ (b5_lift Λ F hF v) = x := by
    have hcx : b2_conj Λ x ∈ b2_conjSubmodule Λ F := Submodule.subset_span ⟨x, hx, rfl⟩
    refine ⟨b2_coord _ ((F.quotientEquivOfIsCompl (b2_conjSubmodule Λ F) hF).symm ⟨_, hcx⟩), ?_⟩
    have hl : b5_lift Λ F hF (b2_coord _
        ((F.quotientEquivOfIsCompl (b2_conjSubmodule Λ F) hF).symm ⟨_, hcx⟩)) = b2_conj Λ x := by
      simp only [b5_lift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply, Submodule.subtype_apply]
    rw [hl, b2a_conj_conj]
  refine ⟨hQ, fun x hx y hy ↦ ?_, fun x hx hx0 ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj x hx
    obtain ⟨w, rfl⟩ := hsurj y hy
    exact (hiso v w).1
  · obtain ⟨v, rfl⟩ := hsurj x hx
    have hv : v ≠ 0 := by
      rintro rfl
      exact hx0 (by rw [map_zero, map_zero])
    rw [b2a_conj_conj]
    obtain ⟨ha, hd0⟩ := hiso v v
    have E3 := hK v (Complex.I • v)
    rw [hR1 v, hRI v, hexp, ha, hd0] at E3
    have hc := b2a_baseChange_antisymm Q hQ (b5_lift Λ F hF v) (b2_conj Λ (b5_lift Λ F hF v))
    have hre : Complex.I * Q.baseChange ℂ (b2_conj Λ (b5_lift Λ F hF v)) (b5_lift Λ F hF v) =
        ((B v (Complex.I • v) / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination E3 / 2 + Complex.I / 2 * hc
    rw [hre, Complex.ofReal_re]
    exact half_pos (hBpos v hv)

theorem exists_log_b5_factor_aux (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    ∃ f : Λ → b5_V Λ F → ℂ, (∀ l, Continuous (f l)) ∧
      (∀ l z, b5_factor Λ F hF Q l z = Complex.exp (2 * Real.pi * Complex.I * f l z)) ∧
      ∀ l m, f m (b5_lattice Λ F l) + f l 0 - f l (b5_lattice Λ F m) - f m 0 = -(Q l m : ℂ) := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hH0 (x : b5_V Λ F) : b5_H Λ F hF Q x 0 = 0 := by
    simp only [b5_H, map_zero, LinearMap.zero_apply, mul_zero]
  have hd (l : Λ) : Differentiable ℂ (fun z ↦ b5_H Λ F hF Q (b5_lattice Λ F l) z) := by
    let φ : b5_V Λ F →ₗ[ℂ] ℂ :=
      { toFun := fun z ↦ b5_H Λ F hF Q (b5_lattice Λ F l) z
        map_add' := fun z w ↦ b5_H_add_right Λ F hF Q _ z w
        map_smul' := by
          intro c z
          simp only [b5_H, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    exact (LinearMap.toContinuousLinearMap φ).differentiable
  refine ⟨fun l z ↦ (Real.pi * b5_H Λ F hF Q (b5_lattice Λ F l) z +
      (Real.pi / 2) * b5_H Λ F hF Q (b5_lattice Λ F l) (b5_lattice Λ F l) +
      Real.pi * (b5_refinement Λ Q l : ℂ) * Complex.I) / (2 * Real.pi * Complex.I),
    fun l ↦ ?_, fun l z ↦ ?_, fun l m ↦ ?_⟩
  · have hcl := (hd l).continuous
    fun_prop
  · have hc : 2 * Real.pi * Complex.I * ((Real.pi * b5_H Λ F hF Q (b5_lattice Λ F l) z +
        (Real.pi / 2) * b5_H Λ F hF Q (b5_lattice Λ F l) (b5_lattice Λ F l) +
        Real.pi * (b5_refinement Λ Q l : ℂ) * Complex.I) / (2 * Real.pi * Complex.I)) =
        Real.pi * b5_H Λ F hF Q (b5_lattice Λ F l) z +
          (Real.pi / 2) * b5_H Λ F hF Q (b5_lattice Λ F l) (b5_lattice Λ F l) +
          Real.pi * (b5_refinement Λ Q l : ℂ) * Complex.I := by
      field_simp
    rw [hc]
    unfold b5_factor b5_chi
    rw [Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · beta_reduce
    rw [hH0, hH0, ← b5_hermitian Λ F hF Q hQ (b5_lattice Λ F m) (b5_lattice Λ F l)]
    have him := b5_imaginary_lattice Λ F hF Q hQ l m
    generalize b5_H Λ F hF Q (b5_lattice Λ F l) (b5_lattice Λ F m) = u at him ⊢
    have hQc : ((Q l m : ℤ) : ℂ) = ((u.im : ℝ) : ℂ) := by
      rw [him]
      push_cast
      rfl
    have hs : star u = u - 2 * Complex.I * (u.im : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [hQc, hs]
    field_simp
    ring

theorem exists_character_coboundary_of_logForm_eq_zero_aux (Λ : Type*) [AddCommGroup Λ]
    [Module.Finite ℤ Λ] [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (e : Λ → b5_V Λ F → ℂ) (he : ∀ l, Differentiable ℂ (e l))
    (hcoc : ∀ l m z, e (l + m) z = e l (z + b5_lattice Λ F m) * e m z)
    (f : Λ → b5_V Λ F → ℂ) (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l))
    (hzero : ∀ l m, f m (b5_lattice Λ F l) + f l 0 - f l (b5_lattice Λ F m) - f m 0 = 0) :
    ∃ (c : AddChar Λ ℂ) (g : b5_V Λ F → ℂ), Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, e l z * g (z + b5_lattice Λ F l) / g z = c l := by
  classical
  obtain ⟨d, hd⟩ := b5_lattice_real_basis Λ F hF
  let L : Submodule ℤ (b5_V Λ F) := Submodule.span ℤ (Set.range d)
  have hmem (l : Λ) : b5_lattice Λ F l ∈ L := by
    show b5_lattice Λ F l ∈ Submodule.span ℤ (Set.range d)
    rw [hd]
    exact LinearMap.mem_range_self _ l
  let φ : Λ →ₗ[ℤ] L := (b5_lattice Λ F).codRestrict L hmem
  have hinj := b52_lattice_injective Λ F hF
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), fun q ↦ ?_⟩
    have hq : (q : b5_V Λ F) ∈ (b5_lattice Λ F).range := by
      rw [← hd]
      exact q.2
    obtain ⟨l, hl⟩ := hq
    exact ⟨l, Subtype.ext hl⟩
  let ψ : Λ ≃ₗ[ℤ] L := LinearEquiv.ofBijective φ hbij
  have hψ (l : Λ) : ((ψ l : L) : b5_V Λ F) = b5_lattice Λ F l := rfl
  have hψs (q : L) : b5_lattice Λ F (ψ.symm q) = q := by
    rw [← hψ, LinearEquiv.apply_symm_apply]
  let a : L → b5_V Λ F → ℂ := fun q z ↦ e (ψ.symm q) z
  let F' : L → b5_V Λ F → ℂ := fun q z ↦ f (ψ.symm q) z
  have hcoca : ∀ (q q' : L) v, a (q + q') v = a q (v + q') * a q' v := by
    intro q q' v
    simp only [a, map_add]
    rw [hcoc, hψs]
  have hfd (l : Λ) : Differentiable ℂ (f l) := dca_log_differentiable (he l) (hlog l) (hf l)
  obtain ⟨h, lin, b, hh, hrel⟩ :=
    dc1_linearization L a F' hcoca (fun q v ↦ hlog _ v) (fun q ↦ hfd _)
  have hf' (l : Λ) (z : b5_V Λ F) :
      f l z = lin (ψ l) z + b (ψ l) - h (z + b5_lattice Λ F l) + h z := by
    have hr := hrel (ψ l) z
    simp only [F', LinearEquiv.symm_apply_apply] at hr
    rw [hψ] at hr
    linear_combination hr
  have hsym (l m : Λ) : lin (ψ m) (b5_lattice Λ F l) = lin (ψ l) (b5_lattice Λ F m) := by
    have hz := hzero l m
    rw [hf', hf', hf', hf'] at hz
    simp only [zero_add, map_zero] at hz
    have hc : h (b5_lattice Λ F l + b5_lattice Λ F m) = h (b5_lattice Λ F m + b5_lattice Λ F l) :=
      by rw [add_comm]
    linear_combination hz + hc
  have hsymL (q q' : L) : lin q (q' : b5_V Λ F) = lin q' (q : b5_V Λ F) := by
    have hs := hsym (ψ.symm q') (ψ.symm q)
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hψs, hψs] at hs
  let bL := Module.Free.chooseBasis ℤ L
  let bR : Module.Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ (b5_V Λ F) := bL.ofZLatticeBasis ℝ L
  have hbR (i : Module.Free.ChooseBasisIndex ℤ L) : bR i = bL i :=
    Module.Basis.ofZLatticeBasis_apply ℝ L bL i
  let T : b5_V Λ F →ₗ[ℝ] b5_V Λ F →ₗ[ℝ] ℂ := bR.constr ℝ fun i ↦ (lin (bL i)).restrictScalars ℝ
  have hT (i : Module.Free.ChooseBasisIndex ℤ L) (v : b5_V Λ F) :
      T (bL i : b5_V Λ F) v = lin (bL i) v := by
    rw [← hbR]
    simp [T]
  have hTL (v : b5_V Λ F) (q : L) : T q v = lin q v := by
    let f₁ : L →+ ℂ := AddMonoidHom.mk' (fun q ↦ T q v) (fun q q' ↦ by
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
    let f₂ : L →+ ℂ := AddMonoidHom.mk' (fun q ↦ lin q v) (fun q q' ↦ by
      simp only [map_add, LinearMap.add_apply])
    have hf : f₁.toIntLinearMap = f₂.toIntLinearMap := bL.ext fun i ↦ hT i v
    exact LinearMap.congr_fun hf q
  have hsymT (v w : b5_V Λ F) : T v w = T w v := by
    have hTT : T = T.flip := LinearMap.ext_basis bR bR fun i j ↦ by
      rw [LinearMap.flip_apply, hbR, hbR, hTL, hTL, hsymL]
    exact LinearMap.congr_fun₂ hTT v w
  have hTc (c : ℂ) (v w : b5_V Λ F) : T w (c • v) = c * T w v := by
    have hTT : T.flip (c • v) = (LinearMap.mulLeft ℝ c).comp (T.flip v) := bR.ext fun i ↦ by
      simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hbR, hTL,
        map_smul, smul_eq_mul]
    exact LinearMap.congr_fun hTT w
  let S : b5_V Λ F →ₗ[ℂ] b5_V Λ F →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun v w ↦ T v w)
      (fun v v' w ↦ by rw [map_add, LinearMap.add_apply])
      (fun c v w ↦ by rw [hsymT, hTc, hsymT, smul_eq_mul])
      (fun v w w' ↦ by rw [map_add])
      (fun c v w ↦ by rw [hTc, smul_eq_mul])
  let Sc : b5_V Λ F →L[ℂ] b5_V Λ F →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (b5_V Λ F →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ S)
  have hq : Differentiable ℂ (fun z ↦ T z z) :=
    Sc.differentiable.clm_apply differentiable_id
  let G : b5_V Λ F → ℂ := fun z ↦ Complex.exp (2 * Real.pi * Complex.I * (h z - T z z / 2))
  have hq2 : Differentiable ℂ (fun z ↦ T z z / 2) := by
    simpa only [div_eq_mul_inv] using hq.mul_const ((2 : ℂ)⁻¹)
  have hG : Differentiable ℂ G := ((hh.sub hq2).const_mul _).cexp
  have hG0 (z : b5_V Λ F) : G z ≠ 0 := Complex.exp_ne_zero _
  let c0 : Λ → ℂ := fun l ↦ Complex.exp (2 * Real.pi * Complex.I *
    (b (ψ l) - T (b5_lattice Λ F l) (b5_lattice Λ F l) / 2))
  have hmain (l : Λ) (z : b5_V Λ F) : e l z * G (z + b5_lattice Λ F l) / G z = c0 l := by
    rw [div_eq_iff (hG0 z), hlog, hf' l z]
    simp only [G, c0]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hq2 : T (z + b5_lattice Λ F l) (z + b5_lattice Λ F l) =
        T z z + 2 * T (b5_lattice Λ F l) z + T (b5_lattice Λ F l) (b5_lattice Λ F l) := by
      simp only [map_add, LinearMap.add_apply]
      rw [hsymT z (b5_lattice Λ F l)]
      ring
    have hlinT : lin (ψ l) z = T (b5_lattice Λ F l) z := (hTL z (ψ l)).symm
    rw [hq2, hlinT]
    ring
  have hc0add (l m : Λ) : c0 (l + m) = c0 l * c0 m := by
    have h1 := hmain (l + m) 0
    have h2 := hmain l (0 + b5_lattice Λ F m)
    have h3 := hmain m 0
    rw [hcoc, map_add] at h1
    have hGa : G (0 + (b5_lattice Λ F l + b5_lattice Λ F m)) =
        G (0 + b5_lattice Λ F m + b5_lattice Λ F l) := congrArg G (by abel)
    rw [hGa] at h1
    rw [← h1, ← h2, ← h3]
    have := hG0 0
    have := hG0 (0 + b5_lattice Λ F m)
    field_simp
  have hc00 : c0 0 = 1 := by
    have h0 := hc0add 0 0
    rw [add_zero] at h0
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h0.symm.trans (mul_one _).symm)
  exact ⟨⟨c0, hc00, hc0add⟩, G, hG, hG0, hmain⟩

theorem MarkedUniformization.exists_riemannForm_normalForm_aux (u : MarkedUniformization X)
    (a : u.lattice → (Fin u.dim → ℂ) → ℂ) (ha : ∀ l, Differentiable ℂ (a l))
    (ha0 : ∀ l z, a l z ≠ 0) (hcoc : ∀ (l m : u.lattice) z, a (l + m) z = a l (z + m) * a m z)
    (E : u.lattice →+ u.lattice →+ ℤ) (B : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ)
    (hB : ∀ l m : u.lattice, B l m = E l m) (hB11 : IsTypeOneOne (fun v w ↦ B v w))
    (hBpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v))
    (hchern : ∀ l m : u.lattice, chernForm (dc1_factorLog a) l m = -E l m) :
    ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (c : AddChar (Fin u.rank → ℤ) ℂ)
      (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ),
      b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, a (u.latticePoint l) z * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z =
        c l * b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z := by
  have hlp (l : Fin u.rank → ℤ) :
      ((u.latticePoint l : u.lattice) : Fin u.dim → ℂ) =
        b5_lattice (Fin u.rank → ℤ) u.filtration l := rfl
  have hlpadd (l m : Fin u.rank → ℤ) :
      u.latticePoint (l + m) = u.latticePoint l + u.latticePoint m :=
    Subtype.ext (map_add (b5_lattice (Fin u.rank → ℤ) u.filtration) l m)
  have hlpsmul (c : ℤ) (l : Fin u.rank → ℤ) : u.latticePoint (c • l) = c • u.latticePoint l :=
    Subtype.ext (map_zsmul (b5_lattice (Fin u.rank → ℤ) u.filtration) c l)
  let Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ) :=
    LinearMap.mk₂ ℤ (fun l m ↦ E (u.latticePoint l) (u.latticePoint m))
      (fun l₁ l₂ m ↦ by simp only [hlpadd, map_add, AddMonoidHom.add_apply])
      (fun c l m ↦ by simp only [hlpsmul, map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul])
      (fun l m₁ m₂ ↦ by simp only [hlpadd, map_add])
      (fun c l m ↦ by simp only [hlpsmul, map_zsmul, smul_eq_mul])
  have hQapp (l m : Fin u.rank → ℤ) : Q l m = E (u.latticePoint l) (u.latticePoint m) := rfl
  have hE0 (l : u.lattice) : E l l = 0 := by
    have h := hchern l l
    have h0 : logForm (dc1_factorLog a) 0 l l = 0 := by
      simp only [logForm]
      ring
    rw [chernForm, h0, Complex.zero_re, round_zero] at h
    omega
  have hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q :=
    isRiemannForm_of_positive_typeOneOne_aux (Fin u.rank → ℤ) u.filtration u.weightOne Q
      (fun l ↦ hE0 (u.latticePoint l)) B
      (fun l m ↦ hB (u.latticePoint l) (u.latticePoint m)) hB11 hBpos
  obtain ⟨fb, hfbc, hfb, hfbQ⟩ := exists_log_b5_factor_aux (Fin u.rank → ℤ) u.filtration
    u.weightOne Q hQ
  have hb0 (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z ≠ 0 := by
    rw [hfb l z]
    exact Complex.exp_ne_zero _
  have hF := dc1_factorLog_spec u.lattice a ha ha0
  let e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun l z ↦
    a (u.latticePoint l) z / b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z
  let f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun l z ↦
    dc1_factorLog a (u.latticePoint l) z - fb l z
  have hcocE (l m : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      e (l + m) z = e l (z + (b5_lattice (Fin u.rank → ℤ) u.filtration) m) * e m z := by
    change a (u.latticePoint (l + m)) z /
        b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q (l + m) z =
      a (u.latticePoint l) (z + (b5_lattice (Fin u.rank → ℤ) u.filtration) m) /
          b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l
            (z + (b5_lattice (Fin u.rank → ℤ) u.filtration) m) *
        (a (u.latticePoint m) z / b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q m z)
    rw [hlpadd, hcoc, b5_factor_cocycle _ _ _ _ hQ]
    exact mul_div_mul_comm _ _ _ _
  have hlogE (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      e l z = Complex.exp (2 * Real.pi * Complex.I * f l z) := by
    change a (u.latticePoint l) z / b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z =
      Complex.exp (2 * Real.pi * Complex.I * (dc1_factorLog a (u.latticePoint l) z - fb l z))
    rw [(hF _).2 z, hfb l z, mul_sub, Complex.exp_sub]
  have hzero (l m : Fin u.rank → ℤ) :
      f m (b5_lattice (Fin u.rank → ℤ) u.filtration l) + f l 0 -
        f l (b5_lattice (Fin u.rank → ℤ) u.filtration m) - f m 0 = 0 := by
    have hL := spec_logForm_eq_chernForm a (dc1_factorLog a) hcoc (fun l z ↦ (hF l).2 z)
      (fun l ↦ (hF l).1.continuous) 0 (u.latticePoint l) (u.latticePoint m)
    simp only [logForm, hlp, zero_add] at hL
    have hch : ((chernForm (dc1_factorLog a) (u.latticePoint l) (u.latticePoint m) : ℤ) : ℂ) =
        -((E (u.latticePoint l) (u.latticePoint m) : ℤ) : ℂ) := by
      rw [hchern, Int.cast_neg]
    have hQc : ((Q l m : ℤ) : ℂ) = ((E (u.latticePoint l) (u.latticePoint m) : ℤ) : ℂ) := rfl
    change (dc1_factorLog a (u.latticePoint m) ((b5_lattice (Fin u.rank → ℤ) u.filtration) l) -
          fb m ((b5_lattice (Fin u.rank → ℤ) u.filtration) l)) +
        (dc1_factorLog a (u.latticePoint l) 0 - fb l 0) -
        (dc1_factorLog a (u.latticePoint l) ((b5_lattice (Fin u.rank → ℤ) u.filtration) m) -
          fb l ((b5_lattice (Fin u.rank → ℤ) u.filtration) m)) -
        (dc1_factorLog a (u.latticePoint m) 0 - fb m 0) = 0
    linear_combination hL - hfbQ l m + hch + hQc
  have he (l : Fin u.rank → ℤ) : Differentiable ℂ (e l) :=
    (ha (u.latticePoint l)).mul ((b5_factor_holomorphic _ _ _ _ hQ l).inv (hb0 l))
  obtain ⟨c, g, hg, hg0, hcg⟩ := exists_character_coboundary_of_logForm_eq_zero_aux
    (Fin u.rank → ℤ) u.filtration u.weightOne e he hcocE f hlogE
    (fun l ↦ (hF _).1.continuous.sub (hfbc l)) hzero
  refine ⟨Q, c, g, hQ, hg, hg0, fun l z ↦ ?_⟩
  rw [← hcg l z]
  change a (u.latticePoint l) z * g (z + (b5_lattice (Fin u.rank → ℤ) u.filtration) l) / g z =
    a (u.latticePoint l) z / b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z *
      g (z + (b5_lattice (Fin u.rank → ℤ) u.filtration) l) / g z *
        b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z
  have h1 := hb0 l z
  have h2 := hg0 z
  field_simp

theorem MarkedUniformization.exists_unitary_character_coboundary_aux (u : MarkedUniformization X)
    (c : AddChar (Fin u.rank → ℤ) ℂ) :
    ∃ (χ : AddChar (Fin u.rank → ℤ) ℂ) (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ),
      (∀ l, ‖χ l‖ = 1) ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, c l * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z = χ l := by
  have hc0 (l : Fin u.rank → ℤ) : c l ≠ 0 := left_ne_zero_of_mul_eq_one (b := c (-l)) (by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])
  let φ : (Fin u.rank → ℤ) →+ ℝ :=
    { toFun := fun l ↦ -Real.log ‖c l‖
      map_zero' := by
        change -Real.log ‖c 0‖ = 0
        rw [AddChar.map_zero_eq_one, norm_one, Real.log_one, neg_zero]
      map_add' := fun l m ↦ by
        change -Real.log ‖c (l + m)‖ = -Real.log ‖c l‖ + -Real.log ‖c m‖
        rw [AddChar.map_add_eq_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hc0 l))
          (norm_ne_zero_iff.mpr (hc0 m)), neg_add] }
  obtain ⟨bV, hbV⟩ := b2_latticeMap_basis (Pi.basisFun ℤ (Fin u.rank)) u.filtration u.weightOne
  obtain ⟨cV, hcV⟩ : ∃ cV : Module.Basis (Fin u.rank) ℝ (b5_V (Fin u.rank → ℤ) u.filtration),
      ∀ i, cV i = b5_lattice (Fin u.rank → ℤ) u.filtration (Pi.basisFun ℤ (Fin u.rank) i) :=
    ⟨bV.map ((b2_coord ((ℂ ⊗[ℤ] (Fin u.rank → ℤ)) ⧸ u.filtration)).restrictScalars ℝ),
      fun i ↦ by
        rw [Module.Basis.map_apply, hbV]
        rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℝ] ℝ,
      ∀ l, α (b5_lattice (Fin u.rank → ℤ) u.filtration l) = -Real.log ‖c l‖ := by
    refine ⟨cV.constr ℝ (fun j ↦ φ (Pi.basisFun ℤ (Fin u.rank) j)), fun l ↦ ?_⟩
    have hext : ((cV.constr ℝ (fun j ↦ φ (Pi.basisFun ℤ (Fin u.rank) j))).restrictScalars ℤ).comp
        (b5_lattice (Fin u.rank → ℤ) u.filtration) = φ.toIntLinearMap :=
      (Pi.basisFun ℤ (Fin u.rank)).ext fun i ↦ by
        change cV.constr ℝ (fun j ↦ φ (Pi.basisFun ℤ (Fin u.rank) j))
            (b5_lattice (Fin u.rank → ℤ) u.filtration (Pi.basisFun ℤ (Fin u.rank) i)) =
          φ (Pi.basisFun ℤ (Fin u.rank) i)
        rw [← hcV, Module.Basis.constr_basis]
    exact LinearMap.congr_fun hext l
  let μ : Module.Dual ℂ (b5_V (Fin u.rank → ℤ) u.filtration) := Module.Dual.extendRCLike α
  have hμre (v : b5_V (Fin u.rank → ℤ) u.filtration) : (μ v).re = α v :=
    Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) α v
  let χ : AddChar (Fin u.rank → ℤ) ℂ :=
    { toFun := fun l ↦ c l * Complex.exp (μ (b5_lattice (Fin u.rank → ℤ) u.filtration l))
      map_zero_eq_one' := by
        simp only [map_zero, Complex.exp_zero, AddChar.map_zero_eq_one, mul_one]
      map_add_eq_mul' := fun l m ↦ by
        change c (l + m) * Complex.exp (μ (b5_lattice (Fin u.rank → ℤ) u.filtration (l + m))) =
          c l * Complex.exp (μ (b5_lattice (Fin u.rank → ℤ) u.filtration l)) *
            (c m * Complex.exp (μ (b5_lattice (Fin u.rank → ℤ) u.filtration m)))
        rw [LinearMap.map_add (b5_lattice (Fin u.rank → ℤ) u.filtration), LinearMap.map_add μ,
          Complex.exp_add, AddChar.map_add_eq_mul]
        ring }
  have hμd : Differentiable ℂ (fun z ↦ μ z) := (LinearMap.toContinuousLinearMap μ).differentiable
  refine ⟨χ, fun z ↦ Complex.exp (μ z), fun l ↦ ?_, hμd.cexp, fun z ↦ Complex.exp_ne_zero _,
    fun l z ↦ ?_⟩
  · change ‖c l * Complex.exp (μ (b5_lattice (Fin u.rank → ℤ) u.filtration l))‖ = 1
    have hpos : 0 < ‖c l‖ := norm_pos_iff.mpr (hc0 l)
    rw [norm_mul, Complex.norm_exp, hμre, hα, Real.exp_neg, Real.exp_log hpos,
      mul_inv_cancel₀ hpos.ne']
  · change c l * Complex.exp (μ (z + b5_lattice (Fin u.rank → ℤ) u.filtration l)) /
        Complex.exp (μ z) = c l * Complex.exp (μ (b5_lattice (Fin u.rank → ℤ) u.filtration l))
    rw [LinearMap.map_add μ, Complex.exp_add, mul_div_assoc,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Multiplication by a nowhere-vanishing holomorphic `g` identifies the cocycle sections of `e`
with those of the twisted factor `e l z · g (z + λ_l) / g z`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (equivalent factors
of automorphy; citation not checked against the text). -/
private def cocycleTwistSectionsOn (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ) (hg : Differentiable ℂ g) (hg0 : ∀ z, g z ≠ 0)
    (U : Opens (ComplexPoint X)) :
    u.cocycleSectionsOn e U ≃ₗ[ℂ]
      u.cocycleSectionsOn
        (fun l z ↦ e l z * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z) U where
  toFun s := ⟨fun z ↦ g z.val * s.val z, by
      obtain ⟨G, hG, hEq⟩ := s.property.1
      exact ⟨fun z ↦ g z * G z, hg.differentiableOn.mul hG,
        fun z ↦ congrArg (g z.val * ·) (hEq z)⟩,
    fun l z ↦ by
      change g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) * s.val (u.shift l z) =
        e l z.val * g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z.val *
          (g z.val * s.val z)
      rw [s.property.2 l z, div_mul_eq_mul_div, eq_div_iff (hg0 _)]
      ring⟩
  invFun t := ⟨fun z ↦ (g z.val)⁻¹ * t.val z, by
      obtain ⟨G, hG, hEq⟩ := t.property.1
      exact ⟨fun z ↦ (g z)⁻¹ * G z, (hg.inv hg0).differentiableOn.mul hG,
        fun z ↦ congrArg ((g z.val)⁻¹ * ·) (hEq z)⟩,
    fun l z ↦ by
      change (g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l))⁻¹ * t.val (u.shift l z) =
        e l z.val * ((g z.val)⁻¹ * t.val z)
      rw [t.property.2 l z]
      change (g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l))⁻¹ *
          (e l z.val * g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z.val *
            t.val z) = e l z.val * ((g z.val)⁻¹ * t.val z)
      rw [div_eq_mul_inv]
      calc _ = (g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l))⁻¹ *
            g (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) *
              (e l z.val * ((g z.val)⁻¹ * t.val z)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (hg0 _), one_mul]⟩
  map_add' s t := Subtype.ext (funext fun z ↦ mul_add (g z.val) (s.val z) (t.val z))
  map_smul' c s := Subtype.ext (funext fun z ↦ mul_left_comm (g z.val) c (s.val z))
  left_inv s := Subtype.ext (funext fun z ↦ inv_mul_cancel_left₀ (hg0 z.val) (s.val z))
  right_inv t := Subtype.ext (funext fun z ↦ mul_inv_cancel_left₀ (hg0 z.val) (t.val z))

theorem HasCocycleCoordinates.nonempty_twist_aux (M : X.left.Modules) (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (h : HasCocycleCoordinates X M u e) (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hg : Differentiable ℂ g) (hg0 : ∀ z, g z ≠ 0) :
    Nonempty (HasCocycleCoordinates X M u
      (fun l z ↦ e l z * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z)) := by
  exact ⟨{
    sections := fun U ↦ (h.sections U).trans (cocycleTwistSectionsOn u e g hg hg0 U).toAddEquiv
    restrict := fun hi s z ↦ congrArg (g z.val * ·) (h.restrict hi s z)
    smul := fun U f s z ↦
      (congrArg (g z.val * ·) (h.smul U f s z)).trans (mul_left_comm _ _ _) }⟩

theorem exists_riemannCharacterFactor_of_closedImmersionBySections_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : X.left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h : Scheme.Modules.ClosedImmersionBySections L X.hom) (u : MarkedUniformization X) :
    ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ),
      b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates X L u Q χ 1) := by
  obtain ⟨N, 𝔓, h𝔓⟩ := h
  obtain ⟨A, i, hA⟩ := u.exists_sectionAtlas 𝔓
  obtain ⟨S, v, hS, hv, hv0, hSv⟩ := bh8_chern_global_lift u.dim u.lattice A
  obtain ⟨a, ha, ha0, hcoc, hSa⟩ := exists_atlasFactor_aux u.lattice A S hS v hv hv0 hSv
  obtain ⟨h0⟩ := u.hasCocycleCoordinates_of_sectionAtlas_aux hL 𝔓 A i hA S hS v hv hv0 hSv a hSa
  obtain ⟨E, B, -, hBE, hB11, hBpos, hEper⟩ := u.atlasRiemannForm_pos_aux A
  have hchern : ∀ l m : u.lattice, chernForm (dc1_factorLog a) l m = -E l m := fun l m ↦ by
    have h1 := chernForm_atlasFactor_aux u.lattice A S hS v hv hv0 hSv a ha ha0 hSa l m
    rw [← hEper l m] at h1
    exact_mod_cast h1
  obtain ⟨Q, c, g₁, hQ, hg₁, hg₁0, hnorm⟩ :=
    u.exists_riemannForm_normalForm_aux a ha ha0 hcoc E B hBE hB11 hBpos hchern
  obtain ⟨χ, g₂, hχ, hg₂, hg₂0, hchar⟩ := u.exists_unitary_character_coboundary_aux c
  obtain ⟨h1⟩ := HasCocycleCoordinates.nonempty_twist_aux L u _ h0 g₁ hg₁ hg₁0
  obtain ⟨h2⟩ := HasCocycleCoordinates.nonempty_twist_aux L u _ h1 g₂ hg₂ hg₂0
  have he : (fun (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) ↦
      a (u.latticePoint l) z * g₁ (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g₁ z *
        g₂ (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g₂ z) =
      u.characterFactor Q χ 1 := by
    funext l z
    simp only [MarkedUniformization.characterFactor, one_nsmul, pow_one]
    rw [hnorm l z, ← hchar l z]
    ring
  exact ⟨Q, χ, hQ, hχ,
    ⟨(HasCharacterFactorCoordinates.equivCocycle L u Q χ 1).symm
      (cast (congrArg (HasCocycleCoordinates X L u) he) h2)⟩⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.atlasRiemannForm_pos_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_atlasFactor_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.hasCocycleCoordinates_of_sectionAtlas_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.chernForm_atlasFactor_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.exists_unitary_character_coboundary_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.HasCocycleCoordinates.nonempty_twist_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.isRiemannForm_of_positive_typeOneOne_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_log_b5_factor_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_character_coboundary_of_logForm_eq_zero_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.exists_riemannForm_normalForm_aux
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_riemannCharacterFactor_of_closedImmersionBySections_aux
