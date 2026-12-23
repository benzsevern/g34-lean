module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedDiscriminant
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodLattice

@[expose] public section

/-! Quadratic bases of the rational dual trace model in arbitrary finite rank. -/
noncomputable section
open scoped TensorProduct
open HodgeLean.Foundations.WeilHermitian HodgeLean.Foundations.HermitianForm
open HodgeLean.Foundations.AppellHumbert HodgeLean.RealDefs.Compare.Markman
namespace HodgeLean.Foundations.Program
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 400000 in
/-- The dual integral quadratic action on the trace lattice.
Source: Birkenhake–Lange, §9.6. -/
def weil_trace_dualAction := weil_lattice_dualAction (weil_period_Lattice ι)
  weil_period_omega.toAddMonoidHom
  (fun x => LinearMap.congr_fun weil_period_omega_square x)

variable (d : ι → ℤ)
variable (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
  (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
  (hE : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d))

set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
def weil_trace_dualVector (i : ι) : b2b_dual (weil_period_Lattice ι) :=
  b2b_flat (weil_period_Lattice ι) (weil_period_E d)
    ((1 : ℚ) ⊗ₜ[ℤ] Pi.basisFun ℤ (ι × Fin 2) (i, 0))

set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dualAction_vector (i : ι) :
    ((weil_trace_dualAction (ι := ι))).1 (weil_trace_dualVector d i) =
      -b2b_flat (weil_period_Lattice ι) (weil_period_E d)
        ((1 : ℚ) ⊗ₜ[ℤ] Pi.basisFun ℤ (ι × Fin 2) (i, 1)) := by
  apply LinearMap.ext
  intro x
  simp only [weil_trace_dualAction, weil_lattice_dualAction, weil_trace_dualVector, b60b_dualPrecomp,
    b2bpol_flat_apply, LinearMap.BilinForm.baseChange_tmul, one_mul,
    LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Int.smul_one_eq_cast]
  have homega : weil_period_omega (Pi.basisFun ℤ (ι × Fin 2) (i, 0)) =
      Pi.basisFun ℤ (ι × Fin 2) (i, 1) := by
    ext p
    rcases p with ⟨j, k⟩
    fin_cases k <;> simp [weil_period_omega, Pi.basisFun_apply, Pi.single_apply] <;>
      split_ifs <;> simp_all
  have hs := weil_period_E_omega d (Pi.basisFun ℤ (ι × Fin 2) (i, 0)) x
  rw [homega] at hs
  have hz : (weil_period_E d) (Pi.basisFun ℤ (ι × Fin 2) (i, 0)) (weil_period_omega x) =
      -(weil_period_E d) (Pi.basisFun ℤ (ι × Fin 2) (i, 1)) x := by linarith
  exact_mod_cast hz

include F hF hE in
set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dualVector_linearIndependent  :
    LinearIndependent (QuadraticAlgebra ℚ (-3) 0)
      (fun i ↦ (WithJ.equiv (weil_trace_dualAction (ι := ι))).symm (weil_trace_dualVector d i)) := by
  classical
  apply (linearIndependent_double_iff (weil_trace_dualAction (ι := ι)) (weil_trace_dualVector d)).1
  let br := (Pi.basisFun ℤ (ι × Fin 2)).baseChange ℚ
  let u : ι ⊕ ι → ℚ ⊗[ℤ] (weil_period_Lattice ι) := fun p ↦ match p with
    | Sum.inl i => br (i, 0)
    | Sum.inr i => -br (i, 1)
  have hlu : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    cases p with
    | inl i =>
      have h := congrArg (fun z ↦ br.repr z (i, 0)) hc
      simpa [u, br, Fintype.sum_sum_type, Pi.single_apply] using h
    | inr i =>
      have h := congrArg (fun z ↦ br.repr z (i, 1)) hc
      simpa [u, br, Fintype.sum_sum_type, Pi.single_apply] using h
  have hflat : Function.Injective (b2b_flat (weil_period_Lattice ι) (weil_period_E d)) := by
    apply (b2bpol_flat_bijective (weil_period_Lattice ι) (weil_period_E d) _).1
    intro x hx
    exact b2_riemannForm_nondegenerate F (weil_period_E d) hF
      hE x hx
  have hm := hlu.map' (b2b_flat (weil_period_Lattice ι) (weil_period_E d)) (LinearMap.ker_eq_bot.mpr hflat)
  rw [show Sum.elim (weil_trace_dualVector d) (fun i ↦ ((weil_trace_dualAction (ι := ι))).1 (weil_trace_dualVector d i)) =
      (b2b_flat (weil_period_Lattice ι) (weil_period_E d)) ∘ u by
    funext p
    cases p with
    | inl i => simp [u, br, weil_trace_dualVector]
    | inr i => simpa [u, br] using weil_trace_dualAction_vector d i]
  exact hm

set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dual_finrank :
    Module.finrank (QuadraticAlgebra ℚ (-3) 0)
      (WithJ (b2b_dual (weil_period_Lattice ι)) (weil_trace_dualAction (ι := ι))) = Fintype.card ι := by
  have h := finrank_withJ (weil_trace_dualAction (ι := ι))
  rw [← (b60b_addHomLinearEquiv (weil_period_Lattice ι)).finrank_eq,
    Module.finrank_eq_card_basis (latticeDualBasisQ (Λ := (weil_period_Lattice ι))),
    ← Module.finrank_eq_card_chooseBasisIndex, weil_period_lattice_rank] at h
  omega

set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
noncomputable def weil_trace_dualBasis  :
    Module.Basis (ι) (QuadraticAlgebra ℚ (-3) 0)
      (WithJ (b2b_dual (weil_period_Lattice ι)) (weil_trace_dualAction (ι := ι))) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i ↦ (WithJ.equiv (weil_trace_dualAction (ι := ι))).symm (weil_trace_dualVector d i))
    (weil_trace_dualVector_linearIndependent d F hF hE) (by rw [weil_trace_dual_finrank])

set_option maxHeartbeats 400000 in
/-- Evaluating the quadratic basis recovers the specified rational dual vectors.
Source: the definition of `weil_trace_dualBasis` and `basisOfLinearIndependentOfCardEqFinrank'`. -/
@[simp] theorem weil_trace_dualBasis_equiv  (i : ι) :
    WithJ.equiv (weil_trace_dualAction (ι := ι)) (weil_trace_dualBasis d F hF hE i) = weil_trace_dualVector d i := by
  simp [weil_trace_dualBasis]

include F hF hE in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_flat_bijective  :
    Function.Bijective (b2b_flat (weil_period_Lattice ι) (weil_period_E d)) := by
  apply b2bpol_flat_bijective (weil_period_Lattice ι) (weil_period_E d)
  intro x hx
  exact b2_riemannForm_nondegenerate F (weil_period_E d) hF
    hE x hx

set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dualAction_flat (a : ℚ ⊗[ℤ] (weil_period_Lattice ι)) :
    ((weil_trace_dualAction (ι := ι))).1 (b2b_flat (weil_period_Lattice ι) (weil_period_E d) a) =
      -b2b_flat (weil_period_Lattice ι) (weil_period_E d)
        (weil_period_omega.baseChange ℚ a) := by
  apply LinearMap.ext
  intro x
  simp only [weil_trace_dualAction, weil_lattice_dualAction, b60b_dualPrecomp, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.neg_apply, b2bpol_flat_apply]
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.add_apply, neg_add]
  | tmul q y =>
    simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
      zsmul_eq_mul, Int.cast_id, mul_one, neg_smul]
    have hcast : ((-(weil_period_E d) y (weil_period_omega x) : ℤ) : ℚ) =
        -((weil_period_E d) y (weil_period_omega x) : ℚ) := by norm_num
    rw [weil_period_E_omega d]
    rw [hcast]
    have hto : weil_period_omega.toAddMonoidHom x = weil_period_omega x := rfl
    rw [hto]
    ring

include F hF hE in
set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dualForm_action_skew  (x y : b2b_dual (weil_period_Lattice ι)) :
    b2b_dualForm (weil_period_Lattice ι) (weil_period_E d) (((weil_trace_dualAction (ι := ι))).1 x) y =
      -b2b_dualForm (weil_period_Lattice ι) (weil_period_E d) x (((weil_trace_dualAction (ι := ι))).1 y) := by
  obtain ⟨a, rfl⟩ := (weil_trace_flat_bijective d F hF hE).2 x
  obtain ⟨b, rfl⟩ := (weil_trace_flat_bijective d F hF hE).2 y
  rw [weil_trace_dualAction_flat, weil_trace_dualAction_flat]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [b2bpol_dualForm_flat _ _ (weil_trace_flat_bijective d F hF hE),
    b2bpol_dualForm_flat _ _ (weil_trace_flat_bijective d F hF hE)]
  induction a using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc, neg_add]
  | tmul q a =>
    induction b using TensorProduct.inductionOn with
    | add b c hb hc => simp only [map_add, hb, hc, LinearMap.add_apply, neg_add]
    | tmul r b =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        zsmul_eq_mul, Int.cast_id, mul_one]
      have hcast : ((-(weil_period_E d) a (weil_period_omega b) : ℤ) : ℚ) =
          -((weil_period_E d) a (weil_period_omega b) : ℚ) := by norm_num
      rw [weil_period_E_omega d]
      rw [hcast]
      ring

include F hF hE in
set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dualForm_alt  :
    (b2b_dualForm (weil_period_Lattice ι) (weil_period_E d)).IsAlt := by
  intro x
  have hx := b2bpol_dualForm_skew (weil_period_Lattice ι) (weil_period_E d) (weil_period_E_alternating d)
    (weil_trace_flat_bijective d F hF hE) x x
  linarith

include F hF hE in
set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dualForm_nondegenerate  :
    (b2b_dualForm (weil_period_Lattice ι) (weil_period_E d)).Nondegenerate :=
  b2bpol_dualForm_nondegenerate (weil_period_Lattice ι) (weil_period_E d) (weil_period_E_alternating d) (weil_trace_flat_bijective d F hF hE)

set_option maxHeartbeats 400000 in
/-- The original trace lattice determines this quadratic dual basis comparison.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_weilHermitian_basis  (i j : ι) :
    weilHermitian (b2b_dualForm (weil_period_Lattice ι) (weil_period_E d)) (weil_trace_dualAction (ι := ι))
        (weil_trace_dualForm_action_skew d F hF hE) (weil_trace_dualBasis d F hF hE i) (weil_trace_dualBasis d F hF hE j) =
      if i = j then (-d i : ℚ) else 0 := by
  ext
  · simp only [re_weilHermitian, weil_trace_dualBasis_equiv, weil_trace_dualAction_vector,
      map_neg, LinearMap.neg_apply]
    simp only [weil_trace_dualVector]
    rw [b2bpol_dualForm_flat _ _ (weil_trace_flat_bijective d F hF hE)]
    simp [weil_period_E, Pi.basisFun_apply, Pi.single_apply]
    split_ifs <;> simp_all
  · simp only [im_weilHermitian, weil_trace_dualBasis_equiv]
    simp only [weil_trace_dualVector]
    rw [b2bpol_dualForm_flat _ _ (weil_trace_flat_bijective d F hF hE)]
    simp [weil_period_E, Pi.basisFun_apply, Pi.single_apply]


end HodgeLean.Foundations.Program
