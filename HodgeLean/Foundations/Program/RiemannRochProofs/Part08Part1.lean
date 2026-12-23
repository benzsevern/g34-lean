module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part07

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

section RiemannRochAnaMeromorphicDifferential
set_option backward.isDefEq.respectTransparency false
attribute [local instance] b3Forms_isManifold_real

/-- RiemannRochAna: a cutoff polar monomial is smooth away from its centre. -/
theorem RiemannRochAna_cutoff_principalPow_smooth [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ) (n : ℕ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x).source) (y : C) (hy : y ≠ x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (χ z : ℂ) / RiemannRochAna_coordinate hE x z ^ (n + 1)) y := by
  by_cases hys : y ∈ tsupport χ
  · have hc := RiemannRochAna_coordinate_analytic hE x y (hs hys)
    have hcr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (RiemannRochAna_coordinate hE x) y :=
      (b3A_contMDiffWithinAt_real hc).of_le (by simp)
    have hi := (((contDiffAt_inv (𝕜 := ℝ)
      (RiemannRochAna_coordinate_ne hE x y (hs hys) hy)).pow (n + 1)).contMDiffAt.comp y hcr)
    convert (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y hχ.contMDiffAt).mul hi using 1
    funext z
    simp [Function.comp_apply, div_eq_mul_inv, inv_pow]
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hys] with z hz
    simp only [show χ z = 0 from hz, Complex.ofReal_zero, zero_div]

/-- RiemannRochAna: the cutoff scalar representative of a collection of principal parts. -/
noncomputable def RiemannRochAna_principalScalar [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) : C → ℂ :=
  fun y ↦ ∑ i, ∑ n, c i n * ((RiemannRochAna_divisorCutoff hE D i y : ℂ) /
    RiemannRochAna_coordinate hE i.1 y ^ ((n : ℕ) + 1))

/-- RiemannRochAna: off the divisor support, the cutoff scalar has the prescribed obstruction form. -/
theorem RiemannRochAna_principalScalar_dbar [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (y : C) (hy : y ∉ D.support) (v : E) :
    b4c_dbar E C (RiemannRochAna_principalScalar hE D c) ⟨y, v⟩ =
      (RiemannRochAna_principalObstructionLinear hE D c).1 ⟨y, v⟩ := by
  classical
  have hne (i : D.support) : y ≠ i.1 := fun h ↦ hy (h ▸ i.2)
  have hq (i : D.support) (n : Fin (Int.toNat (D i.1))) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun z ↦ c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
          RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1))) y :=
    mdifferentiableAt_const.mul
      ((RiemannRochAna_cutoff_principalPow_smooth hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n
        (RiemannRochAna_divisorCutoff_spec hE D i).1
        (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1 y (hne i)).mdifferentiableAt (by simp))
  rw [show RiemannRochAna_principalScalar hE D c =
      ∑ i, fun z ↦ ∑ n, c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
        RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1)) by
    funext z
    simp only [RiemannRochAna_principalScalar, Finset.sum_apply]]
  have hob (q : TangentBundle (modelWithCornersSelf ℂ E) C) :
      (RiemannRochAna_principalObstructionLinear hE D c).1 q =
        ∑ i, ∑ n, c i n *
          RiemannRochAna_principalObstructionPow hE i.1
            (RiemannRochAna_divisorCutoff hE D i) n q := by
    change (∑ i, ∑ n, c i n •
      (⟨RiemannRochAna_principalObstructionPow hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n,
        RiemannRochAna_principalObstructionPow_mem hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n
          (RiemannRochAna_divisorCutoff_spec hE D i).1
          (RiemannRochAna_divisorCutoff_spec hE D i).2.1
          (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1⟩ : b4c_Smooth01 E C)).1 q = _
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hob]
  rw [RiemannRochAna_dbar_sum_at Finset.univ _ y]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show (fun z ↦ ∑ n, c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
        RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1))) =
      ∑ n, fun z ↦ c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
        RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1)) by
        funext z
        simp only [Finset.sum_apply]]
    rw [RiemannRochAna_dbar_sum_at Finset.univ _ y]
    · apply Finset.sum_congr rfl
      intro n _
      rw [show (fun z ↦ c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
          RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1))) =
        c i n • (fun z ↦ (RiemannRochAna_divisorCutoff hE D i z : ℂ) /
          RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1)) by rfl]
      rw [RiemannRochAna_dbar_smul_at (c i n) _ y
        ((RiemannRochAna_cutoff_principalPow_smooth hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n
          (RiemannRochAna_divisorCutoff_spec hE D i).1
          (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1 y (hne i)).mdifferentiableAt (by simp)) v,
        RiemannRochAna_principalObstructionPow_eq_dbar hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n
          (RiemannRochAna_divisorCutoff_spec hE D i).1
          (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1 y (hne i) v]
    · intro n _
      exact hq i n
  · intro i _
    rw [show (fun z ↦ ∑ n, c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
        RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1))) =
      ∑ n, fun z ↦ c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
        RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1)) by
        funext z
        simp only [Finset.sum_apply]]
    exact MDifferentiableAt.sum fun n _ ↦ hq i n

/-- RiemannRochAna: a higher principal-part obstruction vanishes near the centre
of a cutoff which is locally one. -/
theorem RiemannRochAna_principalObstructionPow_zero_germ
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ) (n : ℕ)
    (hχ : χ =ᶠ[𝓝 x] 1) :
    ∀ᶠ y in 𝓝 x, ∀ v : E,
      RiemannRochAna_principalObstructionPow hE x χ n ⟨y, v⟩ = 0 := by
  have hd := RiemannRochAna_dbar_eventually_zero (E := E)
    (hχ.mono fun y hy ↦ congrArg Complex.ofReal hy)
  filter_upwards [hd] with y hy v
  simp only [RiemannRochAna_principalObstructionPow, hy v, zero_div]

/-- RiemannRochAna: principal data have zero obstruction class exactly when
their assembled obstruction have a smooth potential. -/
theorem RiemannRochAna_principalClass_eq_zero_iff [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) :
    RiemannRochAna_principalClassLinear hE D c = 0 ↔
      ∃ u : b4c_SmoothFun E C,
        b4c_dbar E C u = (RiemannRochAna_principalObstructionLinear hE D c).1 := by
  change (Submodule.Quotient.mk
    (RiemannRochAna_principalObstructionLinear hE D c) :
      b4c_Dolbeault01 E C) = 0 ↔ _
  exact RiemannRochAna_class_eq_zero_iff hE _

/-- RiemannRochAna: a higher principal-part obstruction vanishes near every
point where its cutoff is locally constant. -/
theorem RiemannRochAna_principalObstructionPow_zero_germ_of_const
    (hE : Module.finrank ℂ E = 1) (x y : C) (χ : C → ℝ) (n : ℕ) (a : ℝ)
    (hχ : χ =ᶠ[𝓝 y] fun _ ↦ a) :
    ∀ᶠ z in 𝓝 y, ∀ v : E,
      RiemannRochAna_principalObstructionPow hE x χ n ⟨z, v⟩ = 0 := by
  have hd := RiemannRochAna_dbar_eventually_zero (E := E)
    (hχ.mono fun z hz ↦ congrArg Complex.ofReal hz)
  filter_upwards [hd] with z hz v
  simp only [RiemannRochAna_principalObstructionPow, hz v, zero_div]

/-- RiemannRochAna: evaluation of the assembled obstruction is the finite sum
of the coefficient-weighted polar obstructions. -/
theorem RiemannRochAna_principalObstructionLinear_apply [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D)
    (q : TangentBundle (modelWithCornersSelf ℂ E) C) :
    (RiemannRochAna_principalObstructionLinear hE D c).1 q =
      ∑ i, ∑ n, c i n *
        RiemannRochAna_principalObstructionPow hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n q := by
  change (∑ i, ∑ n, c i n •
    (⟨RiemannRochAna_principalObstructionPow hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n,
      RiemannRochAna_principalObstructionPow_mem hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n
        (RiemannRochAna_divisorCutoff_spec hE D i).1
        (RiemannRochAna_divisorCutoff_spec hE D i).2.1
        (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1⟩ : b4c_Smooth01 E C)).1 q = _
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- RiemannRochAna: a smooth potential for divisor principal data is analytic
at every point in the divisor support. -/
theorem RiemannRochAna_principalPotential_analytic [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (u : b4c_SmoothFun E C)
    (hu : b4c_dbar E C u =
      (RiemannRochAna_principalObstructionLinear hE D c).1)
    (i : D.support) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) i.1 := by
  classical
  have hh (j : D.support) (n : Fin (Int.toNat (D j.1))) :
      ∀ᶠ y in 𝓝 i.1, ∀ v : E,
        RiemannRochAna_principalObstructionPow hE j.1
          (RiemannRochAna_divisorCutoff hE D j) n ⟨y, v⟩ = 0 := by
    by_cases hji : j = i
    · subst j
      exact RiemannRochAna_principalObstructionPow_zero_germ hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n
        (RiemannRochAna_divisorCutoff_spec hE D i).2.1
    · exact RiemannRochAna_principalObstructionPow_zero_germ_of_const hE j.1 i.1
        (RiemannRochAna_divisorCutoff hE D j) n 0
        (notMem_tsupport_iff_eventuallyEq.mp
          ((RiemannRochAna_divisorCutoff_spec hE D j).2.2.2 i (Ne.symm hji)))
  apply RiemannRochAna_analyticAt_of_dbar_germ hE u i.1
  filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦
    (Filter.eventually_all_finset Finset.univ).mpr fun n _ ↦ hh j n] with y hy
  refine ⟨u.property.contMDiffAt, ?_⟩
  intro v
  rw [congrFun hu ⟨y, v⟩,
    RiemannRochAna_principalObstructionLinear_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro n _
  rw [hy j (Finset.mem_univ j) n (Finset.mem_univ n) v, mul_zero]

/-- RiemannRochAna: subtracting a potential from the cutoff scalar produces
the scalar representative with its obstruction removed. -/
noncomputable def RiemannRochAna_correctedPrincipal [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (u : C → ℂ) : C → ℂ :=
  fun y ↦ RiemannRochAna_principalScalar hE D c y - u y

/-- RiemannRochAna: the corrected scalar representative is analytic away from
the divisor support. -/
theorem RiemannRochAna_correctedPrincipal_analytic [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (u : b4c_SmoothFun E C)
    (hu : b4c_dbar E C u =
      (RiemannRochAna_principalObstructionLinear hE D c).1)
    (y : C) (hy : y ∉ D.support) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
      (RiemannRochAna_correctedPrincipal hE D c u) y := by
  classical
  have hn : (D.support : Set C)ᶜ ∈ 𝓝 y :=
    D.support.finite_toSet.isClosed.isOpen_compl.mem_nhds hy
  apply RiemannRochAna_analyticAt_of_dbar_germ hE _ y
  filter_upwards [hn] with z hz
  have hsc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (RiemannRochAna_principalScalar hE D c) z := by
    change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun z ↦
      ∑ i, ∑ n, c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
        RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1))) z
    apply ContMDiffAt.sum
    intro i _
    apply ContMDiffAt.sum
    intro n _
    exact contMDiffAt_const.mul
      ((RiemannRochAna_cutoff_principalPow_smooth hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n
        (RiemannRochAna_divisorCutoff_spec hE D i).1
        (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1 z
        (fun h ↦ hz (h ▸ i.2))))
  have hs := hsc.mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · exact hsc.sub u.property.contMDiffAt
  intro v
  rw [show RiemannRochAna_correctedPrincipal hE D c u =
      RiemannRochAna_principalScalar hE D c + (-1 : ℂ) • (u : C → ℂ) by
    funext x
    change RiemannRochAna_principalScalar hE D c x - (u : C → ℂ) x =
      RiemannRochAna_principalScalar hE D c x + (-1 : ℂ) * (u : C → ℂ) x
    ring]
  have hneg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
      ((-1 : ℂ) • (u : C → ℂ)) z := by
    change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
      (fun x ↦ (-1 : ℂ) * (u : C → ℂ) x) z
    exact mdifferentiableAt_const.mul (u.property.mdifferentiableAt (by simp))
  rw [RiemannRochAna_dbar_add_at _ _ z hs
      hneg v,
    RiemannRochAna_dbar_smul_at (-1) (u : C → ℂ) z
      (u.property.mdifferentiableAt (by simp)) v,
    RiemannRochAna_principalScalar_dbar hE D c z hz v,
    congrFun hu ⟨z, v⟩]
  ring

/-- RiemannRochAna: the polar polynomial encoded by principal data at one
divisor point. -/
noncomputable def RiemannRochAna_principalPartAt
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (i : D.support) : C → ℂ :=
  fun y ↦ ∑ n, c i n /
    RiemannRochAna_coordinate hE i.1 y ^ ((n : ℕ) + 1)

/-- RiemannRochAna: near a divisor point, the corrected representative is its
polar polynomial minus the analytic potential. -/
theorem RiemannRochAna_correctedPrincipal_germ [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (u : C → ℂ) (i : D.support) :
    RiemannRochAna_correctedPrincipal hE D c u =ᶠ[𝓝 i.1]
      fun y ↦ RiemannRochAna_principalPartAt hE D c i y - u y := by
  classical
  have hh (j : D.support) :
      RiemannRochAna_divisorCutoff hE D j =ᶠ[𝓝 i.1]
        fun _ ↦ if j = i then (1 : ℝ) else 0 := by
    by_cases hji : j = i
    · subst j
      filter_upwards [(RiemannRochAna_divisorCutoff_spec hE D i).2.1] with y hy
      have hy' : RiemannRochAna_divisorCutoff hE D i y = 1 := by simpa using hy
      simp [hy']
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        ((RiemannRochAna_divisorCutoff_spec hE D j).2.2.2 i (Ne.symm hji))] with y hy
      have hy' : RiemannRochAna_divisorCutoff hE D j y = 0 := by simpa using hy
      simpa only [hy', if_neg hji]
  filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr
    fun j _ ↦ hh j] with y hy
  simp only [RiemannRochAna_correctedPrincipal,
    RiemannRochAna_principalScalar, RiemannRochAna_principalPartAt]
  congr 1
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro n _
    simp [hy i (Finset.mem_univ i), div_eq_mul_inv]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro n _
    simp only [hy j (Finset.mem_univ j), if_neg hji, Complex.ofReal_zero,
      zero_div, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- RiemannRochAna: rank-nullity expresses the kernel dimension of the
principal-class map for an effective divisor. -/
theorem RiemannRochAna_principalClass_kernel_finrank [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    (Module.finrank ℂ
        (LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) : ℤ) =
      b4c_deg D - Module.finrank ℂ
        (LinearMap.range (RiemannRochAna_principalClassLinear hE D)) := by
  have hr := (RiemannRochAna_principalClassLinear hE D).finrank_range_add_finrank_ker
  have hrZ := congrArg (fun n : ℕ ↦ (n : ℤ)) hr
  push_cast at hrZ
  rw [RiemannRochAna_principalData_finrank_effective D hD] at hrZ
  omega

/-- RiemannRochAna: the cokernel dimension of the principal-class map is the
genus minus the dimension of its range. -/
theorem RiemannRochAna_principalClass_cokernel_finrank [T2Space C]
    [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    (Module.finrank ℂ
        (b4c_Dolbeault01 E C ⧸
          LinearMap.range (RiemannRochAna_principalClassLinear hE D)) : ℤ) =
      Module.finrank ℂ (b3_HolForm E C) -
        Module.finrank ℂ
          (LinearMap.range (RiemannRochAna_principalClassLinear hE D)) := by
  letI := (b4c_dolbeault_finite_aux (E := E) (C := C) hE).1
  have hr := (LinearMap.range
    (RiemannRochAna_principalClassLinear hE D)).finrank_quotient_add_finrank
  have hrZ := congrArg (fun n : ℕ ↦ (n : ℤ)) hr
  push_cast at hrZ
  rw [(b4c_dolbeault_finite_aux (E := E) (C := C) hE).2] at hrZ
  omega

/-- RiemannRochAna: the index of the principal-class map for an effective
divisor equals its degree minus the genus. -/
theorem RiemannRochAna_principalClass_index [T2Space C]
    [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    (Module.finrank ℂ
        (LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) : ℤ) -
      Module.finrank ℂ
        (b4c_Dolbeault01 E C ⧸
          LinearMap.range (RiemannRochAna_principalClassLinear hE D)) =
      b4c_deg D - Module.finrank ℂ (b3_HolForm E C) := by
  rw [RiemannRochAna_principalClass_kernel_finrank hE D hD,
    RiemannRochAna_principalClass_cokernel_finrank hE D]
  ring

/-- RiemannRochAna: a fixed linear choice of smooth potential for every
conjugate differential in the range. -/
noncomputable def RiemannRochAna_dbarRangeLift :
    LinearMap.range (RiemannRochAna_dbarLinear (E := E) (C := C)) →ₗ[ℂ]
      b4c_SmoothFun E C :=
  Classical.choose
    ((RiemannRochAna_dbarLinear (E := E) (C := C)).rangeRestrict.exists_rightInverse_of_surjective
      (RiemannRochAna_dbarLinear (E := E) (C := C)).range_rangeRestrict)

/-- RiemannRochAna: the selected range potential differentiates to its input. -/
theorem RiemannRochAna_dbarRangeLift_spec
    (β : LinearMap.range (RiemannRochAna_dbarLinear (E := E) (C := C))) :
    RiemannRochAna_dbarLinear
        (RiemannRochAna_dbarRangeLift (E := E) (C := C) β) = β.1 := by
  have h := Classical.choose_spec
    ((RiemannRochAna_dbarLinear (E := E) (C := C)).rangeRestrict.exists_rightInverse_of_surjective
      (RiemannRochAna_dbarLinear (E := E) (C := C)).range_rangeRestrict)
  exact congrArg Subtype.val (LinearMap.congr_fun h β)

/-- RiemannRochAna: zero-class principal data, viewed in the range of the
Dolbeault operator. -/
noncomputable def RiemannRochAna_principalKernelToDbarRange [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    LinearMap.ker (RiemannRochAna_principalClassLinear hE D) →ₗ[ℂ]
      LinearMap.range (RiemannRochAna_dbarLinear (E := E) (C := C)) where
  toFun c := ⟨(RiemannRochAna_principalObstructionLinear hE D c.1).1, by
    obtain ⟨u, hu⟩ := (RiemannRochAna_principalClass_eq_zero_iff hE D c.1).mp c.2
    exact ⟨u, hu⟩⟩
  map_add' c d := by
    apply Subtype.ext
    change (RiemannRochAna_principalObstructionLinear hE D (c.1 + d.1)).1 =
      (RiemannRochAna_principalObstructionLinear hE D c.1).1 +
        (RiemannRochAna_principalObstructionLinear hE D d.1).1
    exact congrArg Subtype.val
      (map_add (RiemannRochAna_principalObstructionLinear hE D) c.1 d.1)
  map_smul' a c := by
    apply Subtype.ext
    change (RiemannRochAna_principalObstructionLinear hE D (a • c.1)).1 =
      a • (RiemannRochAna_principalObstructionLinear hE D c.1).1
    exact congrArg Subtype.val
      (map_smul (RiemannRochAna_principalObstructionLinear hE D) a c.1)

/-- RiemannRochAna: the linearly selected potential for zero-class principal
data has the assembled obstruction as its conjugate differential. -/
theorem RiemannRochAna_principalKernelPotential_spec [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) :
    b4c_dbar E C
      (RiemannRochAna_dbarRangeLift (E := E) (C := C)
        (RiemannRochAna_principalKernelToDbarRange hE D c)) =
      (RiemannRochAna_principalObstructionLinear hE D c.1).1 := by
  exact RiemannRochAna_dbarRangeLift_spec
    (RiemannRochAna_principalKernelToDbarRange hE D c)

/-- RiemannRochAna: cutoff principal scalars depend linearly on their polar
coefficients. -/
noncomputable def RiemannRochAna_principalScalarLinear [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    RiemannRochAna_PrincipalData D →ₗ[ℂ] C → ℂ where
  toFun c := RiemannRochAna_principalScalar hE D c
  map_add' c d := by
    funext y
    simp only [RiemannRochAna_principalScalar, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' a c := by
    funext y
    simp only [RiemannRochAna_principalScalar, Pi.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- RiemannRochAna: evaluation of the linear principal-scalar construction. -/
theorem RiemannRochAna_principalScalarLinear_apply [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) :
    RiemannRochAna_principalScalarLinear hE D c =
      RiemannRochAna_principalScalar hE D c := rfl

/-- RiemannRochAna: restriction of scalar functions to the complement of a
divisor support. -/
def RiemannRochAna_restrictLinear (D : C →₀ ℤ) :
    (C → ℂ) →ₗ[ℂ] ({x : C // x ∉ D.support} → ℂ) where
  toFun f x := f x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- RiemannRochAna: the corrected scalar restriction associated linearly to
zero-class principal data. -/
noncomputable def RiemannRochAna_principalKernelRestriction [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    LinearMap.ker (RiemannRochAna_principalClassLinear hE D) →ₗ[ℂ]
      ({x : C // x ∉ D.support} → ℂ) :=
  ((RiemannRochAna_restrictLinear D).comp
      ((RiemannRochAna_principalScalarLinear hE D).comp
        (LinearMap.ker (RiemannRochAna_principalClassLinear hE D)).subtype)) -
    ((RiemannRochAna_restrictLinear D).comp
      ((b4c_SmoothFun E C).subtype.comp
        ((RiemannRochAna_dbarRangeLift (E := E) (C := C)).comp
          (RiemannRochAna_principalKernelToDbarRange hE D))))

/-- RiemannRochAna: evaluation of the corrected restriction uses the selected
linear Dolbeault potential. -/
theorem RiemannRochAna_principalKernelRestriction_apply [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (x : {x : C // x ∉ D.support}) :
    RiemannRochAna_principalKernelRestriction hE D c x =
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c)) x.1 := by
  rfl

/-- RiemannRochAna: the centered coordinate composed with the centered inverse
chart is locally the identity. -/
theorem RiemannRochAna_coordinate_centered_symm_germ
    (hE : Module.finrank ℂ E = 1) (x : C) :
    (fun t : ℂ ↦ RiemannRochAna_coordinate hE x
      ((extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) =ᶠ[𝓝 0]
      id := by
  have ht : ∀ᶠ t in 𝓝 (0 : ℂ),
      extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t ∈
        (extChartAt 𝓘(ℂ, E) x).target := by
    apply (continuousAt_const.add
      (b4cov_lineEquiv hE).continuous.continuousAt).preimage_mem_nhds
    convert (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ, E)) x) using 1 <;> simp
  filter_upwards [ht] with t ht
  simp only [RiemannRochAna_coordinate, id_eq]
  rw [(extChartAt 𝓘(ℂ, E) x).right_inv ht]
  rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

/-- RiemannRochAna: the centered inverse chart is analytic at the origin. -/
theorem RiemannRochAna_centered_symm_analytic
    (hE : Module.finrank ℂ E = 1) (x : C) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (fun t : ℂ ↦ (extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)) 0 := by
  have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (extChartAt 𝓘(ℂ, E) x).symm (extChartAt 𝓘(ℂ, E) x x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (I := 𝓘(ℂ, E)) x).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
        (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))
  have hs' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE 0) := by
    simpa only [map_zero, add_zero] using hs
  exact hs'.comp 0 (contMDiffAt_const.add
    (b4cov_lineEquiv hE).contDiff.contMDiff.contMDiffAt)

/-- RiemannRochAna: a finite polar polynomial is meromorphic in its centered
surface coordinate. -/
theorem RiemannRochAna_principalPartAt_meromorphic
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (i : D.support) :
    MeromorphicAt (fun t : ℂ ↦ RiemannRochAna_principalPartAt hE D c i
      ((extChartAt 𝓘(ℂ, E) i.1).symm
        (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) 0 := by
  let g : ℂ → ℂ := fun t ↦ ∑ n, c i n / t ^ ((n : ℕ) + 1)
  have hg : MeromorphicAt g 0 := by
    rw [show g = ∑ n, fun t ↦ c i n / t ^ ((n : ℕ) + 1) by
      funext t
      simp only [g, Finset.sum_apply]]
    apply MeromorphicAt.sum
    intro n _
    exact analyticAt_const.meromorphicAt.div
      ((analyticAt_id (𝕜 := ℂ)).pow ((n : ℕ) + 1)).meromorphicAt
  apply (MeromorphicAt.meromorphicAt_congr ?_).mpr hg
  filter_upwards [(RiemannRochAna_coordinate_centered_symm_germ hE i.1).filter_mono
    nhdsWithin_le_nhds] with t ht
  simp only [RiemannRochAna_principalPartAt, g, ht, id_eq]

/-- RiemannRochAna: a corrected zero-class principal representative is
meromorphic in the centered chart at each divisor point. -/
theorem RiemannRochAna_correctedPrincipal_meromorphic_at_support [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (i : D.support) :
    MeromorphicAt (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c))
        ((extChartAt 𝓘(ℂ, E) i.1).symm
          (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) 0 := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  have hA := RiemannRochAna_centered_symm_analytic hE i.1
  have hA0 : A 0 = i.1 := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) i.1).left_inv (mem_extChartAt_source i.1)
  have hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) i.1 :=
    RiemannRochAna_principalPotential_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) i
  have huA : AnalyticAt ℂ (fun t ↦ (u : C → ℂ) (A t)) 0 := by
    have hA' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω A 0 := hA
    have hu' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) (A 0) := by
      rw [hA0]
      exact hu
    have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun t ↦ (u : C → ℂ) (A t)) 0 := by
      exact hu'.comp 0 hA'
    exact (contMDiffAt_iff_contDiffAt.mp hc).analyticAt
  have hm := (RiemannRochAna_principalPartAt_meromorphic hE D c.1 i).sub
    huA.meromorphicAt
  apply (MeromorphicAt.meromorphicAt_congr ?_).mpr hm
  have ht : Tendsto A (𝓝 0) (𝓝 i.1) := by
    have hA' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω A 0 := hA
    have ht' := hA'.continuousAt.tendsto
    rwa [hA0] at ht'
  exact ((RiemannRochAna_correctedPrincipal_germ hE D c.1 u i).comp_tendsto ht).filter_mono
    nhdsWithin_le_nhds

/-- RiemannRochAna: a corrected zero-class principal representative is
meromorphic in the centered chart at every surface point. -/
theorem RiemannRochAna_correctedPrincipal_meromorphic [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) (x : C) :
    MeromorphicAt (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c))
        ((extChartAt 𝓘(ℂ, E) x).symm
          (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0 := by
  by_cases hx : x ∈ D.support
  · exact RiemannRochAna_correctedPrincipal_meromorphic_at_support hE D c ⟨x, hx⟩
  · let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
      (RiemannRochAna_principalKernelToDbarRange hE D c)
    let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)
    have hA : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω A 0 :=
      RiemannRochAna_centered_symm_analytic hE x
    have hA0 : A 0 = x := by
      simp only [A, map_zero, add_zero]
      exact (extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x)
    have hc := RiemannRochAna_correctedPrincipal_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) x hx
    have hc' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
        (RiemannRochAna_correctedPrincipal hE D c.1 u) (A 0) := by
      rw [hA0]
      exact hc
    exact (contMDiffAt_iff_contDiffAt.mp (hc'.comp 0 hA)).analyticAt.meromorphicAt

/-- RiemannRochAna: a corrected zero-class principal representative
normalizes to a meromorphic sphere map with the same regular values. -/
theorem RiemannRochAna_principalKernel_normalize [T2Space C] [Nonempty C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) :
    ∃ F : b4c_MeroFun E C, ∀ x, x ∉ D.support →
      F x = ((RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c)) x : ℂ) : OnePoint ℂ) := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let f := RiemannRochAna_correctedPrincipal hE D c.1 (u : C → ℂ)
  obtain ⟨x₀, hx₀⟩ := RiemannRochAna_exists_unmarked hE (Classical.arbitrary C)
    (fun i : D.support ↦ i.1)
  have hx₀' : x₀ ∉ D.support := by
    intro hx
    exact hx₀ ⟨⟨x₀, hx⟩, rfl⟩
  have hcont (x : C) (hx : x ∉ D.support) : ContinuousAt f x :=
    (RiemannRochAna_correctedPrincipal_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) x hx).continuousAt
  obtain ⟨F, _, hF⟩ := RiemannRochAna_normalize_to_meroFun hE f
    (RiemannRochAna_correctedPrincipal_meromorphic hE D c) x₀ (hcont x₀ hx₀')
  refine ⟨F, ?_⟩
  intro x hx
  exact hF x (hcont x hx)

/-- RiemannRochAna: normalization of a corrected principal representative
also retains its punctured scalar germs. -/
theorem RiemannRochAna_principalKernel_normalize_germ [T2Space C] [Nonempty C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) :
    ∃ F : b4c_MeroFun E C,
      (∀ x, ∀ᶠ y in 𝓝[≠] x, F y =
        ((RiemannRochAna_correctedPrincipal hE D c.1
          (RiemannRochAna_dbarRangeLift (E := E) (C := C)
            (RiemannRochAna_principalKernelToDbarRange hE D c)) y : ℂ) : OnePoint ℂ)) ∧
      ∀ x, x ∉ D.support → F x =
        ((RiemannRochAna_correctedPrincipal hE D c.1
          (RiemannRochAna_dbarRangeLift (E := E) (C := C)
            (RiemannRochAna_principalKernelToDbarRange hE D c)) x : ℂ) : OnePoint ℂ) := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let f := RiemannRochAna_correctedPrincipal hE D c.1 (u : C → ℂ)
  obtain ⟨x₀, hx₀⟩ := RiemannRochAna_exists_unmarked hE (Classical.arbitrary C)
    (fun i : D.support ↦ i.1)
  have hx₀' : x₀ ∉ D.support := by
    intro hx
    exact hx₀ ⟨⟨x₀, hx⟩, rfl⟩
  have hcont (x : C) (hx : x ∉ D.support) : ContinuousAt f x :=
    (RiemannRochAna_correctedPrincipal_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) x hx).continuousAt
  obtain ⟨F, hFgerm, hFval⟩ := RiemannRochAna_normalize_to_meroFun hE f
    (RiemannRochAna_correctedPrincipal_meromorphic hE D c) x₀ (hcont x₀ hx₀')
  exact ⟨F, hFgerm, fun x hx ↦ hFval x (hcont x hx)⟩

/-- RiemannRochAna: a common lower bound for the orders of finitely many
meromorphic functions is a lower bound for the order of their sum. -/
theorem RiemannRochAna_meromorphicOrderAt_sum_lower {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ → ℂ) (m : WithTop ℤ)
    (hf : ∀ i ∈ s, MeromorphicAt (f i) 0)
    (hm : ∀ i ∈ s, m ≤ meromorphicOrderAt (f i) 0) :
    m ≤ meromorphicOrderAt (∑ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact le_trans (le_min (hm i (Finset.mem_insert_self i s))
          (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))))
        (meromorphicOrderAt_add (hf i (Finset.mem_insert_self i s))
          (MeromorphicAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- RiemannRochAna: every polar monomial indexed below an effective
multiplicity has order at least the negative multiplicity. -/
theorem RiemannRochAna_polarMonomial_order_lower (d : ℤ) (hd : 0 ≤ d)
    (n : Fin (Int.toNat d)) (a : ℂ) :
    ((-d : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun t : ℂ ↦ a / t ^ ((n : ℕ) + 1)) 0 := by
  by_cases ha : a = 0
  · subst a
    rw [show (fun t : ℂ ↦ 0 / t ^ ((n : ℕ) + 1)) = 0 by
      funext t
      simp]
    simp
  change ((-d : ℤ) : WithTop ℤ) ≤
    meromorphicOrderAt ((fun _ : ℂ ↦ a) / (id ^ ((n : ℕ) + 1))) 0
  rw [meromorphicOrderAt_div analyticAt_const.meromorphicAt
    ((analyticAt_id (𝕜 := ℂ)).pow ((n : ℕ) + 1)).meromorphicAt,
    meromorphicOrderAt_const, if_neg ha,
    meromorphicOrderAt_pow ((analyticAt_id (𝕜 := ℂ)).meromorphicAt)]
  simp only [meromorphicOrderAt_id, WithTop.coe_zero, ENat.some_eq_coe,
    nsmul_eq_mul, zero_sub]
  have hn : (n : ℕ) + 1 ≤ Int.toNat d := n.isLt
  have hnZ : (((n : ℕ) + 1 : ℕ) : ℤ) ≤ d := by
    calc
      (((n : ℕ) + 1 : ℕ) : ℤ) ≤ (Int.toNat d : ℕ) := by exact_mod_cast hn
      _ = d := Int.toNat_of_nonneg hd
  have hw : ((-d : ℤ) : WithTop ℤ) ≤
      ((-(((n : ℕ) + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) :=
    WithTop.coe_le_coe.mpr (neg_le_neg hnZ)
  convert hw using 1 <;> simp

/-- RiemannRochAna: the polar polynomial at a point of an effective divisor
has order at least the negative divisor multiplicity. -/
theorem RiemannRochAna_principalPartAt_order_lower
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (c : RiemannRochAna_PrincipalData D)
    (i : D.support) :
    ((-D i.1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun t : ℂ ↦ RiemannRochAna_principalPartAt hE D c i
        ((extChartAt 𝓘(ℂ, E) i.1).symm
          (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) 0 := by
  let g : ℂ → ℂ := fun t ↦ ∑ n, c i n / t ^ ((n : ℕ) + 1)
  have hg : ((-D i.1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g 0 := by
    rw [show g = ∑ n, fun t ↦ c i n / t ^ ((n : ℕ) + 1) by
      funext t
      simp only [g, Finset.sum_apply]]
    apply RiemannRochAna_meromorphicOrderAt_sum_lower Finset.univ _ _
    · intro n _
      exact analyticAt_const.meromorphicAt.div
        ((analyticAt_id (𝕜 := ℂ)).pow ((n : ℕ) + 1)).meromorphicAt
    · intro n _
      exact RiemannRochAna_polarMonomial_order_lower (D i.1) (hD i.1) n (c i n)
  have he : (fun t : ℂ ↦ RiemannRochAna_principalPartAt hE D c i
      ((extChartAt 𝓘(ℂ, E) i.1).symm
        (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [(RiemannRochAna_coordinate_centered_symm_germ hE i.1).filter_mono
      nhdsWithin_le_nhds] with t ht
    simp only [RiemannRochAna_principalPartAt, g, ht, id_eq]
  rw [meromorphicOrderAt_congr he]
  exact hg

/-- RiemannRochAna: subtracting the analytic potential preserves the divisor
order bound of a corrected principal representative. -/
theorem RiemannRochAna_correctedPrincipal_order_lower [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (i : D.support) :
    ((-D i.1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c))
        ((extChartAt 𝓘(ℂ, E) i.1).symm
          (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) 0 := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  have hA := RiemannRochAna_centered_symm_analytic hE i.1
  have hA0 : A 0 = i.1 := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) i.1).left_inv (mem_extChartAt_source i.1)
  have hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) i.1 :=
    RiemannRochAna_principalPotential_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) i
  have huA : AnalyticAt ℂ (fun t ↦ (u : C → ℂ) (A t)) 0 := by
    have hu' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) (A 0) := by
      rw [hA0]
      exact hu
    exact (contMDiffAt_iff_contDiffAt.mp (hu'.comp 0 hA)).analyticAt
  have hp := RiemannRochAna_principalPartAt_order_lower hE D hD c.1 i
  have hm0 : ((-D i.1 : ℤ) : WithTop ℤ) ≤ 0 := by
    exact_mod_cast (neg_nonpos.mpr (hD i.1))
  have hmu : ((-D i.1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (-(fun t ↦ (u : C → ℂ) (A t))) 0 := by
    apply hm0.trans
    rw [← meromorphicOrderAt_neg]
    exact huA.meromorphicOrderAt_nonneg
  have hs : ((-D i.1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      ((fun t ↦ RiemannRochAna_principalPartAt hE D c.1 i (A t)) +
        -(fun t ↦ (u : C → ℂ) (A t))) 0 :=
    (le_min hp hmu).trans (meromorphicOrderAt_add
      (RiemannRochAna_principalPartAt_meromorphic hE D c.1 i)
      huA.neg.meromorphicAt)
  have he : (fun t : ℂ ↦ RiemannRochAna_correctedPrincipal hE D c.1 u (A t))
      =ᶠ[𝓝[≠] 0] (fun t ↦ RiemannRochAna_principalPartAt hE D c.1 i (A t)) +
        -(fun t ↦ (u : C → ℂ) (A t)) := by
    have ht : Tendsto A (𝓝 0) (𝓝 i.1) := by
      convert hA.continuousAt.tendsto using 1
      exact congrArg (fun x ↦ 𝓝 x) hA0.symm
    filter_upwards [((RiemannRochAna_correctedPrincipal_germ hE D c.1 u i).comp_tendsto
      ht).filter_mono nhdsWithin_le_nhds] with t ht
    simpa only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using ht
  rw [meromorphicOrderAt_congr he]
  exact hs

/-- RiemannRochAna: a normalized sphere map has the local scalar order of
the corrected principal representative whose germs it retains. -/
theorem RiemannRochAna_principalNormalization_order
    [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (F : b4c_MeroFun E C)
    (hF : ∀ x, ∀ᶠ y in 𝓝[≠] x, F y =
      ((RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c)) y : ℂ) : OnePoint ℂ))
    (x : C) :
    meromorphicOrderAt (RiemannRochAna_functionLocal hE F x) 0 =
      meromorphicOrderAt (fun t : ℂ ↦
        RiemannRochAna_correctedPrincipal hE D c.1
          (RiemannRochAna_dbarRangeLift (E := E) (C := C)
            (RiemannRochAna_principalKernelToDbarRange hE D c))
          ((extChartAt 𝓘(ℂ, E) x).symm
            (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0 := by
  apply meromorphicOrderAt_congr
  exact RiemannRochAna_normalization_local_germ hE _ F x (hF x)

/-- RiemannRochAna: an effective divisor bounds the corrected principal
representative in every centred chart. -/
theorem RiemannRochAna_correctedPrincipal_order_lower_all [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (x : C) :
    ((-D x : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c))
        ((extChartAt 𝓘(ℂ, E) x).symm
          (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0 := by
  by_cases hx : x ∈ D.support
  · exact RiemannRochAna_correctedPrincipal_order_lower hE D hD c ⟨x, hx⟩
  · have hx0 : D x = 0 := by
      simpa [Finsupp.mem_support_iff] using hx
    rw [hx0]
    simp only [neg_zero, WithTop.coe_zero]
    let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
      (RiemannRochAna_principalKernelToDbarRange hE D c)
    let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)
    have hA : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω A 0 :=
      RiemannRochAna_centered_symm_analytic hE x
    have hA0 : A 0 = x := by
      simp only [A, map_zero, add_zero]
      exact (extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x)
    have hc := RiemannRochAna_correctedPrincipal_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) x hx
    have hc' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
        (RiemannRochAna_correctedPrincipal hE D c.1 u) (A 0) := by
      rw [hA0]
      exact hc
    exact (contMDiffAt_iff_contDiffAt.mp (hc'.comp 0 hA)).analyticAt
      |>.meromorphicOrderAt_nonneg

/-- RiemannRochAna: a nonzero normalization of effective principal data
satisfies the integral divisor-order inequalities. -/
theorem RiemannRochAna_principalNormalization_divisor_bound
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (F : b4c_MeroFun E C)
    (hFgerm : ∀ x, ∀ᶠ y in 𝓝[≠] x, F y =
      ((RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c)) y : ℂ) : OnePoint ℂ))
    (hFn : ∃ x, F x ≠ (0 : ℂ)) (x : C) :
    0 ≤ b4c_ord E F x + D x := by
  have hw := RiemannRochAna_correctedPrincipal_order_lower_all hE D hD c x
  rw [← RiemannRochAna_principalNormalization_order hE D c F hFgerm x,
    ← RiemannRochAna_ord_eq_local hE F hFn x] at hw
  have hwZ : -D x ≤ b4c_ord E F x := WithTop.coe_le_coe.mp hw
  omega

/-- RiemannRochAna: corrected zero-class principal data for an effective
divisor restricts to its Riemann--Roch space. -/
theorem RiemannRochAna_principalKernelRestriction_mem
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) :
    RiemannRochAna_principalKernelRestriction hE D c ∈ b4c_L (E := E) D := by
  change RiemannRochAna_principalKernelRestriction hE D c ∈
    (b4c_L (E := E) D : Set ({x : C // x ∉ D.support} → ℂ))
  rw [b4c_L_eq_restrictions_aux hE D]
  by_cases hg : RiemannRochAna_principalKernelRestriction hE D c = 0
  · exact Or.inl hg
  · right
    have hx : ∃ x, RiemannRochAna_principalKernelRestriction hE D c x ≠ 0 := by
      by_contra hn
      apply hg
      funext x
      exact not_ne_iff.mp (not_exists.mp hn x)
    obtain ⟨x, hx⟩ := hx
    letI : Nonempty C := ⟨x.1⟩
    obtain ⟨F, hFgerm, hFval⟩ :=
      RiemannRochAna_principalKernel_normalize_germ hE D c
    have hFn : ∃ y, F y ≠ (0 : ℂ) := by
      refine ⟨x.1, ?_⟩
      rw [hFval x.1 x.2]
      intro hz
      apply hx
      rw [RiemannRochAna_principalKernelRestriction_apply]
      exact OnePoint.coe_injective hz
    refine ⟨F, hFn, ?_, ?_, ?_⟩
    · intro y hy
      rw [hFval y hy]
      exact OnePoint.coe_ne_infty _
    · exact RiemannRochAna_principalNormalization_divisor_bound
        hE D hD c F hFgerm hFn
    · funext y
      rw [RiemannRochAna_principalKernelRestriction_apply, hFval y.1 y.2]
      rfl

/-- RiemannRochAna: constant restrictions belong to the Riemann--Roch space
of an effective divisor. -/
theorem RiemannRochAna_constantRestriction_mem
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (a : ℂ) :
    (fun _ : {x : C // x ∉ D.support} ↦ a) ∈ b4c_L (E := E) D := by
  classical
  by_cases hC : Nonempty C
  · letI := hC
    by_cases ha : a = 0
    · subst a
      exact (b4c_L (E := E) D).zero_mem
    · change (fun _ : {x : C // x ∉ D.support} ↦ a) ∈
        (b4c_L (E := E) D : Set ({x : C // x ∉ D.support} → ℂ))
      rw [b4c_L_eq_restrictions_aux hE D]
      right
      let F : b4c_MeroFun E C :=
        ⟨fun _ ↦ (a : OnePoint ℂ), contMDiff_const, Classical.arbitrary C,
          OnePoint.coe_ne_infty a⟩
      have hFn : ∃ x, F x ≠ (0 : ℂ) := by
        exact ⟨Classical.arbitrary C, OnePoint.coe_injective.ne ha⟩
      refine ⟨F, hFn, fun _ _ ↦ OnePoint.coe_ne_infty a, ?_, ?_⟩
      · intro x
        have ho := RiemannRochAna_ord_eq_local hE F hFn x
        have he : RiemannRochAna_functionLocal hE F x = fun _ ↦ a := by
          funext t
          rfl
        rw [he, meromorphicOrderAt_const, if_neg ha] at ho
        have ho0 : b4c_ord E F x = 0 := by
          exact_mod_cast ho
        rw [ho0, zero_add]
        exact hD x
      · funext x
        rfl
  · haveI : IsEmpty C := not_nonempty_iff.mp hC
    convert (b4c_L (E := E) D).zero_mem using 1
    funext x
    exact isEmptyElim x.1

/-- RiemannRochAna: constants and corrected principal data combine linearly
inside the space of an effective divisor. -/
noncomputable def RiemannRochAna_effectiveParameterLinear
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    ℂ × LinearMap.ker (RiemannRochAna_principalClassLinear hE D) →ₗ[ℂ]
      b4c_L (E := E) D where
  toFun p := ⟨fun x ↦ p.1 + RiemannRochAna_principalKernelRestriction hE D p.2 x,
    (b4c_L (E := E) D).add_mem
      (RiemannRochAna_constantRestriction_mem hE D hD p.1)
      (RiemannRochAna_principalKernelRestriction_mem hE D hD p.2)⟩
  map_add' p q := by
    ext x
    have hr : RiemannRochAna_principalKernelRestriction hE D (p.2 + q.2) x =
        RiemannRochAna_principalKernelRestriction hE D p.2 x +
          RiemannRochAna_principalKernelRestriction hE D q.2 x := by
      simpa only [Pi.add_apply] using congrArg (fun f ↦ f x)
        (map_add (RiemannRochAna_principalKernelRestriction hE D) p.2 q.2)
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]
    rw [hr]
    ring
  map_smul' a p := by
    ext x
    have hr : RiemannRochAna_principalKernelRestriction hE D (a • p.2) x =
        a * RiemannRochAna_principalKernelRestriction hE D p.2 x := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrArg (fun f ↦ f x)
        (map_smul (RiemannRochAna_principalKernelRestriction hE D) a p.2)
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hr]
    ring

@[simp] theorem RiemannRochAna_effectiveParameterLinear_apply
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x)
    (p : ℂ × LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (x : {x : C // x ∉ D.support}) :
    ((RiemannRochAna_effectiveParameterLinear hE D hD p : b4c_L (E := E) D) :
      {x : C // x ∉ D.support} → ℂ) x =
      p.1 + RiemannRochAna_principalKernelRestriction hE D p.2 x := rfl

/-- RiemannRochAna: a strict common lower bound for finitely many meromorphic
orders remains strict for their sum. -/
theorem RiemannRochAna_meromorphicOrderAt_sum_strict_lower
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ)
    (m : WithTop ℤ) (hmTop : m ≠ ⊤) (hf : ∀ i ∈ s, MeromorphicAt (f i) 0)
    (hm : ∀ i ∈ s, m < meromorphicOrderAt (f i) 0) :
    m < meromorphicOrderAt (∑ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using (WithTop.lt_top_iff_ne_top.mpr hmTop)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact lt_of_lt_of_le (lt_min (hm i (Finset.mem_insert_self i s))
          (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))))
        (meromorphicOrderAt_add (hf i (Finset.mem_insert_self i s))
          (MeromorphicAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- RiemannRochAna: a unique finite summand of lowest meromorphic order
determines the order of the sum. -/
theorem RiemannRochAna_meromorphicOrderAt_sum_eq_of_unique_min
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ) (i : ι)
    (hi : i ∈ s) (hf : ∀ j ∈ s, MeromorphicAt (f j) 0)
    (hfin : meromorphicOrderAt (f i) 0 ≠ ⊤)
    (hmin : ∀ j ∈ s, j ≠ i →
      meromorphicOrderAt (f i) 0 < meromorphicOrderAt (f j) 0) :
    meromorphicOrderAt (∑ j ∈ s, f j) 0 = meromorphicOrderAt (f i) 0 := by
  have hr : meromorphicOrderAt (f i) 0 <
      meromorphicOrderAt (∑ j ∈ s.erase i, f j) 0 :=
    RiemannRochAna_meromorphicOrderAt_sum_strict_lower (s.erase i) f _ hfin
      (fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))
      (fun j hj ↦ hmin j (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj))
  rw [← Finset.add_sum_erase _ _ hi]
  exact meromorphicOrderAt_add_eq_left_of_lt
    (MeromorphicAt.sum fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)) hr

/-- RiemannRochAna: a nonzero polar monomial has the expected negative
meromorphic order. -/
theorem RiemannRochAna_polarMonomial_order_eq (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    meromorphicOrderAt (fun t : ℂ ↦ a / t ^ (n + 1)) 0 =
      ((-((n + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  change meromorphicOrderAt ((fun _ : ℂ ↦ a) / (id ^ (n + 1))) 0 = _
  rw [meromorphicOrderAt_div analyticAt_const.meromorphicAt
    ((analyticAt_id (𝕜 := ℂ)).pow (n + 1)).meromorphicAt,
    meromorphicOrderAt_const, if_neg ha,
    meromorphicOrderAt_pow ((analyticAt_id (𝕜 := ℂ)).meromorphicAt)]
  simp

/-- RiemannRochAna: a nonzero finite polar polynomial has negative order at
the origin. -/
theorem RiemannRochAna_polarPolynomial_order_neg (d : ℕ) (c : Fin d → ℂ)
    (hc : c ≠ 0) :
    meromorphicOrderAt (fun t : ℂ ↦ ∑ n, c n / t ^ ((n : ℕ) + 1)) 0 < 0 := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter fun n ↦ c n ≠ 0
  have hs : s.Nonempty := by
    by_contra hs0
    apply hc
    funext n
    by_contra hn
    exact hs0 ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image s (fun j ↦ (j : ℕ)) hs
  have hn0 : c n ≠ 0 := (Finset.mem_filter.mp hn).2
  have heq : (fun t : ℂ ↦ ∑ j, c j / t ^ ((j : ℕ) + 1)) =
      ∑ j ∈ s, fun t : ℂ ↦ c j / t ^ ((j : ℕ) + 1) := by
    funext t
    simp only [Finset.sum_apply]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : c j ≠ 0
    · rw [if_pos hj]
    · rw [if_neg hj, not_ne_iff.mp hj, zero_div]
  rw [heq, RiemannRochAna_meromorphicOrderAt_sum_eq_of_unique_min s
    (fun j t ↦ c j / t ^ ((j : ℕ) + 1)) n hn]
  · rw [RiemannRochAna_polarMonomial_order_eq n (c n) hn0]
    norm_cast
    omega
  · intro j hj
    exact analyticAt_const.meromorphicAt.div
      ((analyticAt_id (𝕜 := ℂ)).pow ((j : ℕ) + 1)).meromorphicAt
  · rw [RiemannRochAna_polarMonomial_order_eq n (c n) hn0]
    simp
  · intro j hj hji
    have hj0 : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [RiemannRochAna_polarMonomial_order_eq n (c n) hn0,
      RiemannRochAna_polarMonomial_order_eq j (c j) hj0]
    apply WithTop.coe_lt_coe.mpr
    have hjle : (j : ℕ) ≤ (n : ℕ) := hnmax j hj
    have hjlt : (j : ℕ) < (n : ℕ) := lt_of_le_of_ne hjle (by
      intro h
      apply hji
      exact Fin.ext h)
    omega

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
