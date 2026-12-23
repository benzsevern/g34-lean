module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicAnalyticComposition
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! Actual locally defined normalized holomorphic logarithms of regular analytic units. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Every actual holomorphic unit has a normalized holomorphic logarithm on a neighborhood of each point.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30; Gunning--Rossi, Analytic Functions of Several Complex Variables, I.C. -/
theorem holomorphicUnit_local_log {T : Type} [TopologicalSpace T] (S : an_ReducedSpace T)
    (U : Opens T) (u : (S.atlas.holSubring (U : Set T))ˣ) (x : U) :
    ∃ (V : Opens T) (hVU : V ≤ U) (hxV : x.val ∈ V)
      (f : S.atlas.holSubring (V : Set T)),
      ∀ y : V, Complex.exp ((2 * Real.pi * Complex.I) * f.val y) =
        u.val.val ⟨y.val, hVU y.property⟩ := by
  let c := u.val.val x
  have hc : c ≠ 0 := by
    intro hzero
    have hh := congrArg (fun a : S.atlas.holSubring (U : Set T) => a.val x) u.val_inv
    change c * u.inv.val x = 1 at hh
    rw [hzero, zero_mul] at hh
    exact zero_ne_one hh
  have hf : Continuous u.val.val := an_isHolFun_continuous S u.val.property
  let t : U → ℂ := fun y => u.val.val y / c
  have ht : Continuous t := hf.div_const c
  let B : Set U := t ⁻¹' Complex.slitPlane
  have hB : IsOpen B := Complex.isOpen_slitPlane.preimage ht
  let V : Opens T := ⟨Subtype.val '' B, U.isOpen.isOpenMap_subtype_val B hB⟩
  have hVU : V ≤ U := by
    rintro y ⟨z, hz, rfl⟩
    exact z.property
  have hxV : x.val ∈ V := by
    refine ⟨x, ?_, rfl⟩
    change c / c ∈ Complex.slitPlane
    rw [div_self hc]
    exact Complex.one_mem_slitPlane
  let v : S.atlas.holSubring (V : Set T) :=
    S.atlas.holSheafRing.obj.map (homOfLE hVU).op u.val
  have hty (y : V) : v.val y / c ∈ Complex.slitPlane := by
    obtain ⟨z, hz, hzy⟩ := y.property
    have he : (⟨y.val, hVU y.property⟩ : U) = z := Subtype.ext hzy.symm
    change u.val.val ⟨y.val, hVU y.property⟩ / c ∈ Complex.slitPlane
    rw [he]
    exact hz
  let k : ℂ := 2 * Real.pi * Complex.I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero]
  let F : ℂ → ℂ := fun z => (Complex.log (z / c) + Complex.log c) / k
  have hF (y : V) : AnalyticAt ℂ F (v.val y) := by
    have hd : AnalyticAt ℂ (fun z : ℂ => z / c) (v.val y) := analyticAt_id.div_const
    exact ((hd.clog (hty y)).add analyticAt_const).div_const
  let f : S.atlas.holSubring (V : Set T) :=
    ⟨fun y => F (v.val y), holomorphic_comp_analytic S.atlas v.val v.property F hF⟩
  refine ⟨V, hVU, hxV, f, ?_⟩
  intro y
  change Complex.exp (k * ((Complex.log (v.val y / c) + Complex.log c) / k)) = v.val y
  rw [mul_div_cancel₀ _ hk, Complex.exp_add,
    Complex.exp_log (Complex.slitPlane_ne_zero (hty y)), Complex.exp_log hc,
    div_mul_cancel₀ _ hc]

#print axioms holomorphicUnit_local_log
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
