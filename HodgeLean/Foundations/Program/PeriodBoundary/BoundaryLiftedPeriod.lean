module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoverMarking
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section


/-! # Holomorphy of the marked filtration on a simply connected cover -/
noncomputable section
open Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

variable {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [SimplyConnectedSpace C]

/-- The reference marking factors through any path lying over a simply connected base chart.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths III, §1.
-/
theorem boundary_marking_factor (L : d1_LocalSystem B) (q : C(C, B)) (c₀ : C)
    {c d : C} (U : Set B) (hU : IsSimplyConnected U) (hc : q c ∈ U) (hd : q d ∈ U)
    (γ : Path c d) (hγ : ∀ t, q (γ t) ∈ U) (x : L.fiber (q c)) :
    boundary_coverMarking L q c₀ c x = boundary_coverMarking L q c₀ d
      (L.transport (d1_LocalSystem.classIn U hU ⟨q c, hc⟩ ⟨q d, hd⟩) x) := by
  have hm : (Path.Homotopic.Quotient.mk γ).map q =
      d1_LocalSystem.classIn U hU ⟨q c, hc⟩ ⟨q d, hd⟩ := by
    rw [← Path.Homotopic.Quotient.mk_map]
    exact (d1per_classIn_eq U hU ⟨q c, hc⟩ ⟨q d, hd⟩ (γ.map q.continuous) hγ).symm
  have ht := boundary_coverMarking_transition L q c₀ γ x
  rw [hm] at ht
  exact ht.symm

/-- Complexified local factorization, retaining the original chart and reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths III, §1.
-/
theorem boundary_marking_factor_complex (L : d1_LocalSystem B) (q : C(C, B)) (c₀ : C)
    {c d : C} (U : Set B) (hU : IsSimplyConnected U) (hc : q c ∈ U) (hd : q d ∈ U)
    (γ : Path c d) (hγ : ∀ t, q (γ t) ∈ U) (x : L.cFiber (q c)) :
    LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking L q c₀ c) x =
      LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking L q c₀ d)
        (L.flatTransport U hU ⟨q c, hc⟩ ⟨q d, hd⟩ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [d1_LocalSystem.flatTransport, LinearEquiv.baseChange_tmul]
    rw [boundary_marking_factor L q c₀ U hU hc hd γ hγ]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B] [ChartedSpace E' C]

/-- The actual filtration of a variation, marked to a fixed reference fibre on the cover.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_liftedPeriod (V : d1_PolarizedVHS E B) (q : C(C, B)) (c₀ c : C)
    (p : ℤ) : Submodule ℂ (V.L.cFiber (q c₀)) :=
  (V.F p (q c)).map
    (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking V.L q c₀ c)).toLinearMap

/-- The lifted Hodge steps are holomorphic on a simply connected locally path-connected
cover whenever its projection is holomorphic. This uses the actual D1 variation on the base.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1;
Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_liftedPeriod_holomorphic [LocallyPathConnectedSpace C]
    (V : d1_PolarizedVHS E B) (q : C(C, B))
    (hq : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ω q) (c₀ : C) (p : ℤ) :
    d1_IsHolomorphicFamilyOn E' (fun c ↦ boundary_liftedPeriod V q c₀ c p) Set.univ := by
  intro c₁ _
  obtain ⟨U, hU, h₁, hUo, r, s, hs, hspan⟩ := V.holomorphic p (q c₁)
  let W := pathComponentIn (q ⁻¹' U) c₁
  have hWo : IsOpen W := (hUo.preimage q.continuous).pathComponentIn c₁
  have hw₁ : c₁ ∈ W := mem_pathComponentIn_self h₁
  have hzU : ∀ z ∈ W, q z ∈ U := by
    intro z hz
    have hJ : JoinedIn (q ⁻¹' U) c₁ z := hz
    exact hJ.mem.2
  have hpath : ∀ z ∈ W, ∃ γ : Path z c₁, ∀ t, q (γ t) ∈ U := by
    intro z hz
    exact ⟨hz.symm.somePath, hz.symm.somePath_mem⟩
  let A := (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking V.L q c₀ c₁)).toLinearMap
  let b₁ : U := ⟨q c₁, h₁⟩
  refine ⟨W, hWo, hw₁, Set.subset_univ _, r,
    fun i z ↦ A (V.L.flatCoord U hU b₁ (s i) (q z)), fun i ↦ ?_, fun z hz ↦ ?_⟩
  · let Lc : (Fin (Module.finrank ℂ (V.L.cFiber (q c₁))) → ℂ) →ₗ[ℂ]
        (Fin (Module.finrank ℂ (V.L.cFiber (q c₀))) → ℂ) :=
      (d1_coord _).toLinearMap ∘ₗ A ∘ₗ (d1_coord _).symm.toLinearMap
    have h1 := (hs i).comp hq.contMDiffOn (fun z hz ↦ hzU z hz)
    have h2 := (LinearMap.toContinuousLinearMap Lc).contMDiff.comp_contMDiffOn h1
    refine h2.congr fun z _ ↦ ?_
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Lc,
      LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact congrArg _ (congrArg A ((d1_coord (V.L.cFiber (q c₁))).symm_apply_apply _).symm)
  · obtain ⟨γ, hγ⟩ := hpath z hz
    have hfr : ∀ i, A (V.L.flatCoord U hU b₁ (s i) (q z)) =
        LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking V.L q c₀ z) (s i (q z)) := by
      intro i
      rw [boundary_marking_factor_complex V.L q c₀ U hU (hzU z hz) h₁ γ hγ]
      simp only [A, d1_LocalSystem.flatCoord, hzU z hz, ↓reduceDIte]
      rfl
    simp only [hfr]
    obtain ⟨hli, hsp⟩ := hspan _ (hzU z hz)
    refine ⟨hli.map' _ (LinearEquiv.ker _), ?_⟩
    rw [boundary_liftedPeriod, ← hsp, Submodule.map_span, ← Set.range_comp]
    rfl

end HodgeLean.Foundations.Program
