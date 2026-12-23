module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cProjectionDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cFrameProjection
import HodgeLean.Foundations.Program.UniversalFamilyB60cRoutes
import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodHolomorphicFrame

/-! # The fixed G34 plane in period coordinates
-/

@[expose] public section

noncomputable section

open Manifold HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cFixedProjection

open G34PaperModuliU4cLocus G34PaperModuliU4cLocusReduction G34PaperModuliU4cProjection

local notation "BaseModel" => (Fin (4 ^ 2) → ℂ)
local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "V" => (ℂ ⊗[ℤ] Λ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "r" => weil_period_normalization 3 1
local macro "positiveOne" : term => `(show (0 : ℚ) < 1 from zero_lt_one)
local notation "modelFibre" => weil_period_fibre 3 1 positiveOne

section MarkedPeriods

variable (Lattice : Type) [AddCommGroup Lattice] [Module.Finite ℤ Lattice] [Module.Free ℤ Lattice]
    (Filtration : Submodule ℂ (ℂ ⊗[ℤ] Lattice)) (hF : b2_IsWeightOne Lattice Filtration)
    (form : LinearMap.BilinForm ℤ Lattice) (hE : b2_IsRiemannForm Lattice Filtration form)
    (J : Lattice →+ Lattice) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJF : Filtration ≤ Filtration.comap (b2_cplxMap J))

local notation "fibre" => weil_marked_torus Lattice Filtration hF form hE J hJ hJF
local notation "integralMark" => weil_marked_integralMarking Lattice Filtration hF form hE J hJ hJF

private theorem marked_torus_period_eval (x : b2b_dual Lattice) (l : Lattice) :
    abelianPeriodEquiv (fibre).X
      (weil_marked_cohomologyEquiv Lattice Filtration hF form hE J hJ hJF x)
      (integralMark l) = x l := by
  let p := b60b_periodLinearEquiv (fibre).X
  let d := weil_marked_markedDualEquiv Lattice Filtration hF form hE J hJ hJF
  change p (p.symm (d x)) (integralMark l) = x l
  rw [p.apply_symm_apply]
  change x ((integralMark).symm (integralMark l)) = x l
  rw [AddEquiv.symm_apply_apply]

end MarkedPeriods

set_option maxHeartbeats 400000 in
private theorem model_period_eval (m : B) (x : b2b_dual Λ) (l : Λ) :
    abelianPeriodEquiv (modelFibre m).X (weil_period_cohomologyEquiv 3 1 positiveOne m x)
      (weilPeriodIntegralMarking 3 1 positiveOne modelFibre rfl m l) = x l := by
  exact marked_torus_period_eval Λ (weil_period_F r (wtr_toMat 4 m))
    (weil_period_weight_one (weil_period_diag 3 1) r (weil_period_normalization_ne 3 1 positiveOne)
      (weil_period_normalization_sign 3 1 positiveOne) m)
    (weil_period_E (weil_period_diag 3 1))
    (weil_period_riemann (weil_period_diag 3 1) r (weil_period_normalization_sign 3 1 positiveOne) m)
    weil_period_omega.toAddMonoidHom (fun v ↦ LinearMap.congr_fun weil_period_omega_square v)
    (fun v hv ↦ weil_period_omega_preserves _ _ ⟨v, hv, rfl⟩) x l

set_option maxHeartbeats 400000 in
private theorem plane_in_marking (P : B → wtr_Variety 4) (hP : P = modelFibre)
    (compare : ∀ m, b2b_dual Λ ≃ₗ[ℚ] HQ (P m).X 1)
    (periods : ∀ m x l, abelianPeriodEquiv (P m).X (compare m x)
      (weilPeriodIntegralMarking 3 1 positiveOne P hP m l) = x l) :
    ∃ e : V ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ (P origin).X 1), ∀ m : B,
      (complexHolomorphicH1 (P m).X).map
        (((compare m).symm.trans (compare origin)).toLinearMap.baseChange ℂ) =
      (weil_period_F r (wtr_toMat 4 m)).map e.toLinearMap := by
  subst P
  have hcompare (m : B) : compare m = weil_period_cohomologyEquiv 3 1 positiveOne m := by
    apply LinearEquiv.ext
    intro x
    apply (abelianPeriodEquiv (modelFibre m).X).injective
    apply AddMonoidHom.ext
    intro l
    obtain ⟨u, rfl⟩ := (weilPeriodIntegralMarking 3 1 positiveOne modelFibre rfl m).surjective l
    exact (periods m x u).trans (model_period_eval m x u).symm
  refine ⟨weil_period_homologyEquiv 3 1 positiveOne origin, fun m ↦ ?_⟩
  rw [hcompare m, hcompare origin, ← b60c_F_eq_holomorphic (modelFibre m),
    ← weil_period_marking_F 3 1 positiveOne m, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (weil_period_fibreMarking_comparison 3 1 positiveOne m origin)

private theorem projected_frame {n g : ℕ} (hn : n = g + g) (x : B)
    (s : Fin g → B → Fin n → ℂ)
    (hs : ∀ i, ContDiffOn ℂ ω (s i ∘ (chartAt BaseModel x).symm)
      (chartAt BaseModel x).target)
    (hi : LinearIndependent ℂ (fun i ↦ s i x)) :
    ∃ U : Set BaseModel, IsOpen U ∧ chartAt BaseModel x x ∈ U ∧ U ⊆ (chartAt BaseModel x).target ∧
    ∃ π : BaseModel → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ), AnalyticOnNhd ℂ π U ∧
      ∀ z ∈ U, let W := Submodule.span ℂ (Set.range fun i ↦ s i ((chartAt BaseModel x).symm z))
        (π z).toLinearMap.range = W ∧ ∀ v ∈ W, π z v = v := by
  let e := chartAt BaseModel x
  have hx : e.symm (e x) = x := e.left_inv (mem_chart_source BaseModel x)
  have hi' : LinearIndependent ℂ (fun i ↦ (s i ∘ e.symm) (e x)) := by
    simp only [Function.comp_apply, hx]
    exact hi
  exact G34PaperModuliU4cFrameProjection.localProjection_of_chart_frame hn e.open_target
    (e.map_source (mem_chart_source BaseModel x))
    (fun i ↦ s i ∘ e.symm) hs hi'

set_option maxHeartbeats 400000 in
/-- Evaluate the period graph in the same origin cohomology as the fixed plane.
Source: G34 v1.5 §2.1 (checked against source) and `TopBetti.ingredients_periods`. -/
private theorem fixed_plane_eq_marked_graph :
    ∃ e : V ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ (boundary_g34_universalFamily.univ origin).X 1),
      ∀ m : B, fixedHodgePlane m = (weil_period_F r (wtr_toMat 4 m)).map e.toLinearMap := by
  exact plane_in_marking boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres TopBetti.ingredients.compare TopBetti.ingredients_periods

/-- The period frame remains holomorphic in fixed linear coordinates on each base chart.
Source: G34 v1.5 §2.1 (checked against source) and `weil_period_frame_holomorphicOn`. -/
private theorem period_frame_contDiffOn_chart {n : ℕ} (d : V ≃ₗ[ℂ] (Fin n → ℂ))
    (x : B) (i : Fin 4 ⊕ Fin 4) :
    ContDiffOn ℂ ω (fun z ↦ d (weil_period_frame r (wtr_toMat 4 ((chartAt BaseModel x).symm z)) i))
      (chartAt BaseModel x).target := by
  let coord := b2_coord V
  let L := (coord.symm.trans d).toLinearMap.toContinuousLinearMap
  have hf := weil_period_frame_holomorphicOn r i
  unfold b2_IsHolomorphicOn at hf
  have hchart := (hf.comp (contMDiffOn_chart_symm (I := 𝓘(ℂ, BaseModel)) (x := x))
    (Set.mapsTo_univ _ _)).contDiffOn
  have hL := L.contDiff.comp_contDiffOn hchart
  change ContDiffOn ℂ ω (fun z ↦ (coord.symm.trans d)
    (coord (weil_period_frame r (wtr_toMat 4 ((chartAt BaseModel x).symm z)) i)))
    (chartAt BaseModel x).target at hL
  simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hL

/-- A spanning holomorphic frame supplies retractions onto the specified submodules.
Source: G34 v1.5 §2.1 (checked against source), via the local quotient in `b2f_frame_core`. -/
private theorem localProjections_of_spanning_frame {n g : ℕ} (hn : n = g + g)
    (P : B → Submodule ℂ (Fin n → ℂ)) (s : Fin g → B → Fin n → ℂ)
    (hspan : ∀ m, P m = Submodule.span ℂ (Set.range fun i ↦ s i m))
    (hs : ∀ (x : B) i, ContDiffOn ℂ ω (s i ∘ (chartAt BaseModel x).symm)
      (chartAt BaseModel x).target)
    (hi : ∀ x, LinearIndependent ℂ (fun i ↦ s i x)) : HasLocalProjections (E := BaseModel) P := by
  have hP : P = fun m ↦ Submodule.span ℂ (Set.range fun i ↦ s i m) := funext hspan
  subst P
  exact fun x ↦ projected_frame hn x s (hs x) (hi x)

set_option maxHeartbeats 400000 in
/-- The period-frame retractions project onto the fixed planes in the exact Betti marking.
Source: G34 v1.5 §2.1 (checked against source), `TopBetti.ingredients_periods`, and
`weil_period_frame_holomorphicOn`. -/
theorem fixedHodgePlane_hasLocalProjections_of_periodGraph :
    fixedHodgePlane_hasLocalProjections_target := by
  intro n c
  obtain ⟨e, he⟩ := fixed_plane_eq_marked_graph
  let d := e.trans c
  have hn : n = 8 + 8 := by
    rw [← Module.finrank_fin_fun (n := n) ℂ, ← d.finrank_eq, Module.finrank_baseChange,
      weil_period_lattice_rank, Fintype.card_sum]
    simp only [Fintype.card_fin]
  let idx : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m := 4) (n := 4)).symm
  let s (i : Fin 8) (m : B) : Fin n → ℂ := d (weil_period_frame r (wtr_toMat 4 m) (idx i))
  refine localProjections_of_spanning_frame hn _ s ?_ ?_ ?_
  · intro m
    refine (congrArg (Submodule.map c.toLinearMap) (he m)).trans ?_
    rw [← Submodule.map_comp, weil_period_F, Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℂ) (idx.surjective.range_comp
      (fun i ↦ d (weil_period_frame r (wtr_toMat 4 m) i))).symm
  · intro x i
    exact period_frame_contDiffOn_chart d x (idx i)
  · intro x
    have hframe := weil_period_frame_independent r
      (weil_period_normalization_ne 3 1 positiveOne) (wtr_toMat 4 x)
    exact ((linearIndependent_equiv idx).mpr hframe).map' d.toLinearMap
      (LinearMap.ker_eq_bot_of_injective d.injective)

#print axioms fixed_plane_eq_marked_graph
#print axioms period_frame_contDiffOn_chart
#print axioms localProjections_of_spanning_frame
#print axioms fixedHodgePlane_hasLocalProjections_of_periodGraph

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cFixedProjection
