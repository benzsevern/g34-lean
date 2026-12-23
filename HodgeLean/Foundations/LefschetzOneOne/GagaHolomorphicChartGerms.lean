module

public import HodgeLean.Foundations.LefschetzOneOne.ModuleDefs
public import HodgeLean.Foundations.Program.SchoenCycleNativeAnalyticSections
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

/-! # Native chart germs of actual holomorphic sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
open HodgeLean.Foundations.Program
open Filter Topology
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Actual holomorphic functions are analytic in the specified centered smooth chart. -/
theorem holomorphic_centered_chart_analytic (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (p : AlgebraicGeometry.ComplexPoint X)
    (U : Opens (TopCat.of (AlgebraicGeometry.ComplexPoint X))) (hp : p ∈ U)
    (g : AlgebraicGeometry.ComplexPoint X → ℂ)
    (hg : (f4_analytification X).IsHolFun (fun x : U ↦ g x)) :
    AnalyticAt ℂ (fun z : Fin d → ℂ ↦ g ((localChart X d p).symm
      (localChart X d p p + z))) 0 := by
  let e := localChart X d p
  have he : p ∈ e.source := mem_localChart_source X d p
  have hm := ((f4_isHolFun_iff_contMDiffOn X d g U.isOpen).mp hg p hp).contMDiffAt
    (U.isOpen.mem_nhds hp)
  have hi : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e.symm (e p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (e.map_source he)
  have hm' : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω g (e.symm (e p)) := by
    rwa [e.left_inv he]
  have ha : AnalyticAt ℂ (g ∘ e.symm) (e p) :=
    (hm'.comp (e p) hi).contDiffAt.analyticAt
  have hc : AnalyticAt ℂ (fun z : Fin d → ℂ ↦ e p + z) 0 :=
    analyticAt_const.add analyticAt_id
  have ha' : AnalyticAt ℂ (g ∘ e.symm) ((fun z : Fin d → ℂ ↦ e p + z) 0) := by
    simpa only [add_zero] using ha
  exact ha'.comp hc

/-- Holomorphic sections on a neighbourhood map to native centered analytic germs. -/
def holomorphicSection_nativeAnalyticGerm (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (p : AlgebraicGeometry.ComplexPoint X)
    (U : Opens (TopCat.of (AlgebraicGeometry.ComplexPoint X))) (hp : p ∈ U) :
    (f4_analytification X).atlas.holSubring (U : Set (AlgebraicGeometry.ComplexPoint X)) →+*
      s2e_nativeAnalyticGermRing d := by
  classical
  let q := fun z : Fin d → ℂ ↦ (localChart X d p).symm (localChart X d p p + z)
  let ext := fun (s : (f4_analytification X).atlas.holSubring
      (U : Set (AlgebraicGeometry.ComplexPoint X))) (x : AlgebraicGeometry.ComplexPoint X) ↦
    if hx : x ∈ U then s.1 ⟨x, hx⟩ else 0
  have ha (s : (f4_analytification X).atlas.holSubring
      (U : Set (AlgebraicGeometry.ComplexPoint X))) :
      AnalyticAt ℂ (fun z ↦ ext s (q z)) 0 := by
    apply holomorphic_centered_chart_analytic X d p U hp (ext s)
    have he : (fun x : U ↦ ext s x) = s.1 := by
      funext x
      exact dif_pos x.2
    rw [he]
    exact s.2
  have hU : ∀ᶠ z in nhds 0, q z ∈ U :=
    s2e_centered_localChart_tendsto X d p (U.isOpen.mem_nhds hp)
  refine
    { toFun := fun s ↦ ⟨Germ.ofFun (fun z ↦ ext s (q z)), ⟨_, ha s, rfl⟩⟩
      map_zero' := ?_
      map_one' := ?_
      map_add' := ?_
      map_mul' := ?_ }
  · apply Subtype.ext
    change Germ.ofFun (fun z ↦ ext 1 (q z)) = Germ.ofFun (fun _ ↦ (1 : ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [hU] with z hz
    simp only [ext, dif_pos hz]
    rfl
  · intro s t
    apply Subtype.ext
    change Germ.ofFun (fun z ↦ ext (s * t) (q z)) =
      Germ.ofFun (fun z ↦ ext s (q z) * ext t (q z))
    apply Germ.coe_eq.mpr
    filter_upwards [hU] with z hz
    simp only [ext, dif_pos hz]
    rfl
  · apply Subtype.ext
    change Germ.ofFun (fun z ↦ ext 0 (q z)) = Germ.ofFun (fun _ ↦ (0 : ℂ))
    apply Germ.coe_eq.mpr
    filter_upwards [hU] with z hz
    simp only [ext, dif_pos hz]
    rfl
  · intro s t
    apply Subtype.ext
    change Germ.ofFun (fun z ↦ ext (s + t) (q z)) =
      Germ.ofFun (fun z ↦ ext s (q z) + ext t (q z))
    apply Germ.coe_eq.mpr
    filter_upwards [hU] with z hz
    simp only [ext, dif_pos hz]
    rfl

/-- The actual section-to-germ map is compatible with analytic open restriction. -/
theorem holomorphicSection_nativeAnalyticGerm_restrict (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (p : AlgebraicGeometry.ComplexPoint X)
    (U V : Opens (TopCat.of (AlgebraicGeometry.ComplexPoint X))) (hVU : V ≤ U) (hpV : p ∈ V)
    (s : (f4_analytification X).atlas.holSubring (U : Set (AlgebraicGeometry.ComplexPoint X))) :
    holomorphicSection_nativeAnalyticGerm X d p V hpV
      ((f4_analytification X).atlas.holPresheafRing.map (homOfLE hVU).op s) =
      holomorphicSection_nativeAnalyticGerm X d p U (hVU hpV) s := by
  classical
  let q := fun z : Fin d → ℂ ↦ (localChart X d p).symm (localChart X d p p + z)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have hV : ∀ᶠ z in nhds 0, q z ∈ V :=
    s2e_centered_localChart_tendsto X d p (V.isOpen.mem_nhds hpV)
  filter_upwards [hV] with z hz
  change (if h : q z ∈ V then
      ((f4_analytification X).atlas.holPresheafRing.map (homOfLE hVU).op s).1 ⟨q z, h⟩ else 0) =
    (if h : q z ∈ U then s.1 ⟨q z, h⟩ else 0)
  simp only [dite_eq_left hz, dite_eq_left (hVU hz)]
  rfl

#print axioms holomorphic_centered_chart_analytic
#print axioms holomorphicSection_nativeAnalyticGerm
#print axioms holomorphicSection_nativeAnalyticGerm_restrict
end HodgeLean.Foundations.LefschetzOneOne
