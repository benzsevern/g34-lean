module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusReduction
public import HodgeLean.Foundations.Program.VariationHodgeDefs
import HodgeLean.Foundations.Program.RelativeTorusTotalSpace

/-! # Local retractions from holomorphic frames
-/

@[expose] public section

noncomputable section

open Manifold HodgeLean.Foundations.Program
open scoped ContDiff

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cFrameProjection

open G34PaperModuliU4cLocusReduction

/-- A holomorphic frame of half the ambient rank gives a local retraction onto its span.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds I* (1968), §4(b),
Grassmannian graph coordinates (checked against source), and `b2f_frame_core`. -/
theorem localProjection_of_chart_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n g : ℕ} (hn : n = g + g) {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D)
    (s : Fin g → E → Fin n → ℂ) (hs : ∀ i, ContDiffOn ℂ ω (s i) D)
    (hi : LinearIndependent ℂ (fun i ↦ s i x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ∃ π : E → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ), AnalyticOnNhd ℂ π U ∧
        ∀ z ∈ U, let W := Submodule.span ℂ (Set.range fun i ↦ s i z)
          (π z).toLinearMap.range = W ∧ ∀ v ∈ W, π z v = v := by
  obtain ⟨U, Q, J, hU, hxU, hsub, hQ, hQJ, -, hker⟩ := b2f_frame_core hn D hD x hx s hs hi
  let π : E → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    fun z ↦ ContinuousLinearMap.id ℂ _ - J.comp (Q z)
  refine ⟨U, hU, hxU, hsub, π, ?_, ?_⟩
  · intro z hz
    have hQz : ContDiffAt ℂ ω Q z := hQ.contDiffAt (hU.mem_nhds hz)
    have hπz : ContDiffAt ℂ ω π z := contDiffAt_const.sub (contDiffAt_const.clm_comp hQz)
    exact hπz.analyticAt
  · intro z hz
    let W := Submodule.span ℂ (Set.range fun i ↦ s i z)
    have hp (v : Fin n → ℂ) : π z v = v - J (Q z v) := rfl
    have hfix (v : Fin n → ℂ) (hv : v ∈ W) : π z v = v := by
      have hzero : Q z v = 0 := (hker z hz v).2 hv
      rw [hp, hzero, map_zero, sub_zero]
    refine ⟨le_antisymm ?_ ?_, hfix⟩
    · rintro v ⟨u, rfl⟩
      apply (hker z hz (π z u)).1
      rw [hp, map_sub, hQJ z hz, sub_self]
    · intro v hv
      exact ⟨v, hfix v hv⟩

/-- In fixed coordinates a holomorphic family of half-rank subspaces has local retractions.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds I* (1968), §4(b),
Grassmannian graph coordinates (checked against source). -/
theorem localProjections_of_holomorphicFamily {E B : Type} {H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace B] [ChartedSpace E B]
    [IsManifold 𝓘(ℂ, E) ω B] [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {n : ℕ} (c : H ≃ₗ[ℂ] (Fin n → ℂ)) (P : B → Submodule ℂ H)
    (hn : ∀ x, n = Module.finrank ℂ (P x) + Module.finrank ℂ (P x))
    (hP : d1_IsHolomorphicFamilyOn E P Set.univ) :
    HasLocalProjections (E := E) (fun x ↦ (P x).map c.toLinearMap) := by
  intro x
  obtain ⟨W, hW, hxW, -, g, s, hs, hspan⟩ := hP x (Set.mem_univ _)
  let e := chartAt E x
  let D := e.target ∩ e.symm ⁻¹' W
  have hD : IsOpen D := e.symm.continuousOn.isOpen_inter_preimage e.open_target hW
  have he : e.symm (e x) = x := e.left_inv (mem_chart_source E x)
  have hxD : e x ∈ D := by
    refine ⟨e.map_source (mem_chart_source E x), ?_⟩
    change e.symm (e x) ∈ W
    simpa only [he] using hxW
  let t : Fin g → E → Fin n → ℂ := fun i z ↦ c (s i (e.symm z))
  let L := ((d1_coord H).symm.trans c).toLinearMap.toContinuousLinearMap
  have ht (i : Fin g) : ContDiffOn ℂ ω (t i) D := by
    have he' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm D :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).mono Set.inter_subset_left
    have hsi : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ H) → ℂ) ω
        (d1_coord H ∘ s i) W := hs i
    have hs' := (hsi.comp he' (fun _ hz ↦ hz.2)).contDiffOn
    have h := L.contDiff.comp_contDiffOn hs'
    change ContDiffOn ℂ ω (fun z ↦ ((d1_coord H).symm.trans c)
      (d1_coord H (s i (e.symm z)))) D at h
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, t] using h
  have hi : LinearIndependent ℂ (fun i ↦ t i (e x)) := by
    change LinearIndependent ℂ (c.toLinearMap ∘ fun i ↦ s i (e.symm (e x)))
    rw [he]
    exact (hspan x hxW).1.map' c.toLinearMap (LinearMap.ker_eq_bot_of_injective c.injective)
  have hg : Module.finrank ℂ (P x) = g := by
    rw [← (hspan x hxW).2, finrank_span_eq_card (hspan x hxW).1, Fintype.card_fin]
  have hng : n = g + g := by rw [hn x, hg]
  obtain ⟨U, hU, hxU, hUD, π, hπ, hrange⟩ := localProjection_of_chart_frame hng hD hxD t ht hi
  refine ⟨U, hU, hxU, hUD.trans Set.inter_subset_left, π, hπ, fun z hz ↦ ?_⟩
  have hmap : Submodule.span ℂ (Set.range fun i ↦ t i z) = (P (e.symm z)).map c.toLinearMap := by
    change Submodule.span ℂ (Set.range (c.toLinearMap ∘ fun i ↦ s i (e.symm z))) = _
    rw [Set.range_comp, ← Submodule.map_span c.toLinearMap, (hspan _ (hUD hz).2).2]
  change (π z).toLinearMap.range = (P (e.symm z)).map c.toLinearMap ∧
    ∀ v ∈ (P (e.symm z)).map c.toLinearMap, π z v = v
  rw [← hmap]
  exact hrange z hz

#print axioms localProjection_of_chart_frame
#print axioms localProjections_of_holomorphicFamily

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cFrameProjection
