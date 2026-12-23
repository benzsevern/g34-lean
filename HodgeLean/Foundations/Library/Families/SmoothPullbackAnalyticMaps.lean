module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.HolomorphicInverse

/-! # Analytic maps to the native fibre

Closed immersion descent transfers analytic maps to the fibre itself, with its own
analytic structure.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- Holomorphicity into a reduced complex analytic space is local on the source.
Source: SGA 1 (1971), Exposé XII, §1.1 (checked against source). -/
theorem isHom_of_open_cover {N : Type} [TopologicalSpace N] (S : an_ReducedSpace N)
    {Y : Type} [TopologicalSpace Y] (T : an_ReducedSpace Y)
    (f : N → Y) (hc : Continuous f)
    (hloc : ∀ x, ∃ (U : Set N) (hU : IsOpen U), x ∈ U ∧
      an_IsHom (anrem_openSpace S hU) T (fun y : U ↦ f y)) :
    an_IsHom S T f := by
  refine ⟨hc, fun V hV g hg ↦ ?_⟩
  apply AlgebraicGeometry.SingularCycles.holFun_of_local S
  intro x
  obtain ⟨U, hU, hx, h⟩ := hloc x
  let W : Set U := (fun y : U ↦ f y) ⁻¹' V
  have hW : IsOpen W := hV.preimage h.1
  have hsub : (Subtype.val '' W : Set N) ⊆ f ⁻¹' V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  refine ⟨Subtype.val '' W, hsub, hU.isOpenMap_subtype_val W hW, ⟨⟨x, hx⟩, x.2, rfl⟩, ?_⟩
  have hh := anrem_isHolFun_of_openSpace S hU (h.2 V hV g hg)
  convert hh using 2 with y
  apply congrArg g
  apply Subtype.ext
  change f y.val = f y.2.choose.val
  rw [y.2.choose_spec.2]

/-- A continuous map into a closed subscheme is holomorphic if its composite with the
closed immersion is holomorphic.
Source: SGA 1 (1971), Exposé XII, §1.1(a) (checked against source). -/
theorem closedImmersion_lift_isHom
    {N : Type} [TopologicalSpace N] (S : an_ReducedSpace N)
    {Z X : Over (Spec ↧ℂ)} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (f : N → ComplexPoint Z)
    (hf : an_IsHom S (f4_analytification X) (Point.map i ∘ f)) :
    an_IsHom S (f4_analytification Z) f := by
  have hi := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion i).isEmbedding.isInducing
  have hc : Continuous f := hi.continuous_iff.2 hf.1
  refine ⟨hc, fun U hU g hg ↦ ?_⟩
  apply AlgebraicGeometry.SingularCycles.holFun_of_local S
  intro x
  obtain ⟨V, hV, hx, G, hG, heq⟩ :=
    (f4_closedImmersion_isHolFun_iff i hU g).mp hg ⟨f x, x.2⟩
  let W := f ⁻¹' U ∩ (Point.map i ∘ f) ⁻¹' V
  refine ⟨W, inter_subset_left, (hU.preimage hc).inter (hV.preimage hf.1), ⟨x.2, hx⟩, ?_⟩
  have h := anrem_isHolFun_restrict S
    (show W ⊆ (Point.map i ∘ f) ⁻¹' V from inter_subset_right) (hf.2 V hV G hG)
  convert h using 2 with y
  exact heq ⟨f y, y.2.1⟩ y.2.2

/-- A holomorphic map from an open part of a manifold to another manifold
is analytic there in the manifold calculus.
Source: SGA 1 (1971), Exposé XII, §1 (checked against source), and analytic composition. -/
theorem contMDiffOn_of_open_isHom
    {K L N Y : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace K N] [IsManifold 𝓘(ℂ, K) ω N]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace L Y] [IsManifold 𝓘(ℂ, L) ω Y]
    {U : Set N} (hU : IsOpen U) (f : N → Y)
    (hf : an_IsHom (anrem_openSpace (an_manifoldSpace K N) hU) (an_manifoldSpace L Y)
      (fun x : U ↦ f x)) :
    ContMDiffOn 𝓘(ℂ, K) 𝓘(ℂ, L) ω f U := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target]
  refine ⟨(continuousOn_iff_continuous_domRestrict.mpr hf.1).continuousAt (hU.mem_nhds hx), ?_⟩
  let e := chartAt L (f x)
  let F := an_coord L ∘ e
  let W := U ∩ f ⁻¹' e.source
  have hfc := (continuousOn_iff_continuous_domRestrict.mpr hf.1).continuousAt (hU.mem_nhds hx)
  have hxW : W ∈ 𝓝 x := inter_mem (hU.mem_nhds hx)
    (hfc.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source L (f x))))
  have hF : ContMDiffOn 𝓘(ℂ, K) 𝓘(ℂ, Fin (Module.finrank ℂ L) → ℂ) ω (F ∘ f) W := by
    apply contMDiffOn_pi_module_iff.mpr
    intro j
    have hΦ : ContMDiffOn 𝓘(ℂ, L) 𝓘(ℂ, Fin (Module.finrank ℂ L) → ℂ) ω F e.source :=
      (an_coord L).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_chart (I := 𝓘(ℂ, L)))
    have hΦj := contMDiffOn_pi_module_iff.mp hΦ j
    exact contMDiffOn_pullback_holFun (K := K) (f := f) (an_manifoldSpace L Y) hU hf
      e.open_source _ ((an_manifold_isHolFun_iff _ e.open_source).2 hΦj)
  have h := (an_coord L).symm.contDiff.contMDiff.contMDiffAt.comp x (hF.contMDiffAt hxW)
  simpa only [F, e, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply,
    extChartAt_coe, modelWithCornersSelf_coe, id_eq] using h

/-- Analyticity on an open part of a manifold yields a holomorphic map of the
corresponding open analytic space.
Source: SGA 1 (1971), Exposé XII, §1.1 (checked against source), and analytic composition. -/
theorem open_isHom_of_contMDiffOn
    {K L N Y : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace K N] [IsManifold 𝓘(ℂ, K) ω N]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace L Y] [IsManifold 𝓘(ℂ, L) ω Y]
    {U : Set N} (hU : IsOpen U) (f : N → Y)
    (hf : ContMDiffOn 𝓘(ℂ, K) 𝓘(ℂ, L) ω f U) :
    an_IsHom (anrem_openSpace (an_manifoldSpace K N) hU) (an_manifoldSpace L Y)
      (fun x : U ↦ f x) := by
  classical
  refine ⟨continuousOn_iff_continuous_domRestrict.mp hf.continuousOn, fun V hV g hg ↦ ?_⟩
  let G (y : Y) := if hy : y ∈ V then g ⟨y, hy⟩ else 0
  have hG : (an_manifoldSpace L Y).IsHolFun (fun y : V ↦ G y) := by
    have heq : (fun y : V ↦ G y) = g := funext fun y ↦ dif_pos y.2
    rwa [heq]
  let W := U ∩ f ⁻¹' V
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU hV
  have hh : ContMDiffOn 𝓘(ℂ, K) 𝓘(ℂ, ℂ) ω (G ∘ f) W :=
    ((an_manifold_isHolFun_iff G hV).1 hG).comp
      (hf.mono inter_subset_left) (fun _ hx ↦ hx.2)
  have h := anrem_isHolFun_openSpace (an_manifoldSpace K N) hU
    ((an_manifold_isHolFun_iff _ hW).2 hh)
  have hsub : (fun x : U ↦ f x) ⁻¹' V ⊆ Subtype.val ⁻¹' W :=
    fun x hx ↦ ⟨x.2, hx⟩
  have h' := anrem_isHolFun_restrict (anrem_openSpace (an_manifoldSpace K N) hU) hsub h
  convert h' using 2 with x
  have hx : f x.val.val ∈ V := x.2
  change g ⟨f x.val.val, hx⟩ = G (f x.val.val)
  dsimp only [G]
  rw [dif_pos hx]

#print axioms isHom_of_open_cover
#print axioms open_isHom_of_contMDiffOn
#print axioms closedImmersion_lift_isHom
#print axioms contMDiffOn_of_open_isHom

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
