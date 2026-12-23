module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAnalyticMaps

/-! # The vertical chart on the native scheme fibre

The local inverse lifts through the closed immersion of the scheme fibre. The resulting
chart and its inverse use the native analytic manifold structure of that fibre.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

variable {X M : Over (Spec ↧ℂ)}

/-- The scheme fibre over a complex point, with its structure morphism to the complex point.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
abbrev SchemeFibre (p : X ⟶ M) (σ : ComplexPoint M) : Over (Spec ↧ℂ) :=
  Over.mk (pullback.snd p.left σ.left)

/-- The map from a scheme fibre to the total scheme.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def fibreInclusion (p : X ⟶ M) (σ : ComplexPoint M) : SchemeFibre p σ ⟶ X :=
  Over.homMk (pullback.fst p.left σ.left) (by
    change pullback.fst p.left σ.left ≫ X.hom = pullback.snd p.left σ.left
    rw [← Over.w p, ← Category.assoc, pullback.condition, Category.assoc]
    have hσ : σ.left ≫ M.hom = 𝟙 _ := Over.w σ
    rw [hσ, Category.comp_id])

/-- The projection of a fibre point is its specified algebraic base point. -/
theorem fibre_lies_over (p : X ⟶ M) (σ : ComplexPoint M)
    (z : ComplexPoint (SchemeFibre p σ)) :
    Point.map p (Point.map (fibreInclusion p σ) z) = σ := by
  apply Over.OverMorphism.ext
  change (z.left ≫ pullback.fst p.left σ.left) ≫ p.left = σ.left
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hz : z.left ≫ pullback.snd p.left σ.left = 𝟙 _ := Over.w z
  rw [hz, Category.id_comp]

/-- The canonical inclusion from the native scheme fibre to the topological pullback.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def fibrePointInPullback {B : Type} [TopologicalSpace B] {p : X ⟶ M}
    {q : B → ComplexPoint M} (b : B) (z : ComplexPoint (SchemeFibre p (q b))) :
    AnalyticPullback p q :=
  ⟨(b, Point.map (fibreInclusion p (q b)) z), fibre_lies_over p (q b) z⟩

private def pointOfFibre {p : X ⟶ M} {σ : ComplexPoint M} (z : ComplexPoint X)
    (hz : Point.map p z = σ) : ComplexPoint (SchemeFibre p σ) :=
  let h : z.left ≫ p.left = σ.left := congrArg CommaMorphism.left hz
  Over.homMk (pullback.lift z.left (𝟙 _) (h.trans (Category.id_comp _).symm))
    (pullback.lift_snd _ _ _)

private theorem pointOfFibre_map {p : X ⟶ M} {σ : ComplexPoint M} (z : ComplexPoint X)
    (hz : Point.map p z = σ) : Point.map (fibreInclusion p σ) (pointOfFibre z hz) = z := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

variable [IsSeparated M.hom]

private instance fibreInclusion_isClosedImmersion (p : X ⟶ M) (σ : ComplexPoint M) :
    IsClosedImmersion (fibreInclusion p σ).left := by
  letI : IsClosedImmersion (σ.left ≫ M.hom) := by
    have hσ : σ.left ≫ M.hom = 𝟙 _ := Over.w σ
    rw [hσ]
    infer_instance
  letI : IsClosedImmersion σ.left := IsClosedImmersion.of_comp σ.left M.hom
  exact inferInstanceAs (IsClosedImmersion (pullback.fst p.left σ.left))

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {p : X ⟶ M} {q : B → ComplexPoint M} {r : ℕ}

local notation "P" => AnalyticPullback p q
local notation "V" => (Fin r → ℂ)

namespace ChartInput

/-- At a point in a sheet, its vertical coordinate is a chart on the native scheme fibre.
Both directions are holomorphic and the chart and inverse commute with the canonical
base-change inclusion on their domains.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source). -/
theorem fibreChart (D : ChartInput E p q r) (i : P) (b : B) (d : ℕ)
    [SmoothOfRelativeDimension d (SchemeFibre p (q b)).hom]
    [QuasiCompact (SchemeFibre p (q b)).hom] [IsSeparated (SchemeFibre p (q b)).hom]
    (z₀ : ComplexPoint (SchemeFibre p (q b))) (hz₀ : fibrePointInPullback b z₀ ∈ (D.sheet i).source) :
    ∃ c : OpenPartialHomeomorph (ComplexPoint (SchemeFibre p (q b))) V,
      c.source = fibrePointInPullback b ⁻¹' (D.sheet i).source ∧
      c.target = (fun v : V ↦ (b, v)) ⁻¹' (D.sheet i).target ∧ z₀ ∈ c.source ∧
      (∀ z ∈ c.source, D.sheet i (fibrePointInPullback b z) = (b, c z)) ∧
      (∀ v ∈ c.target, fibrePointInPullback b (c.symm v) = (D.sheet i).symm (b, v)) ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, V) ω c c.source ∧
      ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) ω c.symm c.target := by
  classical
  let F := SchemeFibre p (q b)
  let k := fibreInclusion p (q b)
  let incl : ComplexPoint F → P := fibrePointInPullback b
  let e := D.sheet i
  let slice : V → B × V := fun v ↦ (b, v)
  let U := incl ⁻¹' e.source
  let W := slice ⁻¹' e.target
  let forward : ComplexPoint F → V := fun z ↦ (e (incl z)).2
  have hslice : Continuous slice := continuous_const.prodMk continuous_id
  have hW : IsOpen W := e.open_target.preimage hslice
  have hemb := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion k).isEmbedding
  have hinc : Continuous incl := (continuous_const.prodMk hemb.continuous).subtype_mk _
  have hU : IsOpen U := e.open_source.preimage hinc
  have hinvbase : ∀ v ∈ W, (e.symm (slice v)).val.1 = b := by
    intro v hv
    rw [← D.over_base i _ (e.map_target hv), e.right_inv hv]
  let backward (v : V) : ComplexPoint F :=
    if hv : v ∈ W then
      pointOfFibre (e.symm (slice v)).val.2
        ((e.symm (slice v)).property.trans (congrArg q (hinvbase v hv)))
    else z₀
  have hforward : ∀ z ∈ U, e (incl z) = slice (forward z) :=
    fun z hz ↦ Prod.ext (D.over_base i _ hz) rfl
  have hbackward : ∀ v ∈ W, incl (backward v) = e.symm (slice v) := by
    intro v hv
    apply Subtype.ext
    refine Prod.ext (hinvbase v hv).symm ?_
    change Point.map k (backward v) = (e.symm (slice v)).val.2
    dsimp only [backward]
    rw [dif_pos hv]
    exact pointOfFibre_map _ _
  have hbc : ContinuousOn backward W := by
    intro v hv
    apply hemb.isInducing.continuousWithinAt_iff.2
    refine ((continuous_snd.continuousOn.comp (continuous_subtype_val.continuousOn.comp
      (e.continuousOn_symm.comp hslice.continuousOn (fun _ hw ↦ hw)) (mapsTo_univ _ _))
      (mapsTo_univ _ _)) v hv).congr ?_ ?_
    · exact fun w hw ↦ (congrArg (fun u : P ↦ u.val.2) (hbackward w hw))
    · exact congrArg (fun u : P ↦ u.val.2) (hbackward v hv)
  let c : OpenPartialHomeomorph (ComplexPoint F) V :=
    { toFun := forward
      invFun := backward
      source := U
      target := W
      map_source' := by
        intro z hz
        change slice (forward z) ∈ e.target
        rw [← hforward z hz]
        exact e.map_source hz
      map_target' := by
        intro v hv
        change incl (backward v) ∈ e.source
        rw [hbackward v hv]
        exact e.map_target hv
      left_inv' := by
        intro z hz
        apply hemb.injective
        have hw : forward z ∈ W := by
          change slice (forward z) ∈ e.target
          rw [← hforward z hz]
          exact e.map_source hz
        have h := hbackward (forward z) hw
        rw [← hforward z hz, e.left_inv hz] at h
        exact congrArg (fun u : P ↦ u.val.2) h
      right_inv' := by
        intro v hv
        exact congrArg Prod.snd (show e (incl (backward v)) = slice v by
          rw [hbackward v hv, e.right_inv hv])
      open_source := hU
      open_target := hW
      continuousOn_toFun := continuous_snd.continuousOn.comp
        (e.continuousOn.comp hinc.continuousOn (fun _ hz ↦ hz)) (mapsTo_univ _ _)
      continuousOn_invFun := hbc }
  letI : Smooth F.hom := SmoothOfRelativeDimension.smooth d F.hom
  letI : T2Space (ComplexPoint F) := f4_t2Space F
  letI : SecondCountableTopology (ComplexPoint F) := f4_secondCountable F
  let S := an_manifoldSpace (Fin d → ℂ) (ComplexPoint F)
  have hMF : an_IsHom S (f4_analytification F) id :=
    AnalytificationAn3.manifoldToF4_isHom F d _ _ _ _
  have hFM : an_IsHom (f4_analytification F) S id :=
    AnalytificationAn3.f4ToManifold_isHom F d _ _ _ _
  refine ⟨c, rfl, rfl, hz₀, hforward, hbackward, ?_, ?_⟩
  · have hk := anrem_isHom_comp S (f4_analytification F) (f4_analytification X) hMF
        (f4_map_isHom k)
    have hkv := anrem_isHom_comp (anrem_openSpace S isOpen_univ) S (f4_analytification X)
      (anrem_isHom_openSpace_val S isOpen_univ) hk
    have hb : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ω (fun z ↦ (incl z).val.1) univ :=
      contMDiffOn_const
    have h := D.read_contMDiffOn i incl isOpen_univ hb hkv
    rw [univ_inter] at h
    exact contMDiff_snd.comp_contMDiffOn h
  · letI : ChartedSpace (E × V) (B × V) := prodChartedSpace E B V V
    letI : IsManifold 𝓘(ℂ, E × V) ω (B × V) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod B V
    have hs : an_IsHom (an_manifoldSpace V V) (manifoldProduct E V B V) slice := by
      apply (an_manifold_isHom_iff slice).2
      rw [modelWithCornersSelf_prod]
      exact contMDiff_const.prodMk contMDiff_id
    have hs' := anrem_isHom_openSpace (an_manifoldSpace V V) (manifoldProduct E V B V) hs hW
      e.open_target (show MapsTo slice W e.target from fun _ hv ↦ hv)
    have hf := anrem_isHom_comp (anrem_openSpace (an_manifoldSpace V V) hW)
      (anrem_openSpace (manifoldProduct E V B V) e.open_target) (f4_analytification X)
      hs' (D.inverse_holomorphic i)
    have hcomp : (fun v : W ↦ Point.map k (backward v)) = fun v : W ↦ (e.symm (slice v)).val.2 :=
      funext fun v ↦ congrArg (fun u : P ↦ u.val.2) (hbackward v v.2)
    have hl := closedImmersion_lift_isHom (anrem_openSpace (an_manifoldSpace V V) hW)
      k (fun v : W ↦ backward v) (show an_IsHom _ _ (fun v : W ↦ Point.map k (backward v)) by
        rw [hcomp]
        exact hf)
    exact contMDiffOn_of_open_isHom (K := V) (L := Fin d → ℂ) hW backward
      (anrem_isHom_comp _ _ _ hl hFM)

end ChartInput

#print axioms fibreInclusion
#print axioms fibrePointInPullback
#print axioms ChartInput.fibreChart

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
