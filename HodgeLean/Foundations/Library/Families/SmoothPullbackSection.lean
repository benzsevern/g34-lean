module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAtlasMaps

/-! # A pullback chart centred along a section

Translate the vertical coordinate by the regular section's holomorphic coordinate function.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas.ChartInput

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
  {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
  {p : X ⟶ M} {q : B → ComplexPoint M} {r : ℕ}

local notation "P" => AnalyticPullback p q
local notation "V" => (Fin r → ℂ)
local notation "IB" => 𝓘(ℂ, E)
local notation "IV" => 𝓘(ℂ, V)
local notation "IP" => 𝓘(ℂ, E × V)

variable (D : ChartInput E p q r)

/-- The section of the topological pullback induced by an algebraic section.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def pullbackSection (s : M ⟶ X) (hs : s ≫ p = 𝟙 M) (b : B) : P :=
  ⟨(b, Point.map s (q b)), by rw [← Point.map_comp_apply, hs]; rfl⟩

/-- The pulled back algebraic section is holomorphic on the parameter manifold.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source), and analytic composition. -/
theorem section_contMDiff (s : M ⟶ X) (hs : s ≫ p = 𝟙 M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q) :
    letI := D.chartedSpace
    ContMDiff IB IP ω (pullbackSection (q := q) s hs) := by
  let g : B → P := pullbackSection s hs
  have h := anrem_isHom_comp _ _ _ hq (f4_map_isHom s)
  have hg := anrem_isHom_comp _ _ _
    (anrem_isHom_openSpace_val (an_manifoldSpace E B) isOpen_univ) h
  letI := D.chartedSpace
  exact contMDiffOn_univ.mp (D.write_contMDiffOn g isOpen_univ contMDiffOn_id hg)

private def verticalTranslation {U : Set B} (hU : IsOpen U) (t : B → V)
    (ht : ContinuousOn t U) : OpenPartialHomeomorph (B × V) (B × V) where
  toFun z := (z.1, z.2 - t z.1)
  invFun z := (z.1, z.2 + t z.1)
  source := Prod.fst ⁻¹' U
  target := Prod.fst ⁻¹' U
  map_source' := fun _ hz ↦ hz
  map_target' := fun _ hz ↦ hz
  left_inv' := fun z _ ↦ Prod.ext rfl (sub_add_cancel z.2 (t z.1))
  right_inv' := fun z _ ↦ Prod.ext rfl (add_sub_cancel_right z.2 (t z.1))
  open_source := hU.preimage continuous_fst
  open_target := hU.preimage continuous_fst
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.sub (ht.comp continuous_fst.continuousOn (fun _ hz ↦ hz)))
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.add (ht.comp continuous_fst.continuousOn (fun _ hz ↦ hz)))

/-- Over a smaller open neighbourhood of the base point, subtract the section value from the
vertical coordinate. The resulting local chart and its inverse are analytic, and its inverse
at vertical zero is exactly the pulled back section.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source), and analytic composition
with fibrewise translation. -/
theorem exists_sectionChart (s : M ⟶ X) (hs : s ≫ p = 𝟙 M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q) (b₀ : B) :
    letI := D.chartedSpace
    ∃ (U : Opens B) (_ : b₀ ∈ U) (c : OpenPartialHomeomorph (B × V) P),
      (∀ b ∈ U, (b, 0) ∈ c.source ∧ c (b, 0) = pullbackSection s hs b) ∧
      (∀ z ∈ c.source, (c z).val.1 = z.1) ∧
      ContMDiffOn ((IB).prod IV) IP ω c c.source ∧
      ContMDiffOn IP ((IB).prod IV) ω c.symm c.target := by
  letI := D.chartedSpace
  let g : B → P := pullbackSection s hs
  let i := g b₀
  let e := D.sheet i
  let t : B → V := fun b ↦ (e (g b)).2
  let U := g ⁻¹' e.source
  have hg := D.section_contMDiff s hs hq
  have hU : IsOpen U := e.open_source.preimage hg.continuous
  have hread := (D.sheet_contMDiffOn i).comp hg.contMDiffOn
    (show MapsTo g U e.source from fun _ hb ↦ hb)
  have ht : ContMDiffOn IB IV ω t U :=
    contMDiff_snd.comp_contMDiffOn hread
  let τ := verticalTranslation hU t ht.continuousOn
  let c := τ.symm.trans e.symm
  let W : Set (B × V) := Prod.fst ⁻¹' U
  have hf : ContMDiffOn ((IB).prod IV) IB ω (@Prod.fst B V) W := contMDiffOn_fst
  have hv : ContMDiffOn ((IB).prod IV) IV ω (@Prod.snd B V) W := contMDiffOn_snd
  have ht' : ContMDiffOn ((IB).prod IV) IV ω (t ∘ Prod.fst) W :=
    ht.comp hf (fun _ hz ↦ hz)
  have hτ : ContMDiffOn ((IB).prod IV) ((IB).prod IV) ω τ τ.source :=
    hf.prodMk (hv.sub ht')
  have hτ' : ContMDiffOn ((IB).prod IV) ((IB).prod IV) ω τ.symm τ.target :=
    hf.prodMk (hv.add ht')
  refine ⟨⟨U, hU⟩, D.mem_source i, c, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have hgb : g b ∈ e.source := hb
    have hb' : τ.symm (b, 0) = e (g b) := by
      change (b, 0 + t b) = e (g b)
      exact Prod.ext (D.over_base i _ hgb).symm (zero_add _)
    have hmem : τ.symm (b, 0) ∈ e.target := by
      rw [hb']
      exact e.map_source hgb
    exact ⟨⟨hb, hmem⟩, by
      change e.symm (τ.symm (b, 0)) = g b
      rw [hb', e.left_inv hgb]⟩
  · intro z hz
    have hmem : τ.symm z ∈ e.target := hz.2
    change (e.symm (τ.symm z)).val.1 = z.1
    calc
      _ = (e (e.symm (τ.symm z))).1 := (D.over_base i _ (e.map_target hmem)).symm
      _ = (τ.symm z).1 := congrArg Prod.fst (e.right_inv hmem)
      _ = z.1 := rfl
  · exact (D.sheet_symm_contMDiffOn i).comp (hτ'.mono fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2)
  · exact hτ.comp ((D.sheet_contMDiffOn i).mono fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2)

#print axioms section_contMDiff
#print axioms exists_sectionChart

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas.ChartInput
