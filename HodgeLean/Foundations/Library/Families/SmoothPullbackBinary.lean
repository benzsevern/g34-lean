module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackSection
public import HodgeLean.Foundations.Library.Families.SmoothPullbackProductMaps

/-! # Relative binary morphisms in section coordinates

Pair the two points in the algebraic relative square and apply the algebraic morphism.
Shrink the coordinate domain so both inputs and the output are in the chosen chart.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff Topology MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas.ChartInput

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
  {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [IsSeparated M.hom] {p : X ⟶ M}
  [LocallyOfFiniteType (RelativeSquare p).hom] [QuasiCompact (RelativeSquare p).hom]
  [IsSeparated (RelativeSquare p).hom]
  {q : B → ComplexPoint M} {r : ℕ}

local notation "P" => AnalyticPullback p q
local notation "V" => (Fin r → ℂ)
local notation "IB" => 𝓘(ℂ, E)
local notation "IV" => 𝓘(ℂ, V)
local notation "IP" => 𝓘(ℂ, E × V)

/-- Two pullback points over the same parameter have the same algebraic base point. -/
theorem basePoint_eq {x y : P} (h : x.val.1 = y.val.1) :
    Point.map p x.val.2 = Point.map p y.val.2 := x.property.trans ((congrArg q h).trans y.property.symm)

/-- The structure map from the relative square to the algebraic base.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def relativeSquareBase (p : X ⟶ M) : RelativeSquare p ⟶ M :=
  Over.homMk (pullback.fst p.left p.left ≫ p.left) (by
    rw [Category.assoc, Over.w p]
    rfl)

theorem relativePair_over (x y : ComplexPoint X) (h : Point.map p x = Point.map p y) :
    Point.map (relativeSquareBase p) (relativePair p x y h) = Point.map p x := by
  apply Over.OverMorphism.ext
  change pullback.lift x.left y.left _ ≫ pullback.fst p.left p.left ≫ p.left = x.left ≫ p.left
  exact pullback.lift_fst_assoc _ _ _ p.left

/-- Apply an algebraic relative binary morphism to two pullback points over the same
parameter, by pairing them in the scheme-theoretic relative square.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def mapRelativeBinary (μ : RelativeSquare p ⟶ X) (hμ : μ ≫ p = relativeSquareBase p)
    (x y : P) (h : x.val.1 = y.val.1) : P :=
  ⟨(x.val.1, Point.map μ (relativePair p x.val.2 y.val.2 (basePoint_eq h))), by
    rw [← Point.map_comp_apply, hμ, relativePair_over]
    exact x.property⟩

/-- The relative diagonal pairs each point with itself.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
def relativeDiagonal (p : X ⟶ M) : X ⟶ RelativeSquare p :=
  let w : (𝟙 X.left) ≫ p.left = (𝟙 X.left) ≫ p.left := rfl
  Over.homMk (pullback.lift (𝟙 X.left) (𝟙 X.left) w) (by
    change pullback.lift (𝟙 X.left) (𝟙 X.left) w ≫ pullback.fst p.left p.left ≫ X.hom = X.hom
    exact (pullback.lift_fst_assoc _ _ w X.hom).trans (Category.id_comp _))

private theorem relativePair_diag (x : ComplexPoint X) :
    relativePair p x x rfl = x ≫ relativeDiagonal p := by
  have hf : (relativeDiagonal p).left ≫ pullback.fst p.left p.left = 𝟙 X.left :=
    pullback.lift_fst _ _ _
  have hs : (relativeDiagonal p).left ≫ pullback.snd p.left p.left = 𝟙 X.left :=
    pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (relativePair p x x rfl).left ≫ pullback.fst p.left p.left =
      (x.left ≫ (relativeDiagonal p).left) ≫ pullback.fst p.left p.left
    rw [Category.assoc, hf, Category.comp_id]
    exact pullback.lift_fst _ _ _
  · change (relativePair p x x rfl).left ≫ pullback.snd p.left p.left =
      (x.left ≫ (relativeDiagonal p).left) ≫ pullback.snd p.left p.left
    rw [Category.assoc, hs, Category.comp_id]
    exact pullback.lift_snd _ _ _

/-- If the algebraic operation on the diagonal of the section equals the section, its
action on the pullback fixes the pair of lifted section values.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
theorem mapRelativeBinary_section (μ : RelativeSquare p ⟶ X)
    (hμ : μ ≫ p = relativeSquareBase p)
    (s : M ⟶ X) (hs : s ≫ p = 𝟙 M)
    (h : s ≫ relativeDiagonal p ≫ μ = s) (b : B) :
    let z := pullbackSection (q := q) s hs b
    mapRelativeBinary μ hμ z z rfl = z := by
  intro z
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change Point.map μ (relativePair p (Point.map s (q b)) (Point.map s (q b)) rfl) =
    Point.map s (q b)
  rw [relativePair_diag]
  change (((q b) ≫ s) ≫ relativeDiagonal p) ≫ μ = (q b) ≫ s
  rw [Category.assoc, Category.assoc, h]

/-- A relative morphism fixing the section pair gives an analytic vertical germ at the
two zero coordinates. Eventually the two input points and the returned coordinate are
in the chart, and evaluating the chart at that coordinate is exactly the algebraic
relative operation on the two points.
Source: SGA 1 (1971), Exposé XII, §§1.2, 3 (checked against source), and analytic
composition in product charts. -/
theorem exists_binaryGerm (D : ChartInput E p q r) (μ : RelativeSquare p ⟶ X)
    (hμ : μ ≫ p = relativeSquareBase p) (b : B)
    (c : OpenPartialHomeomorph (B × V) P)
    (hzero : (b, 0) ∈ c.source)
    (hcbase : ∀ z ∈ c.source, (c z).val.1 = z.1)
    (hfix : mapRelativeBinary μ hμ (c (b, 0)) (c (b, 0)) rfl = c (b, 0))
    (hc : letI := D.chartedSpace; ContMDiffOn ((IB).prod IV) IP ω c c.source)
    (hcs : letI := D.chartedSpace; ContMDiffOn IP ((IB).prod IV) ω c.symm c.target) :
    ∃ g : B × (V × V) → V,
      ContMDiffAt ((IB).prod 𝓘(ℂ, V × V)) IV ω g (b, (0, 0)) ∧
      ∀ᶠ z in 𝓝 (b, ((0 : V), (0 : V))),
        ∃ (h₁ : (z.1, z.2.1) ∈ c.source) (h₂ : (z.1, z.2.2) ∈ c.source),
          (z.1, g z) ∈ c.source ∧
          c (z.1, g z) =
            mapRelativeBinary μ hμ (c (z.1, z.2.1)) (c (z.1, z.2.2))
              ((hcbase _ h₁).trans (hcbase _ h₂).symm) := by
  classical
  letI := D.chartedSpace
  letI := D.isManifold
  letI := (f4_analytification X).t2Space
  letI := (f4_analytification X).secondCountable
  letI : SecondCountableTopology P :=
    (Topology.IsInducing.subtypeVal
      (t := {x : B × ComplexPoint X | Point.map p x.2 = q x.1})).secondCountableTopology
  letI : ChartedSpace (E × (V × V)) (B × (V × V)) := prodChartedSpace E B (V × V) (V × V)
  letI : IsManifold 𝓘(ℂ, E × (V × V)) ω (B × (V × V)) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B (V × V)
  let N := B × (V × V)
  let IN := 𝓘(ℂ, E × (V × V))
  have hmodel : IN = (IB).prod 𝓘(ℂ, V × V) := modelWithCornersSelf_prod
  let l : N → B × V := fun z ↦ (z.1, z.2.1)
  let u : N → B × V := fun z ↦ (z.1, z.2.2)
  let W := l ⁻¹' c.source ∩ u ⁻¹' c.source
  have hl : ContMDiff IN ((IB).prod IV) ω l := by
    rw [hmodel]
    exact contMDiff_fst.prodMk
      ((ContinuousLinearMap.fst ℂ V V).contDiff.contMDiff.comp contMDiff_snd)
  have hu : ContMDiff IN ((IB).prod IV) ω u := by
    rw [hmodel]
    exact contMDiff_fst.prodMk
      ((ContinuousLinearMap.snd ℂ V V).contDiff.contMDiff.comp contMDiff_snd)
  have hW : IsOpen W := (c.open_source.preimage hl.continuous).inter
    (c.open_source.preimage hu.continuous)
  let R := anrem_openSpace (an_manifoldSpace (E × (V × V)) N) hW
  let S := an_manifoldSpace (E × V) P
  have ha : an_IsHom R S (fun z : W ↦ c (l z)) :=
    open_isHom_of_contMDiffOn (K := E × (V × V)) (L := E × V) hW (c ∘ l)
      (hc.comp hl.contMDiffOn (fun _ hz ↦ hz.1))
  have hb : an_IsHom R S (fun z : W ↦ c (u z)) :=
    open_isHom_of_contMDiffOn (K := E × (V × V)) (L := E × V) hW (c ∘ u)
      (hc.comp hu.contMDiffOn (fun _ hz ↦ hz.2))
  have hpair (z : W) : (c (l z)).val.1 = (c (u z)).val.1 :=
    (hcbase _ z.2.1).trans (hcbase _ z.2.2).symm
  have h := relativePair_isHom R p (fun z : W ↦ (c (l z)).val.2) (fun z : W ↦ (c (u z)).val.2)
    (fun z ↦ basePoint_eq (hpair z))
    (anrem_isHom_comp R S _ ha D.totalPoint_isHom)
    (anrem_isHom_comp R S _ hb D.totalPoint_isHom)
  let m (z : N) : P :=
    if hz : z ∈ W then mapRelativeBinary μ hμ (c (l z)) (c (u z)) (hpair ⟨z, hz⟩)
    else c (b, 0)
  have hmW (z : W) : m z = mapRelativeBinary μ hμ (c (l z)) (c (u z)) (hpair z) := dif_pos z.2
  have hmover (z : N) (hz : z ∈ W) : (m z).val.1 = z.1 := by
    rw [hmW ⟨z, hz⟩]
    exact hcbase _ hz.1
  have hcomp : an_IsHom R (f4_analytification X) (fun z : W ↦ (m z).val.2) := by
    have heq : (fun z : W ↦ (m z).val.2) = fun z : W ↦
        Point.map μ (relativePair p (c (l z)).val.2 (c (u z)).val.2 (basePoint_eq (hpair z))) :=
      funext fun z ↦ congrArg (fun w : P ↦ w.val.2) (hmW z)
    rw [heq]
    exact anrem_isHom_comp _ (f4_analytification (RelativeSquare p)) _ (g := Point.map μ)
      h (f4_map_isHom μ)
  have hmb : ContMDiffOn IN IB ω (fun z ↦ (m z).val.1) W := by
    have hh : ContMDiffOn IN IB ω Prod.fst W := by
      rw [hmodel]
      exact contMDiffOn_fst
    exact hh.congr hmover
  have hm := D.write_contMDiffOn m hW hmb hcomp
  let z₀ : N := (b, (0, 0))
  have hz₀ : z₀ ∈ W := ⟨hzero, hzero⟩
  have hm₀ : m z₀ = c (b, 0) := (hmW ⟨z₀, hz₀⟩).trans hfix
  have hm₀' : m z₀ ∈ c.target := hm₀.symm ▸ c.map_source hzero
  have hnear : W ∩ m ⁻¹' c.target ∈ 𝓝 z₀ :=
    inter_mem (hW.mem_nhds hz₀) ((hm.contMDiffAt (hW.mem_nhds hz₀)).continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds hm₀'))
  let g : N → V := fun z ↦ (c.symm (m z)).2
  have hg : ContMDiffAt IN IV ω g z₀ :=
    ((hcs.contMDiffAt (c.open_target.mem_nhds hm₀')).comp z₀
      (hm.contMDiffAt (hW.mem_nhds hz₀))).snd
  refine ⟨g, ?_, ?_⟩
  · simpa only [IN, modelWithCornersSelf_prod] using hg
  · filter_upwards [hnear] with z hz
    have heq : (z.1, g z) = c.symm (m z) := by
      refine Prod.ext ?_ rfl
      have hsrc := c.map_target hz.2
      rw [← hcbase _ hsrc, c.right_inv hz.2, hmover z hz.1]
    refine ⟨hz.1.1, hz.1.2, heq.symm ▸ c.map_target hz.2, ?_⟩
    rw [heq, c.right_inv hz.2]
    exact hmW ⟨z, hz.1⟩

#print axioms mapRelativeBinary_section
#print axioms exists_binaryGerm

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas.ChartInput
