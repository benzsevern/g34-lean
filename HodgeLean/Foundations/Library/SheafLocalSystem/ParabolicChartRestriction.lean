module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFiberRestriction
public import HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen

@[expose] public section

/-!
# A parabolic chart as a cartesian square of open embeddings (chain C foundation for unit C11)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473 (`R¹π̄_*(j_*L′)` is a local system on `B`).
Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (locally on `S` there is a
homeomorphism `X ≅ X_0 × S` carrying `D` to `D_0 × S`; "it follows immediately that `W` is a local system";
checked against source).

For chart data `C : ParabolicChartData π D s` (a homeomorphism `φ : π⁻¹(V) ≅ V × Z` over an open connected
`V ∋ s`):

* `chartEmbedding : V × Z → X`, `p ↦ φ⁻¹(p)`, an open embedding (`isOpenEmbedding_chartEmbedding`) with image
  `π⁻¹(V)` (`range_chartEmbedding`);
* `chartBase : V × Z → V`, `chartModel : V × Z → Z` the projections, `baseInclusion : V → S`;
* `chartEmbedding_comp`: the square `chartEmbedding ≫ π = chartBase ≫ baseInclusion` commutes, and `chartBase` is
  proper and separated (`isProperMap_chartBase`, `isSeparatedMap_chartBase`), so
  `HigherDirectImageOpen.higherDirectImageOpenIso` applies to it: `R^q π_*` restricted to `V` is `R^q chartBase_*`
  of the restriction along `chartEmbedding` (chain C items (a) and (b′) at once);
* `ParabolicChart.chartMor : chartModel⁻¹(j_*𝒱_Z) ⟶ chartEmbedding⁻¹(j_*𝒱)`, the family version of
  `ParabolicChart.fiberMor`: adjoint to the extension `extNat` of flat sections through the chart, read on
  `chartEmbedding(V × W') = chartOpen W'` (`chartEmbedding_functor_map_eq`);
* `ParabolicChart.isIso_chartMor` (chain C item (c)): over a locally path-connected base, `chartMor` is an
  isomorphism. At a point `p = (v, z)` its stalk map is computed on induced sections (`stalk_chartMor`) and reduces
  to the two fibre lemmas `germ_eq_zero_of_germ_extNat`, `exists_extNat_germ` of the chart re-centred at `v`
  (`recentre`, the same data with centre `v`; `recentre_fiberIso_chartFiberPoint`);
* `germ_bijective_of_chart_steps`: the germ statement of unit C11 at `s`
  (`ParabolicLocalSystemProofs.parabolicHigherDirectImage_germ_bijective_aux`) from two explicit inputs: the slice
  identification `chartEmbedding⁻¹(j_*𝒱) ≅ chartModel⁻¹(j_*𝒱_Z)` (chain C item (c)) and bijectivity of the germ maps
  over `V` of `R^q chartBase_*(chartModel⁻¹(j_*𝒱_Z))` (chain C item (d)).
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite Stacks.Topology HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace ParabolicChartData

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {π : C(X, S)} {D : Set X} {s : S}

/-- The chart embedding `V × Z → X`, `p ↦ φ⁻¹(p)`.
Source: `ParabolicChartData.φ`; Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (checked against
source). -/
def chartEmbedding (C : ParabolicChartData π D s) : TopCat.of (↥C.V × C.Z) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun p ↦ ((C.φ.symm p : ↥(π ⁻¹' (C.V : Set S))) : X),
    continuous_subtype_val.comp C.φ.symm.continuous⟩

/-- The projection `V × Z → V` of a chart.
Source: Mathlib `continuous_fst`. -/
def chartBase (C : ParabolicChartData π D s) : TopCat.of (↥C.V × C.Z) ⟶ TopCat.of ↥C.V :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The projection `V × Z → Z` of a chart.
Source: Mathlib `continuous_snd`. -/
def chartModel (C : ParabolicChartData π D s) : TopCat.of (↥C.V × C.Z) ⟶ TopCat.of C.Z :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The inclusion `V → S` of the base of a chart.
Source: Mathlib `continuous_subtype_val`. -/
def baseInclusion (C : ParabolicChartData π D s) : TopCat.of ↥C.V ⟶ TopCat.of S :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The chart embedding is an open embedding.
Source: Mathlib `IsOpen.isOpenEmbedding_subtypeVal`, `Homeomorph.isOpenEmbedding`. -/
theorem isOpenEmbedding_chartEmbedding (C : ParabolicChartData π D s) :
    IsOpenEmbedding C.chartEmbedding :=
  (C.V.isOpen.preimage π.continuous).isOpenEmbedding_subtypeVal.comp C.φ.symm.isOpenEmbedding

/-- The inclusion of the base of a chart is an open embedding.
Source: Mathlib `IsOpen.isOpenEmbedding_subtypeVal`. -/
theorem isOpenEmbedding_baseInclusion (C : ParabolicChartData π D s) :
    IsOpenEmbedding C.baseInclusion :=
  C.V.isOpen.isOpenEmbedding_subtypeVal

/-- The chart square commutes: `π ∘ φ⁻¹ = val ∘ pr_V`.
Source: `ParabolicChartData.fst_φ`. -/
theorem chartEmbedding_comp (C : ParabolicChartData π D s) :
    C.chartEmbedding ≫ TopCat.ofHom π = C.chartBase ≫ C.baseInclusion := by
  ext p
  have h := C.fst_φ (C.φ.symm p)
  rw [C.φ.apply_symm_apply] at h
  exact h.symm

/-- The chart embedding has image `π⁻¹(V)`.
Source: `ParabolicChartData.φ`. -/
theorem range_chartEmbedding (C : ParabolicChartData π D s) :
    Set.range C.chartEmbedding = (TopCat.ofHom π) ⁻¹' Set.range C.baseInclusion := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, (ConcreteCategory.congr_hom C.chartEmbedding_comp p).symm⟩
  · rintro ⟨v, hv⟩
    have hx : π x ∈ (C.V : Set S) := by
      have : (v : S) = π x := hv
      rw [← this]
      exact v.2
    refine ⟨C.φ ⟨x, hx⟩, ?_⟩
    show ((C.φ.symm (C.φ ⟨x, hx⟩) : ↥(π ⁻¹' (C.V : Set S))) : X) = x
    rw [C.φ.symm_apply_apply]

/-- The base projection of a chart is proper (the model fibre is compact).
Source: Mathlib `isProperMap_fst_of_compactSpace`. -/
theorem isProperMap_chartBase (C : ParabolicChartData π D s) :
    IsProperMap (C.chartBase.hom : ↥C.V × C.Z → ↥C.V) :=
  isProperMap_fst_of_compactSpace

/-- The base projection of a chart is separated (the model fibre is Hausdorff).
Source: Mathlib `t2_separation`. -/
theorem isSeparatedMap_chartBase (C : ParabolicChartData π D s) :
    IsSeparatedMap (C.chartBase.hom : ↥C.V × C.Z → ↥C.V) := by
  intro p₁ p₂ he hne
  have hz : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext he h)
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation hz
  refine ⟨Prod.snd ⁻¹' A, Prod.snd ⁻¹' B, hA.preimage continuous_snd, hB.preimage continuous_snd, hpA, hpB,
    hAB.preimage _⟩

/-- The image of the whole base under its inclusion is `V`.
Source: Mathlib `Subtype.range_coe`. -/
theorem baseInclusion_functor_top (C : ParabolicChartData π D s) :
    C.isOpenEmbedding_baseInclusion.functor.obj ⊤ = C.V := by
  ext z
  constructor
  · rintro ⟨v, -, rfl⟩
    exact v.2
  · intro hz
    exact ⟨⟨z, hz⟩, trivial, rfl⟩

end ParabolicChartData

namespace ParabolicChart

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {π : C(X, S)} {D : Set X}
  {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S} (C : ParabolicChart π D 𝒱 s)

/-- The image of `V × W'` under the chart embedding is `chartOpen W' = φ⁻¹(V × W')`.
Source: `ParabolicChartData.φ`. -/
theorem chartEmbedding_functor_map_eq (W' : Opens C.Z) :
    C.isOpenEmbedding_chartEmbedding.functor.obj ((Opens.map C.chartModel).obj W') = C.chartOpen W' := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(C.φ.symm p).2, ?_⟩
    show (C.φ (C.φ.symm p)).2 ∈ W'
    rw [C.φ.apply_symm_apply]
    exact hp
  · rintro ⟨h, hx⟩
    refine ⟨C.φ ⟨x, h⟩, hx, ?_⟩
    show ((C.φ.symm (C.φ ⟨x, h⟩) : ↥(π ⁻¹' (C.V : Set S))) : X) = x
    rw [C.φ.symm_apply_apply]

/-- The extension of flat sections through the chart, as a morphism from `j_*𝒱_Z` to the direct image along
`chartModel` of `chartEmbedding⁻¹(j_*𝒱)`.
Source: `ParabolicChart.extNat`; `chartEmbedding_functor_map_eq`. -/
noncomputable def chartNat :
    (complementPushforward C.DZ C.𝒱Z).obj ⟶
      ((TopCat.SheafCohomology.sheafPushforward C.chartModel).obj
        ((openRestriction C.isOpenEmbedding_chartEmbedding).obj (complementPushforward D 𝒱))).obj :=
  C.extNat ≫
    { app := fun W' ↦ (complementPushforward D 𝒱).obj.map
        (homOfLE (le_of_eq (C.chartEmbedding_functor_map_eq W'.unop))).op
      naturality := fun _ _ _ ↦ presheaf_map_comp_eq (complementPushforward D 𝒱).obj _ _ _ _ }

/-- The comparison morphism `chartModel⁻¹(j_*𝒱_Z) ⟶ chartEmbedding⁻¹(j_*𝒱)` of sheaves on `V × Z`, the family version
of `ParabolicChart.fiberMor`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (adjoint of `chartNat`). -/
noncomputable def chartMor :
    (sheafPullback C.chartModel).obj (complementPushforward C.DZ C.𝒱Z) ⟶
      (openRestriction C.isOpenEmbedding_chartEmbedding).obj (complementPushforward D 𝒱) :=
  ((TopCat.SheafCohomology.pullbackAdjunction C.chartModel).homEquiv _ _).symm
    (ObjectProperty.homMk C.chartNat)

/-- `chartMor` on the section of `chartModel⁻¹(j_*𝒱_Z)` induced by a section is `chartNat`.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_unit`; ported Stacks `Stacks.Topology.ambientSection_eq_unit`. -/
theorem chartMor_ambientSection (W' : Opens C.Z)
    (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W'))) :
    C.chartMor.hom.app (op ((Opens.map C.chartModel).obj W'))
        (Stacks.Topology.ambientSection C.chartModel (complementPushforward C.DZ C.𝒱Z)
          (le_refl _) t) = C.chartNat.app (op W') t := by
  have hu := Stacks.Topology.ambientSection_eq_unit C.chartModel
    (complementPushforward C.DZ C.𝒱Z) W'
  have h := (TopCat.SheafCohomology.pullbackAdjunction C.chartModel).homEquiv_unit
    (complementPushforward C.DZ C.𝒱Z) _ C.chartMor
  rw [chartMor, Equiv.apply_symm_apply] at h
  have h2 := congrArg (fun φ ↦ φ.hom.app (op W') t) h
  simp only at h2
  rw [hu]
  exact h2.symm

/-- A point of `V × Z` over `W'` maps into `chartOpen W'`.
Source: `chartEmbedding_functor_map_eq`. -/
theorem chartEmbedding_mem_chartOpen (W' : Opens C.Z) (p : ↥C.V × C.Z)
    (hp : p ∈ (Opens.map C.chartModel).obj W') : C.chartEmbedding p ∈ C.chartOpen W' := by
  rw [← C.chartEmbedding_functor_map_eq W']
  exact ⟨p, hp, rfl⟩

/-- The stalk of `chartEmbedding⁻¹(j_*𝒱)` at `p` is the stalk of `j_*𝒱` at `chartEmbedding p`.
Source: Mathlib `AlgebraicGeometry.PresheafedSpace.restrictStalkIso`. -/
noncomputable def chartStalkIso (p : ↥C.V × C.Z) :
    TopCat.Presheaf.stalk ((openRestriction C.isOpenEmbedding_chartEmbedding).obj
        (complementPushforward D 𝒱)).obj p ≅
      TopCat.Presheaf.stalk (complementPushforward D 𝒱).obj (C.chartEmbedding p) :=
  AlgebraicGeometry.PresheafedSpace.restrictStalkIso
    (⟨TopCat.of X, (complementPushforward D 𝒱).obj⟩ : AlgebraicGeometry.PresheafedSpace AddCommGrpCat.{0})
    C.isOpenEmbedding_chartEmbedding p

/-- `chartStalkIso` on germs.
Source: Mathlib `AlgebraicGeometry.PresheafedSpace.restrictStalkIso_inv_eq_germ`. -/
theorem chartStalkIso_inv_germ (W : Opens (↥C.V × C.Z)) (p : ↥C.V × C.Z) (hp : p ∈ W)
    (u : ToType ((complementPushforward D 𝒱).obj.obj (op (C.isOpenEmbedding_chartEmbedding.functor.obj W)))) :
    (C.chartStalkIso p).inv (TopCat.Presheaf.germ (complementPushforward D 𝒱).obj
        (C.isOpenEmbedding_chartEmbedding.functor.obj W) (C.chartEmbedding p) ⟨p, hp, rfl⟩ u) =
      TopCat.Presheaf.germ ((openRestriction C.isOpenEmbedding_chartEmbedding).obj
        (complementPushforward D 𝒱)).obj W p hp u :=
  ConcreteCategory.congr_hom (AlgebraicGeometry.PresheafedSpace.restrictStalkIso_inv_eq_germ
    (⟨TopCat.of X, (complementPushforward D 𝒱).obj⟩ : AlgebraicGeometry.PresheafedSpace AddCommGrpCat.{0})
    C.isOpenEmbedding_chartEmbedding W p hp) u

/-- `chartMor` on stalks, through the stalk comparisons of the inverse image and of the open restriction.
Source: `chartMor_ambientSection`, `chartStalkIso_inv_germ`; ported Stacks `Stacks.Topology.germ_ambientSection`. -/
theorem stalk_chartMor (W' : Opens C.Z)
    (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W'))) (p : ↥C.V × C.Z)
    (hp : p ∈ (Opens.map C.chartModel).obj W') :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map C.chartMor.hom
        (Stacks.Topology.ambientStalkHom C.chartModel (complementPushforward C.DZ C.𝒱Z) p
          (TopCat.Presheaf.germ (complementPushforward C.DZ C.𝒱Z).obj W' (C.chartModel p) hp t)) =
      (C.chartStalkIso p).inv (TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W')
        (C.chartEmbedding p) (C.chartEmbedding_mem_chartOpen W' p hp) (C.extNat.app (op W') t)) := by
  rw [← Stacks.Topology.germ_ambientSection C.chartModel (complementPushforward C.DZ C.𝒱Z)
    (U := W') (le_refl _) p hp t]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ p hp C.chartMor.hom _).trans ?_
  rw [C.chartMor_ambientSection]
  refine (C.chartStalkIso_inv_germ ((Opens.map C.chartModel).obj W') p hp
    (C.chartNat.app (op W') t)).symm.trans (congrArg (C.chartStalkIso p).inv ?_)
  exact TopCat.Presheaf.germ_res_apply (complementPushforward D 𝒱).obj
    (homOfLE (le_of_eq (C.chartEmbedding_functor_map_eq W'))) (C.chartEmbedding p) ⟨p, hp, rfl⟩
    (C.extNat.app (op W') t)

/-- The chart re-centred at a point `v` of its base (the same data).
Source: `ParabolicChart` (definition). -/
def recentre (v : ↥C.V) : ParabolicChart π D 𝒱 (v : S) :=
  { C with mem := v.2 }

/-- The point `chartEmbedding p` of the fibre over the base coordinate of `p`.
Source: `ParabolicChartData.chartEmbedding_comp`. -/
def chartFiberPoint (p : ↥C.V × C.Z) : ↥(ProperBaseChange.fiber (TopCat.ofHom π) (p.1 : S)) :=
  ⟨C.chartEmbedding p, by
    have h := ConcreteCategory.congr_hom C.chartEmbedding_comp p
    exact h⟩

/-- The re-centred chart sends `chartFiberPoint p` to the model coordinate of `p`.
Source: Mathlib `Homeomorph.apply_symm_apply`. -/
theorem recentre_fiberIso_chartFiberPoint (p : ↥C.V × C.Z) :
    (C.recentre p.1).fiberIso.hom (C.chartFiberPoint p) = C.chartModel p := by
  show (C.φ (C.φ.symm p)).2 = p.2
  rw [C.φ.apply_symm_apply]

/-- A germ that vanishes at a point vanishes at an equal point.
Source: Mathlib `TopCat.Presheaf.germ`. -/
theorem germ_eq_zero_of_eq {T : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} T) (W : Opens T)
    {z₁ z₂ : T} (hz : z₁ = z₂) (h₁ : z₁ ∈ W) (h₂ : z₂ ∈ W) (u : ToType (P.obj (op W)))
    (h : P.germ W z₁ h₁ u = 0) : P.germ W z₂ h₂ u = 0 := by
  subst hz
  exact h

/-- **`chartMor` is bijective on stalks**, by the fibre computation at the chart re-centred at the base coordinate.
Source: `stalk_chartMor`, `ParabolicChart.germ_eq_zero_of_germ_extNat`, `ParabolicChart.exists_extNat_germ`; ported
Stacks `Stacks.Topology.exists_ambientSection_germ` (The Stacks Project, Tag 008H). -/
theorem stalk_chartMor_bijective [LocallyPathConnectedSpace S] (p : ↥C.V × C.Z) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map C.chartMor.hom) := by
  have hz := C.recentre_fiberIso_chartFiberPoint p
  constructor
  · refine (injective_iff_map_eq_zero
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map C.chartMor.hom).hom).2 fun a ha ↦ ?_
    obtain ⟨W', hW', t, rfl⟩ := Stacks.Topology.exists_ambientSection_germ C.chartModel
      (complementPushforward C.DZ C.𝒱Z) p a
    have h1 := C.stalk_chartMor W' t p hW'
    have h2 : (C.chartStalkIso p).inv (TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W')
        (C.chartEmbedding p) (C.chartEmbedding_mem_chartOpen W' p hW') (C.extNat.app (op W') t)) = 0 :=
      h1.symm.trans ha
    have h3 := (injective_iff_map_eq_zero (C.chartStalkIso p).inv.hom).1
      (ConcreteCategory.bijective_of_isIso _).1 _ h2
    have hy : C.chartFiberPoint p ∈ (Opens.map (C.recentre p.1).fiberIso.hom).obj W' := by
      show (C.recentre p.1).fiberIso.hom (C.chartFiberPoint p) ∈ W'
      rw [hz]
      exact hW'
    have h4 := (C.recentre p.1).germ_eq_zero_of_germ_extNat W' t (C.chartFiberPoint p) hy h3
    rw [germ_eq_zero_of_eq _ W' hz hy hW' t h4]
    exact map_zero _
  · intro c
    obtain ⟨U, hU, σ, hσ⟩ := TopCat.Presheaf.germ_exist (complementPushforward D 𝒱).obj
      ((C.chartStalkIso p).hom c)
    obtain ⟨W', hy, t, ht⟩ := (C.recentre p.1).exists_extNat_germ (C.chartFiberPoint p) U hU σ
    have hW' : p ∈ (Opens.map C.chartModel).obj W' := by
      show C.chartModel p ∈ W'
      rw [← hz]
      exact hy
    refine ⟨Stacks.Topology.ambientStalkHom C.chartModel (complementPushforward C.DZ C.𝒱Z) p
      (TopCat.Presheaf.germ (complementPushforward C.DZ C.𝒱Z).obj W' (C.chartModel p) hW' t), ?_⟩
    rw [C.stalk_chartMor W' t p hW']
    have h5 : TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W') (C.chartEmbedding p)
        (C.chartEmbedding_mem_chartOpen W' p hW') (C.extNat.app (op W') t) = (C.chartStalkIso p).hom c :=
      ht.trans hσ
    rw [h5]
    exact (C.chartStalkIso p).hom_inv_id_apply c

/-- **`chartModel⁻¹(j_*𝒱_Z) ≅ chartEmbedding⁻¹(j_*𝒱)` over the base of a chart.**
Source: `stalk_chartMor_bijective`; Mathlib `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`. -/
instance isIso_chartMor [LocallyPathConnectedSpace S] : IsIso C.chartMor := by
  have : ∀ p : ↥C.V × C.Z,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map C.chartMor.hom) :=
    fun p ↦ (ConcreteCategory.isIso_iff_bijective _).2 (C.stalk_chartMor_bijective p)
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    (F := ((sheafPullback C.chartModel).obj (complementPushforward C.DZ C.𝒱Z) :
      TopCat.Sheaf AddCommGrpCat.{0} _)) C.chartMor

end ParabolicChart

/-- **Germ maps of `R^q π_*(j_*𝒱)` near `s` from the two chart steps.** Restrict to the base `V` of the chart at `s`
(`HigherDirectImageOpen.higherDirectImageOpenIso` along the chart square), replace `chartEmbedding⁻¹(j_*𝒱)` by
`chartModel⁻¹(j_*𝒱_Z)` (input `hc`, chain C item (c)), and read off the germ maps over `V` from those of
`R^q chartBase_*(chartModel⁻¹(j_*𝒱_Z))` over the whole of `V` (input `hd`, chain C item (d)). Source:
Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (local triviality gives local constancy; checked against
source); Iversen, *Cohomology of Sheaves*, Universitext (1986), §II.5 (citation not checked against the text). -/
theorem germ_bijective_of_chart_steps {S : Type} [TopologicalSpace S] (P : ParabolicFamily S) (q : ℕ) (s : S)
    (hc : Nonempty ((openRestriction (P.chart s).isOpenEmbedding_chartEmbedding).obj
        (complementPushforward P.D P.𝒱) ≅
      (sheafPullback (P.chart s).chartModel).obj (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z)))
    (hd : ∀ y : ↥(P.chart s).V, Function.Bijective (TopCat.Presheaf.germ
      ((higherDirectImageFunctor (P.chart s).chartBase q).obj
        ((sheafPullback (P.chart s).chartModel).obj
          (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z))).obj ⊤ y trivial)) :
    ∃ U : Opens S, s ∈ U ∧ ∀ (y : S) (hy : y ∈ U),
      Function.Bijective (TopCat.Presheaf.germ (parabolicHigherDirectImage P q).obj U y hy) := by
  obtain ⟨e₂⟩ := hc
  refine ⟨(P.chart s).V, (P.chart s).mem, fun y hy ↦ ?_⟩
  let e₁ := higherDirectImageOpenIso (TopCat.ofHom P.π) (P.chart s).chartBase
    (P.chart s).isOpenEmbedding_baseInclusion (P.chart s).isOpenEmbedding_chartEmbedding
    (P.chart s).chartEmbedding_comp (P.chart s).range_chartEmbedding (P.chart s).isProperMap_chartBase
    (P.chart s).isSeparatedMap_chartBase q (complementPushforward P.D P.𝒱)
  let e := e₁ ≪≫ (higherDirectImageFunctor (P.chart s).chartBase q).mapIso e₂
  have h₁ := germ_bijective_of_iso e.symm ⊤ ⟨y, hy⟩ trivial (hd ⟨y, hy⟩)
  have h₂ := germ_bijective_of_openRestriction (P.chart s).isOpenEmbedding_baseInclusion
    (parabolicHigherDirectImage P q) ⊤ ⟨y, hy⟩ trivial h₁
  exact germ_bijective_of_eq _ (P.chart s).baseInclusion_functor_top _ _ h₂

end HodgeLean.Foundations.Library.SheafLocalSystem
