module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicLocalSystemDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFiberRestriction
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicChartFamily

@[expose] public section

/-!
# Unit C11: proofs

The local-constancy body `higherDirectImage_isLocallyConstant_of_locallyTrivial_aux` is assembled here from three
one-step statements:

* `parabolicHigherDirectImage_germ_bijective_aux` (geometric): near every point of `S`, every germ map of
  `R^q π_*(j_*𝒱)` is bijective. Its body is `germ_bijective_of_chart_steps` (module `ParabolicChartRestriction`:
  restriction of `R^q π_*` to the base of a chart and transport along the chart in one step,
  `HigherDirectImageOpen.higherDirectImageOpenIso`) applied to the two chart steps of module
  `ParabolicChartFamily`: the slice computation of `j_*𝒱` over the chart (`chartRestriction_isIso`) and the germ maps
  of `R^q pr_{V*}(pr_Z⁻¹ G)` for a compact factor (`higherDirectImage_fst_germ_bijective`), both with bodies there;
* `parabolicHigherDirectImage_isIso_nsmul_aux` (rational coefficients): multiplication by `n ≠ 0` is an
  isomorphism of `R^q π_*(j_*𝒱)`;
* `rationalForm_of_germ_bijective_aux` (step (f), general): an abelian sheaf on which every `n ≠ 0` acts
  invertibly, with locally bijective germ maps and stalks that are quotients of some `ℚⁿ`, is the underlying abelian
  sheaf of a locally constant sheaf of finite `ℚ`-modules (filled from `UniquelyDivisibleSheaf.ratSheaf`).

The fibre step and the fibre statement live in the open-body-free module `ParabolicFiberRestriction`
(`fiberRestriction_sheafH_equiv_model`, `ParabolicLocalSystemProofs.locallyConstantHigherDirectImage_fiber_aux`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace ParabolicLocalSystemProofs

/-- Near every point of the base, the germ maps of `R^q π_*(j_*𝒱)` are bijective: over the base `V` of the chart
at `s`, from the slice computation `chartRestriction_isIso` and the compact-factor step
`higherDirectImage_fst_germ_bijective` through `germ_bijective_of_chart_steps`. -/
theorem parabolicHigherDirectImage_germ_bijective_aux {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (q : ℕ) (s : S) :
    ∃ U : Opens S, s ∈ U ∧ ∀ (y : S) (hy : y ∈ U),
      Function.Bijective (TopCat.Presheaf.germ (parabolicHigherDirectImage P q).obj U y hy) := by
  haveI : ConnectedSpace ↥(P.chart s).V := isConnected_iff_connectedSpace.1 (P.chart s).isConnected
  haveI : LocallyPathConnectedSpace ↥(P.chart s).V := (P.chart s).V.isOpen.locallyPathConnectedSpace
  haveI := chartRestriction_isIso (P.chart s)
  exact germ_bijective_of_chart_steps P q s ⟨(asIso (P.chart s).chartMor).symm⟩
    (fun y ↦ higherDirectImage_fst_germ_bijective
      (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z) q y)

/-- A right derived functor sends multiplication by `n` to multiplication by `n`: compute it on `n • 𝟙` of an
injective resolution.
Source: Mathlib `InjectiveResolution.isoRightDerivedObj_hom_naturality`. -/
theorem rightDerived_map_nsmul_id {C D : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] (q n : ℕ) (X : C) :
    (F.rightDerived q).map (n • 𝟙 X) = n • 𝟙 ((F.rightDerived q).obj X) := by
  let I := injectiveResolution X
  have w : I.ι ≫ (n • 𝟙 I.cocomplex) = (CochainComplex.single₀ C).map (n • 𝟙 X) ≫ I.ι := by
    rw [Preadditive.comp_nsmul, Category.comp_id, CategoryTheory.Functor.map_nsmul,
      CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp]
  rw [Functor.rightDerived_map_eq F q (n • 𝟙 X) (P := I) (Q := I) (n • 𝟙 I.cocomplex) w,
    CategoryTheory.Functor.map_nsmul (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ q),
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  simp

/-- Multiplication by a nonzero integer is an isomorphism of `R^q π_*(j_*𝒱)`: it is one on `j_*𝒱` (sections are
`ℚ`-modules) and `R^q π_*` sends `n • 𝟙` to `n • 𝟙`. -/
theorem parabolicHigherDirectImage_isIso_nsmul_aux {S : Type} [TopologicalSpace S]
    (P : ParabolicFamily S) (q n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 (parabolicHigherDirectImage P q)) := by
  have h₀ : IsIso (n • 𝟙 (complementPushforward P.D P.𝒱)) :=
    isIso_nsmul_sheaf _ n fun U ↦ isIso_nsmul_forget₂ _ n hn
  have h₁ := ((pushforwardSheafFunctor (TopCat.ofHom P.π)).rightDerived q).map_isIso
    (n • 𝟙 (complementPushforward P.D P.𝒱))
  rw [rightDerived_map_nsmul_id] at h₁
  exact h₁

/-- A rational, locally constant form of an abelian sheaf with invertible multiplication by every `n ≠ 0`, locally
bijective germ maps and stalks that are quotients of some `ℚⁿ`: the sheaf `ratSheaf F hdiv` of `ℚ`-modules on the
sections of `F` (`UniquelyDivisibleSheaf`). -/
theorem rationalForm_of_germ_bijective_aux {S : Type} [TopologicalSpace S]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0})
    (hdiv : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 F))
    (hloc : ∀ s : S, ∃ U : Opens S, s ∈ U ∧ ∀ (y : S) (hy : y ∈ U),
      Function.Bijective (TopCat.Presheaf.germ F.obj U y hy))
    (hfin : ∀ s : S, ∃ (n : ℕ) (f : (Fin n → ℚ) →+ (sheafStalkFunctor s).obj F),
      Function.Surjective f) :
    ∃ G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S), d1_LocalSystem.IsLocallyConstantSheaf G ∧
      Nonempty ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G ≅ F) :=
  ⟨UniquelyDivisibleSheaf.ratSheaf F hdiv, UniquelyDivisibleSheaf.isLocallyConstantSheaf_ratSheaf F hdiv hloc hfin,
    ⟨UniquelyDivisibleSheaf.ratSheafIso F hdiv⟩⟩

/-- The stalk of `R^q π_*(j_*𝒱)` at `s` is a quotient of some `ℚⁿ` when `H^q(Z_s, j_*𝒱_{Z_s})` is: proper base
change at `s` (F1) and the fibre step `fiberRestriction_sheafH_equiv_model`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIsoSheafH`);
`fiberRestriction_sheafH_equiv_model`. -/
theorem parabolicHigherDirectImage_stalk_surjection {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (q : ℕ) (s : S)
    (hfin : ∃ (n : ℕ) (f : (Fin n → ℚ) →+
      Sheaf.H.{0} (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z) q), Function.Surjective f) :
    ∃ (n : ℕ) (f : (Fin n → ℚ) →+ (sheafStalkFunctor s).obj (parabolicHigherDirectImage P q)),
      Function.Surjective f := by
  obtain ⟨n, f, hf⟩ := hfin
  obtain ⟨e₃⟩ := fiberRestriction_sheafH_equiv_model P q s
  have e₂ := (ProperBaseChange.higherDirectImageStalkIsoSheafH (f := TopCat.ofHom P.π)
    P.isProperMap P.isSeparatedMap s q (complementPushforward P.D P.𝒱))
  let e : ((sheafStalkFunctor s).obj (parabolicHigherDirectImage P q)) ≃+
      Sheaf.H.{0} (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z) q :=
    e₂.addCommGroupIsoToAddEquiv.trans e₃
  exact ⟨n, e.symm.toAddMonoidHom.comp f, e.symm.surjective.comp hf⟩

/-- Local constancy of the higher direct images of a locally trivial parabolic family, assembled from the three
one-step statements above. -/
theorem higherDirectImage_isLocallyConstant_of_locallyTrivial_aux {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (q : ℕ)
    (hfin : ∀ s, ∃ (n : ℕ) (f : (Fin n → ℚ) →+
      Sheaf.H.{0} (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z) q), Function.Surjective f) :
    Nonempty (LocallyConstantHigherDirectImage P q) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := rationalForm_of_germ_bijective_aux (parabolicHigherDirectImage P q)
    (parabolicHigherDirectImage_isIso_nsmul_aux P q)
    (parabolicHigherDirectImage_germ_bijective_aux P q)
    (fun s ↦ parabolicHigherDirectImage_stalk_surjection P q s (hfin s))
  exact ⟨{ sheaf := G, isLocallyConstant := hG, iso := e }⟩

end ParabolicLocalSystemProofs

end HodgeLean.Foundations.Library.SheafLocalSystem
