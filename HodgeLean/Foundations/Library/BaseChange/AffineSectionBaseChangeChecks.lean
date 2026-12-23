module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChange
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeLean.Foundations.Library.BaseChange.GeometricCechEquiv
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Defs
public import HodgeLean.Foundations.Library.BaseChange.LineCoherence

/-! # Checks for flat base change of sections over a qcqs open

0. Consumer leaf `counit_epi_of_fieldExtension_aux` : at its binders, copied verbatim, the statement
  applies at `U = ⊤` with `hU`, `hU'` obtained from the leaf's `[QuasiCompact p]` and
  `[QuasiSeparated p]` through `isCompact_top_of_quasiCompact` and
  `isQuasiSeparated_top_of_quasiSeparated`, and `[Module.Flat K L]` found by instance search. The
  application takes no binder beyond the leaf's own.
1. Consumer leaf `orderedCech_fieldExtension_cochainEquiv_aux` (same file,
   line 302): given by main's `geometricCechEquiv` and `geometricCechEquiv_d`
   (`GeometricCechEquiv.lean:21,30`); the dimension corollary applies per
   simplex at the same binders.
2. Non-vacuity on `Spec K → Spec L`, `U = ⊤`, `M = 𝒪`: the zero map out of the left side is not
   injective (the left side contains `1 ⊗ 1 ≠ 0`), so the zero map never satisfies the conclusion;
   the canonical comparison is bijective there by main's affine lemma and by the statement, and
   sends `1 ⊗ 1` to a nonzero section. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks

/-! ## Consumer application at the step 1b leaf -/

/-- The step 1b leaf `orderedCech_fieldExtension_cochainEquiv_aux`,
binders and conclusion copied verbatim, from main's `geometricCechEquiv` and
`geometricCechEquiv_d`. -/
example {K L : Type u} [Field K] [Field L]
    [Algebra K L] {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X) (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsAffineHom h] [IsSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (C : X.OrderedAffineCover) :
    ∃ e : ∀ i : ℕ, L ⊗[K] (toOModulePresheaf p M).cochain C i ≃ₗ[L]
        (toOModulePresheaf pL ((Scheme.Modules.pullback h).obj M)).cochain
          (C.affinePullback h) i,
      ∀ i : ℕ, (e (i + 1)).toLinearMap ∘ₗ ((toOModulePresheaf p M).d C i).baseChange L =
        (toOModulePresheaf pL ((Scheme.Modules.pullback h).obj M)).d (C.affinePullback h) i ∘ₗ
          (e i).toLinearMap :=
  ⟨Scheme.Modules.geometricCechEquiv p pL h H M C,
    fun i => (Scheme.Modules.geometricCechEquiv_d p pL h H M C i).symm⟩

/-- The leaf `counit_epi_of_fieldExtension_aux`
(`UniformProjectiveQuotientDegreeProofs.lean:322`), binders copied verbatim:
the statement gives bijectivity of the comparison on global sections,
the degree-0 input of the leaf's descent step. -/
example {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L)) (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (hL : Epi ((Scheme.Modules.pullbackPushforwardAdjunction pL).counit.app
      ((Scheme.Modules.pullback h).obj M))) :
    Function.Bijective (Scheme.Modules.geometricSectionComparison p pL h H.w M ⊤) :=
  qcqsSections_flatBaseChange_bijective p pL h H M ⊤ (isCompact_top_of_quasiCompact p)
    (isQuasiSeparated_top_of_quasiSeparated p)

/-- The dimension corollary `affineSections_fieldExtension_finrank` per Čech
simplex at the binders of `orderedCech_fieldExtension_cochainEquiv_aux`. -/
example {K L : Type u} [Field K] [Field L]
    [Algebra K L] {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X) (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsAffineHom h] [IsSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (C : X.OrderedAffineCover) (i : ℕ) (s : C.Idx i) :
    Module.finrank L ((toOModulePresheaf pL ((Scheme.Modules.pullback h).obj M)).obj
        (h ⁻¹ᵁ C.inter s)) =
      Module.finrank K ((toOModulePresheaf p M).obj (C.inter s)) :=
  affineSections_fieldExtension_finrank p pL h H M _ (C.isAffineOpen_inter p s)

/-! ## Non-vacuity on `Spec K`

Main's structure module `LineBundles.unit` and its quasi-coherence
`unit_isQuasicoherent` are stated for schemes in universe `0`, so the
instances below take `K L : Type`; the consumer's family over `Spec ℂ` lives
in that universe. -/

/-- The base change square of `Spec K` along a field extension `K → L`.
Source: Mathlib's `IsPullback.id_vert`; a square with identity vertical sides
is cartesian. -/
theorem specFieldExtension_isPullback (K L : Type u) [Field K] [Field L] [Algebra K L] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap K L))) (𝟙 (Spec (.of L)))
      (𝟙 (Spec (.of K))) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  IsPullback.id_vert _

/-- The left side at `X = Spec K`, `U = ⊤`, `M = 𝒪`: the element `1 ⊗ 1` of
`L ⊗_K Γ(Spec K, ⊤)` is nonzero.
Source: Bourbaki, Commutative Algebra, Ch. I §3.1 Prop. 2 (`1 ⊗ x = 0` in
`L ⊗_K V` only for `x = 0` when `L` is faithfully flat over `K`); Mathlib's
`Module.FaithfullyFlat.one_tmul_eq_zero_iff`. -/
theorem one_tmul_one_ne_zero (K L : Type) [Field K] [Field L] [Algebra K L] :
    ((1 : L) ⊗ₜ[K] (show sectionModuleOverBase (𝟙 (Spec (.of K)))
        (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤
          from (1 : Γ(Spec (.of K), ⊤)))) ≠ 0 := by
  haveI : Nontrivial Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  rw [Ne, Module.FaithfullyFlat.one_tmul_eq_zero_iff]
  exact (one_ne_zero : (1 : Γ(Spec (.of K), ⊤)) ≠ 0)

/-- The trivial witness fails: the zero map out of the left side at `Spec K`
is not injective, so it is not bijective. -/
example (K L : Type) [Field K] [Field L] [Algebra K L] (N : Type) [AddCommGroup N]
    [Module L N] :
    ¬ Function.Bijective (0 : L ⊗[K] sectionModuleOverBase (𝟙 (Spec (.of K)))
        (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤ →ₗ[L] N) :=
  fun hb => one_tmul_one_ne_zero K L ((injective_iff_map_eq_zero _).mp hb.1 _ rfl)

/-- Evaluated instance without the statement: at `Spec K → Spec L`,
`U = ⊤`, `M = 𝒪`, the canonical comparison is bijective by main's affine
lemma.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II
Prop. 5.2(e); main's `affine_geometricSectionComparison_bijective`
(`AffineGeometricSections.lean:21`). -/
theorem specField_comparison_bijective (K L : Type) [Field K] [Field L] [Algebra K L] :
    Function.Bijective (Scheme.Modules.geometricSectionComparison (𝟙 (Spec (.of K)))
      (𝟙 (Spec (.of L))) (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (specFieldExtension_isPullback K L).w
      (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤) := by
  haveI := HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent (Spec (.of K))
  exact affine_geometricSectionComparison_bijective _ _ _ (specFieldExtension_isPullback K L) _ ⊤
    (isAffineOpen_top _)

/-- The same instance through the statement, with `hU`, `hU'` from the
identity structure map: the comparison sends `1 ⊗ 1` to a nonzero section. -/
example (K L : Type) [Field K] [Field L] [Algebra K L] :
    Scheme.Modules.geometricSectionComparison (𝟙 (Spec (.of K)))
      (𝟙 (Spec (.of L))) (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (specFieldExtension_isPullback K L).w
      (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤
      ((1 : L) ⊗ₜ[K] (show sectionModuleOverBase (𝟙 (Spec (.of K)))
        (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤
          from (1 : Γ(Spec (.of K), ⊤)))) ≠ 0 := by
  haveI := HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent (Spec (.of K))
  have hb := qcqsSections_flatBaseChange_bijective (𝟙 (Spec (.of K))) (𝟙 (Spec (.of L)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (specFieldExtension_isPullback K L)
    (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤
    (isCompact_top_of_quasiCompact (𝟙 (Spec (.of K))))
    (isQuasiSeparated_top_of_quasiSeparated (𝟙 (Spec (.of K))))
  exact (map_ne_zero_iff _ hb.1).mpr (one_tmul_one_ne_zero K L)

/-- The coefficient map `K → Γ(Spec K, ⊤)` of the identity of `Spec K` is
bijective: it is the inverse of `ΓSpecIso`.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II
Prop. 2.2(b) (`Γ(Spec A, 𝒪) ≅ A`); Mathlib's `Scheme.ΓSpecIso`. -/
theorem specCoefficient_bijective (K : Type u) [Field K] :
    Function.Bijective
      ((Scheme.Hom.constToPresheaf (𝟙 (Spec (CommRingCat.of K)))).app (Opposite.op ⊤)).hom := by
  have he : (Scheme.Hom.constToPresheaf (𝟙 (Spec (CommRingCat.of K)))).app (Opposite.op ⊤) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
    simp [Scheme.Hom.constToPresheaf, Scheme.Hom.appLE]
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

/-- The left side of the dimension statement at `Spec K`, `U = ⊤`, `M = 𝒪`,
computed without the statement: `Γ(Spec K, ⊤)` has `K`-dimension `1`.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II
Prop. 2.2(b) (`Γ(Spec K, 𝒪) ≅ K`). -/
theorem structureSections_finrank_one (K : Type) [Field K] :
    Module.finrank K
      (sectionModuleOverBase (𝟙 (Spec (.of K)))
        (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤) = 1 := by
  let φ := ((Scheme.Hom.constToPresheaf (𝟙 (Spec (CommRingCat.of K)))).app (Opposite.op ⊤)).hom
  let l : K →ₗ[K]
      sectionModuleOverBase (𝟙 (Spec (.of K)))
        (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤ :=
    { toFun := fun c => φ c
      map_add' := φ.map_add
      map_smul' := fun c d => φ.map_mul c d }
  rw [← (LinearEquiv.ofBijective l (specCoefficient_bijective K)).finrank_eq,
    Module.finrank_self]

/-- The dimension statement at `Spec K → Spec L`, `U = ⊤`, `M = 𝒪`: the
right side has `L`-dimension `1`, a nonzero value. -/
example (K L : Type) [Field K] [Field L] [Algebra K L] :
    Module.finrank L (sectionModuleOverBase (𝟙 (Spec (.of L)))
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
          (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))))
        (Spec.map (CommRingCat.ofHom (algebraMap K L)) ⁻¹ᵁ ⊤)) = 1 := by
  haveI := HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent (Spec (.of K))
  rw [affineSections_fieldExtension_finrank (𝟙 (Spec (.of K))) (𝟙 (Spec (.of L)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (specFieldExtension_isPullback K L)
    (HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of K))) ⊤
    (isAffineOpen_top _)]
  exact structureSections_finrank_one K

/-- info: 'HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.specFieldExtension_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms specFieldExtension_isPullback

/-- info: 'HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.one_tmul_one_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms one_tmul_one_ne_zero

/-- info: 'HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.specCoefficient_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms specCoefficient_bijective

/-- info: 'HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.structureSections_finrank_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms structureSections_finrank_one

/-- info: 'HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.specField_comparison_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms specField_comparison_bijective

end HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks