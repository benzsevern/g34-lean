module
-- shake: keep-all

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeLean.Foundations.Library.BaseChange.AffineGeometricSections
public import HodgeLean.Foundations.Library.BaseChange.GeometricNaturality

/-! # Statement: degree-0 flat base change of sections over a qcqs open

One proof, `qcqsSections_flatBaseChange_bijective_aux`: main's
canonical comparison `AlgebraicGeometry.Scheme.Modules.geometricSectionComparison`
(`GeometricSectionMap.lean:68`, `a ⊗ m ↦ a • unit(m)`) is bijective over a
quasi-compact quasi-separated open when `R → S` is flat. Main has it on affine
opens (`affine_geometricSectionComparison_bijective`,
`AffineGeometricSections.lean:21`, any ring map). The route is the one of
Mathlib's ring case `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`
(`Mathlib/AlgebraicGeometry/Morphisms/Flat.lean:449`): cover `U` by finitely
many affine opens, use bijectivity on each of them, injectivity on their
quasi-compact pairwise intersections, the sheaf equalizer on both sides, and
exactness of `S ⊗_R -` on finite products and kernels. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeProofs

/-- The `i`-th component of `TensorProduct.piRight` is the base change of the
`i`-th projection. -/
theorem piRight_apply_eq_lTensor_proj {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {N : ι → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (z : S ⊗[R] (∀ i, N i)) (i : ι) :
    TensorProduct.piRight R R S N z i =
      (LinearMap.proj i : (∀ i, N i) →ₗ[R] N i).lTensor S z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul s f => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Over a finite index type, an element of `S ⊗ ∏ Nᵢ` is determined by the
base changes of its projections. -/
theorem eq_of_lTensor_proj_eq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type u} [Finite ι]
    {N : ι → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (z w : S ⊗[R] (∀ i, N i))
    (hzw : ∀ i, (LinearMap.proj i : (∀ i, N i) →ₗ[R] N i).lTensor S z =
      (LinearMap.proj i : (∀ i, N i) →ₗ[R] N i).lTensor S w) : z = w := by
  classical
  cases nonempty_fintype ι
  apply (TensorProduct.piRight R R S N).injective
  funext i
  rw [piRight_apply_eq_lTensor_proj, piRight_apply_eq_lTensor_proj, hzw i]

/-- Restricting twice is restricting once. -/
theorem sectionRestrictionOverBase_comp_apply {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (M : X.Modules) {U W V : X.Opens} (h₁ : W ≤ U) (h₂ : V ≤ W)
    (s : sectionModuleOverBase p M U) :
    sectionRestrictionOverBase p M h₂ (sectionRestrictionOverBase p M h₁ s) =
      sectionRestrictionOverBase p M (h₂.trans h₁) s :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE h₁).op (homOfLE h₂).op) s).symm

/-- Separation: sections agreeing on a cover agree. -/
theorem sections_ext {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (M : X.Modules) {ι : Type u} (V : ι → X.Opens) {U : X.Opens}
    (hV : ∀ i, V i ≤ U) (hcov : U ≤ iSup V) (s t : sectionModuleOverBase p M U)
    (hst : ∀ i, sectionRestrictionOverBase p M (hV i) s =
      sectionRestrictionOverBase p M (hV i) t) : s = t := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  exact F.eq_of_locally_eq' V U (fun i => homOfLE (hV i)) hcov s t hst

/-- Gluing: compatible sections on a cover come from a section. -/
theorem sections_glue {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (M : X.Modules) {ι : Type u} (V : ι → X.Opens) {U : X.Opens}
    (hV : ∀ i, V i ≤ U) (hcov : U ≤ iSup V) (sf : ∀ i, sectionModuleOverBase p M (V i))
    (hc : ∀ i j, sectionRestrictionOverBase p M (inf_le_left : V i ⊓ V j ≤ V i) (sf i) =
      sectionRestrictionOverBase p M (inf_le_right : V i ⊓ V j ≤ V j) (sf j)) :
    ∃ s : sectionModuleOverBase p M U, ∀ i, sectionRestrictionOverBase p M (hV i) s = sf i := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  have hc' : TopCat.Presheaf.IsCompatible F.1 V sf := by
    intro i j
    rw [Subsingleton.elim (TopologicalSpace.Opens.infLELeft (V i) (V j)) (homOfLE inf_le_left),
      Subsingleton.elim (TopologicalSpace.Opens.infLERight (V i) (V j)) (homOfLE inf_le_right)]
    exact hc i j
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' V U (fun i => homOfLE (hV i)) hcov sf hc'
  exact ⟨s, hs⟩

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X XS : Scheme.{u}} (p : X ⟶ Spec (.of R)) (pS : XS ⟶ Spec (.of S)) (h : XS ⟶ X)
    (hw : h ≫ p = pS ≫ Scheme.TwoAffineOpenCover.specMap R S) (M : X.Modules)

/-- Naturality of the comparison, evaluated. -/
theorem comparison_restrict_apply {U V : X.Opens} (hVU : V ≤ U)
    (x : S ⊗[R] sectionModuleOverBase p M U) :
    sectionRestrictionOverBase pS ((Scheme.Modules.pullback h).obj M) (h.preimage_mono hVU)
        (geometricSectionComparison p pS h hw M U x) =
      geometricSectionComparison p pS h hw M V
        ((sectionRestrictionOverBase p M hVU).lTensor S x) :=
  LinearMap.congr_fun (geometricSectionComparison_restrict p pS h hw M hVU) x

/-- Injectivity of the comparison over an open from injectivity over a finite
cover, for a flat `R → S`. -/
theorem comparison_injective_of_cover [Module.Flat R S] {ι : Type u} [Finite ι]
    (V : ι → X.Opens) {U : X.Opens} (hV : ∀ i, V i ≤ U) (hcov : U ≤ iSup V)
    (hinj : ∀ i, Function.Injective (geometricSectionComparison p pS h hw M (V i))) :
    Function.Injective (geometricSectionComparison p pS h hw M U) := by
  let ψ : sectionModuleOverBase p M U →ₗ[R] (∀ i, sectionModuleOverBase p M (V i)) :=
    LinearMap.pi fun i => sectionRestrictionOverBase p M (hV i)
  have hψ : Function.Injective ψ := fun s t hst =>
    sections_ext p M V hV hcov s t fun i => congrFun hst i
  have hψ' := Module.Flat.lTensor_preserves_injective_linearMap (M := S) ψ hψ
  intro x y hxy
  apply hψ'
  apply eq_of_lTensor_proj_eq
  intro i
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
    show (LinearMap.proj i).comp ψ = sectionRestrictionOverBase p M (hV i) from
      LinearMap.proj_pi _ _]
  apply hinj i
  rw [← comparison_restrict_apply, ← comparison_restrict_apply, hxy]

/-- Surjectivity of the comparison over an open from surjectivity over a
finite cover and injectivity over the pairwise intersections, for a flat
`R → S`. -/
theorem comparison_surjective_of_cover [Module.Flat R S] {ι : Type u} [Finite ι]
    (V : ι → X.Opens) {U : X.Opens} (hV : ∀ i, V i ≤ U) (hcov : U ≤ iSup V)
    (hsurj : ∀ i, Function.Surjective (geometricSectionComparison p pS h hw M (V i)))
    (hinj : ∀ i j, Function.Injective (geometricSectionComparison p pS h hw M (V i ⊓ V j))) :
    Function.Surjective (geometricSectionComparison p pS h hw M U) := by
  classical
  cases nonempty_fintype ι
  let ψ : sectionModuleOverBase p M U →ₗ[R] (∀ i, sectionModuleOverBase p M (V i)) :=
    LinearMap.pi fun i => sectionRestrictionOverBase p M (hV i)
  let d : (∀ i, sectionModuleOverBase p M (V i)) →ₗ[R]
      (∀ ij : ι × ι, sectionModuleOverBase p M (V ij.1 ⊓ V ij.2)) :=
    LinearMap.pi fun ij =>
      (sectionRestrictionOverBase p M (inf_le_left : V ij.1 ⊓ V ij.2 ≤ V ij.1)).comp
          (LinearMap.proj ij.1) -
        (sectionRestrictionOverBase p M (inf_le_right : V ij.1 ⊓ V ij.2 ≤ V ij.2)).comp
          (LinearMap.proj ij.2)
  have hex : Function.Exact ψ d := by
    intro m
    constructor
    · intro hm
      obtain ⟨s, hs⟩ := sections_glue p M V hV hcov m
        (fun i j => sub_eq_zero.mp (congrFun hm (i, j)))
      exact ⟨s, funext hs⟩
    · rintro ⟨s, rfl⟩
      funext ij
      change sectionRestrictionOverBase p M _ (sectionRestrictionOverBase p M (hV ij.1) s) -
          sectionRestrictionOverBase p M _ (sectionRestrictionOverBase p M (hV ij.2) s) = 0
      rw [sectionRestrictionOverBase_comp_apply, sectionRestrictionOverBase_comp_apply, sub_self]
  have hex' := Module.Flat.lTensor_exact S hex
  intro t
  choose x hx using fun i => hsurj i
    (sectionRestrictionOverBase pS ((Scheme.Modules.pullback h).obj M) (h.preimage_mono (hV i)) t)
  let y := (TensorProduct.piRight R R S _).symm x
  have hy : ∀ i, (LinearMap.proj i).lTensor S y = x i := by
    intro i
    rw [← piRight_apply_eq_lTensor_proj, LinearEquiv.apply_symm_apply]
  have hdy : d.lTensor S y = 0 := by
    apply eq_of_lTensor_proj_eq
    intro ij
    rw [map_zero, ← LinearMap.lTensor_comp_apply, LinearMap.proj_pi, LinearMap.lTensor_sub,
      LinearMap.sub_apply, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply, hy, hy,
      sub_eq_zero]
    apply hinj ij.1 ij.2
    rw [← comparison_restrict_apply, ← comparison_restrict_apply, hx, hx,
      sectionRestrictionOverBase_comp_apply, sectionRestrictionOverBase_comp_apply]
  obtain ⟨z, hz⟩ := (hex' y).mp hdy
  refine ⟨z, ?_⟩
  have hcov' : h ⁻¹ᵁ U ≤ iSup fun i => h ⁻¹ᵁ V i :=
    (h.preimage_mono hcov).trans (Scheme.Hom.preimage_iSup h V).le
  apply sections_ext pS ((Scheme.Modules.pullback h).obj M) (fun i => h ⁻¹ᵁ V i)
    (fun i => h.preimage_mono (hV i)) hcov'
  intro i
  rw [comparison_restrict_apply, ← hx i, ← hy i, ← hz, ← LinearMap.lTensor_comp_apply,
    show (LinearMap.proj i).comp ψ = sectionRestrictionOverBase p M (hV i) from
      LinearMap.proj_pi _ _]

/-- Injectivity of the comparison over a quasi-compact open, for a flat
`R → S` and a quasi-coherent module. -/
theorem comparison_injective_of_isCompact [Module.Flat R S]
    (H : IsPullback h pS p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsCompact (U : Set X)) :
    Function.Injective (geometricSectionComparison p pS h H.w M U) := by
  obtain ⟨I, hI, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  have := hI.to_subtype
  exact comparison_injective_of_cover p pS h H.w M (fun i : I => (i.1 : X.Opens))
    (fun i => (le_biSup (fun j : X.affineOpens => (j : X.Opens)) i.2).trans e.ge)
    (e.le.trans (iSup₂_le fun i hi => le_iSup (fun j : I => (j.1 : X.Opens)) ⟨i, hi⟩))
    (fun i => (affine_geometricSectionComparison_bijective p pS h H M _ i.1.2).injective)

end HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeProofs

namespace HodgeLean.Foundations.Library.BaseChange

/-- Degree-0 flat base change of sections of a quasi-coherent module over a
quasi-compact quasi-separated open: the canonical comparison
`S ⊗_R M(U) → (h^* M)(h⁻¹ U)` is bijective.
Source: Stacks Project, Lemma 30.5.2 (Tag 02KH), degree 0; Hartshorne,
Algebraic Geometry, GTM 52, Springer 1977, Ch. III Prop. 9.3. -/
theorem qcqsSections_flatBaseChange_bijective_aux {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S]
    {X XS : Scheme.{u}} (p : X ⟶ Spec (.of R)) (pS : XS ⟶ Spec (.of S)) (h : XS ⟶ X)
    (H : IsPullback h pS p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens)
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    Function.Bijective (Scheme.Modules.geometricSectionComparison p pS h H.w M U) := by
  obtain ⟨I, hI, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  have := hI.to_subtype
  have hIU : ∀ i : I, (i.1 : X.Opens) ≤ U := fun i =>
    (le_biSup (fun j : X.affineOpens => (j : X.Opens)) i.2).trans e.ge
  have hcov : U ≤ iSup fun i : I => (i.1 : X.Opens) :=
    e.le.trans (iSup₂_le fun i hi => le_iSup (fun j : I => (j.1 : X.Opens)) ⟨i, hi⟩)
  refine ⟨AffineSectionBaseChangeProofs.comparison_injective_of_isCompact p pS h M H hU,
    AffineSectionBaseChangeProofs.comparison_surjective_of_cover p pS h H.w M
      (fun i : I => (i.1 : X.Opens)) hIU hcov
      (fun i => (affine_geometricSectionComparison_bijective p pS h H M _ i.1.2).surjective)
      (fun i j => ?_)⟩
  exact AffineSectionBaseChangeProofs.comparison_injective_of_isCompact p pS h M H
    (hU' _ _ (hIU i) (i.1 : X.Opens).isOpen i.1.2.isCompact (hIU j) (j.1 : X.Opens).isOpen
      j.1.2.isCompact)

/-- info: 'HodgeLean.Foundations.Library.BaseChange.qcqsSections_flatBaseChange_bijective_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qcqsSections_flatBaseChange_bijective_aux

end HodgeLean.Foundations.Library.BaseChange
