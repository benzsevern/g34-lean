module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen
import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.Cech.OrderedAlternatingComparison
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.SingleHomology

/-! Chart pullbacks, subordinate affine covers, and local affine augmentations. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap π lift lift_comp_π d_comp_π)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

private def cechPullbackOfCharts {X Y : Over B} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) (L : Y.left.OrderedAffineCover)
    (chart : L.ι → K.ι) (mapsTo : ∀ i, L.U i ≤ f.left ⁻¹ᵁ K.U (chart i)) :
    CechPullback f K L := by
  have tupleMapsTo (n : ℕ) (s : Fin (n + 1) → L.ι) :
      inter L.U s ≤ f.left ⁻¹ᵁ inter K.U (chart ∘ s) := by
    rw [inter_eq_iInf, inter_eq_iInf]
    intro y hy
    change y ∈ ((⨅ i, L.U (s i) : Y.left.Opens) : Set Y.left) at hy
    change f.left y ∈ ((⨅ i, K.U (chart (s i)) : X.left.Opens) : Set X.left)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter] at hy ⊢
    exact fun i => mapsTo (s i) (hy i)
  let pull (n : ℕ) (s : Fin (n + 1) → L.ι) :
      (structureSections X).obj (op (inter K.U (chart ∘ s))) ⟶
        (structureSections Y).obj (op (inter L.U s)) :=
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom (inter K.U (chart ∘ s))
    letI := Scheme.TwoAffineOpenCover.algebraOfHom Y.hom (inter L.U s)
    ModuleCat.ofHom
      (AbelianDeformMorphism.pullSections f.left f.w (tupleMapsTo n s)).toLinearMap
  let component (n : ℕ) : (structureCech X K).X n ⟶ (structureCech Y L).X n :=
    Stacks.CategoryTheory.CechComplex.lift L.U (structureSections Y) fun s =>
      π K.U (structureSections X) n (chart ∘ s) ≫ pull n s
  have component_π (n : ℕ) (s : Fin (n + 1) → L.ι) :
      component n ≫ π L.U (structureSections Y) n s =
        π K.U (structureSections X) n (chart ∘ s) ≫ pull n s :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π L.U (structureSections Y) _ s
  refine ⟨chart, mapsTo, tupleMapsTo, ⟨component, ?_⟩, ?_⟩
  · intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply Stacks.CategoryTheory.CechComplex.hom_ext L.U (structureSections Y)
    intro s
    rw [Category.assoc, Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      component_π, ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      Preadditive.comp_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    refine Finset.sum_congr rfl (fun i _ => congrArg (fun a => (-1 : ℤ) ^ (i : ℕ) • a) ?_)
    rw [← Category.assoc, component_π, Category.assoc, Category.assoc]
    apply congrArg (fun a => π K.U (structureSections X) n (chart ∘ (s ∘ i.succAbove)) ≫ a)
    apply ConcreteCategory.hom_ext
    intro a
    change ((f.left.appLE _ _ (tupleMapsTo n (s ∘ i.succAbove)) ≫
      Y.left.presheaf.map (interMap L.U s i.succAbove).op).hom a) =
        ((X.left.presheaf.map (interMap K.U (chart ∘ s) i.succAbove).op ≫
          f.left.appLE _ _ (tupleMapsTo (n + 1) s)).hom a)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rfl
  · intro n s z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (component_π n s)) z

#print axioms cechPullbackOfCharts

private def cechPullback_comp {X Y Z : Over B} {f : Y ⟶ X} {g : Z ⟶ Y}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {M : Z.left.OrderedAffineCover}
    (F : CechPullback f K L) (G : CechPullback g L M) : CechPullback (g ≫ f) K M :=
  cechPullbackOfCharts (g ≫ f) K M (F.chart ∘ G.chart) fun i => by
    refine (G.mapsTo i).trans ?_
    intro z hz
    exact F.mapsTo (G.chart i) hz

#print axioms cechPullback_comp

section AffineComparison

private theorem structureCech_affine_exactAt (X : Over B) [IsSeparated X.hom]
    {W : X.left.Opens} (K : X.left.OrderedAffineCoverOf W) (hW : IsAffineOpen W)
    (n : ℕ) : ((cechComplexFunctor K.U).obj (structureSections X)).ExactAt (n + 1) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections X.hom
  let S : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of X.left) :=
    structureSections X ⋙ forgetModuleScalars k
  let C := Stacks.Cech.orderedCechComplex K.U S
  have hd (i : ℕ) (x : C.X i) :
      (C.d i (i + 1)) x = K.d X.hom i x := by
    change ((Stacks.Cech.orderedCechComplex K.U S).d i (i + 1)) x = _
    rw [Stacks.Cech.orderedCechComplex_d]
    funext s
    exact (K.d_apply X.hom i x s).symm
  have hC : C.ExactAt (n + 1) := by
    have hprev := (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)
    have hnext := (ComplexShape.up ℕ).next_eq'
      (show (ComplexShape.up ℕ).Rel (n + 1) (n + 2) from rfl)
    rw [C.exactAt_iff' n (n + 1) (n + 2) hprev hnext, ShortComplex.ab_exact_iff]
    intro x hx
    change (C.d (n + 1) (n + 2)) x = 0 at hx
    rw [hd] at hx
    obtain ⟨y, hy⟩ := K.ker_d_succ_le_range_d_of_isAffineOpen X.hom hW n (LinearMap.mem_ker.mpr hx)
    exact ⟨y, (hd n y).trans hy⟩
  let hIso := Stacks.Cech.orderedCechHomologyIso K.U S (n + 1)
  have hAb : ((cechComplexFunctor K.U).obj S).ExactAt (n + 1) :=
    (((cechComplexFunctor K.U).obj S).exactAt_iff_isZero_homology (n + 1)).mpr
      (((C.exactAt_iff_isZero_homology (n + 1)).mp hC).of_iso hIso.symm)
  have hForget := (exactAt_iff_of_quasiIsoAt (cechForgetIso K.U (structureSections X)).hom
    (n + 1)).mpr hAb
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
  rw [HomologicalComplex.exactAt_iff, ShortComplex.ab_exact_iff] at hForget
  exact hForget

#print axioms structureCech_affine_exactAt

private def structureCech_openAugmentation (X : Over B)
    {W : X.left.Opens} (K : X.left.OrderedAffineCoverOf W) :
    (CochainComplex.single₀ (ModuleCat k)).obj ((structureSections X).obj (op W)) ⟶
      (cechComplexFunctor K.U).obj (structureSections X) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨structureOpenAug X K.U K.le, structureOpenAug_comp_d X K.U K.le⟩

private theorem structureCech_openAugmentation_f_zero_π (X : Over B)
    {W : X.left.Opens} (K : X.left.OrderedAffineCoverOf W) (s : Fin 1 → K.ι) :
    (structureCech_openAugmentation X K).f 0 ≫ π K.U (structureSections X) 0 s =
      (structureSections X).map (homOfLE (tuple_le_open X K.le s)).op := by
  rw [structureCech_openAugmentation, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact structureOpenAug_π X K.U K.le s

private theorem structureCech_openAugmentation_quasiIso (X : Over B) [IsSeparated X.hom]
    {W : X.left.Opens} (K : X.left.OrderedAffineCoverOf W) (hW : IsAffineOpen W) :
    QuasiIso (structureCech_openAugmentation X K) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have h₀ : (structureCech_openAugmentation X K).f 0 = structureOpenAug X K.U K.le :=
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
      constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        obtain ⟨x, hx, _⟩ := structureOpenZero_glue X K.U K.le K.iSup_eq.ge z hz
        change ∃ x, ((structureCech_openAugmentation X K).f 0).hom x = z
        rw [h₀]
        exact ⟨x, cechFamily_ext K.U fun s => (structureOpenAug_apply_π X K.U K.le x s).trans (hx s)⟩
      · change Mono ((structureCech_openAugmentation X K).f 0)
        rw [h₀]
        exact (ModuleCat.mono_iff_injective (structureOpenAug X K.U K.le)).mpr
          (structureOpenAug_injective X K.U K.le K.iSup_eq.ge)
    · rfl
    · rfl
    · exact ((cechComplexFunctor K.U).obj (structureSections X)).shape 0 0 (by decide)
  | succ n =>
    exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n)).mpr
      (structureCech_affine_exactAt X K hW n)

private theorem structureCech_restrict_inter (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) {W : X.left.Opens} (hW : IsAffineOpen W)
    {n : ℕ} (s : Fin (n + 1) → K.ι) :
    inter (K.restrict X.hom hW).U s = inter K.U s ⊓ W := by
  change inter (fun i : K.ι => K.U i ⊓ W) s = inter K.U s ⊓ W
  rw [inter_eq_iInf, inter_eq_iInf]
  refine le_antisymm (le_inf (le_iInf fun a => (iInf_le _ a).trans inf_le_left)
    ((iInf_le _ 0).trans inf_le_right)) ?_
  exact le_iInf fun a => inf_le_inf_right W (iInf_le _ a)

#print axioms structureCech_openAugmentation_f_zero_π
#print axioms structureCech_openAugmentation_quasiIso
#print axioms structureCech_restrict_inter

end AffineComparison

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
