module

import all HodgeLean.Foundations.Library.Families.CoefficientCechProductProofs
import all HodgeLean.Foundations.Library.Families.RelativeCubeSquareZeroCoefficients
import all HodgeLean.Foundations.Library.Families.StructureCechProductStepsProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn
import HodgeLean.Ported.Hironaka.Scheme.IdealSheaf.Derivative.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Affine chart coefficients for square-zero base change -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeCubeReductionCharts

open RelativeCubeSquareZeroCoefficients (kernelModule reduction_surj_ker_of_isPushout
  exists_reductionCoefficient reductionCoefficient_natural coefficient_add_of_transition_mul
  correct_transition isUnit_of_squareZero_reduction)
open StructureCechProduct (CoefficientSections appLESquare chartMap pullbackCoefficient
  relative_algebraMap restrictCoefficient CoefficientOneCochain IsCoefficientCocycle
  IsCoefficientCoboundary)
open WeilModuliSmallLiftRosatiRigid (restrictSection)

variable {S T X Y : Scheme.{u}} [IsAffine S] [IsAffine T]
  {f : X ⟶ T} {g : Y ⟶ S} {i : Y ⟶ X} {j : S ⟶ T}

private theorem chartSectionPushout (sq : IsPullback i g f j)
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout j.appTop (f.appLE ⊤ U le_top)
      (g.appLE ⊤ (i ⁻¹ᵁ U) le_top) (i.app U) := by
  haveI : IsAffine (U : Scheme.{u}) := hU
  have restricted : IsPullback (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ g) (U.ι ≫ f) j :=
    (isPullback_morphismRestrict i U).paste_vert sq
  refine (isPushout_appTop_of_isPullback restricted).flip.of_iso
    (Iso.refl _) (Iso.refl _) U.topIso (i ⁻¹ᵁ U).topIso ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simpa only [Iso.refl_hom, Category.id_comp] using U.ι_comp_appTop_topIso_hom f
  · simpa only [Iso.refl_hom, Category.id_comp] using (i ⁻¹ᵁ U).ι_comp_appTop_topIso_hom g
  · simpa only [Scheme.Hom.appLE_eq_app] using morphismRestrict_appTop_comp_topIso_hom i U

private theorem flat_chartAlgebra (f : X ⟶ T) [Flat f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
    Module.Flat Γ(T, ⊤) Γ(X, U) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
  haveI : IsAffine (U : Scheme.{u}) := hU
  have flatTop := (U.ι ≫ f).flat_appTop
  have flatIso : U.topIso.hom.hom.Flat :=
    RingHom.Flat.of_bijective U.topIso.commRingCatIsoToRingEquiv.bijective
  have eq := (relative_algebraMap f U).trans (U.ι_comp_appTop_topIso_hom f).symm
  have eqHom : algebraMap Γ(T, ⊤) Γ(X, U) = U.topIso.hom.hom.comp (U.ι ≫ f).appTop.hom :=
    congrArg CommRingCat.Hom.hom eq
  apply RingHom.flat_algebraMap_iff.mp
  rw [eqHom]
  exact flatTop.comp flatIso

private theorem exists_chartReductionCoefficient (sq : IsPullback i g f j) [Flat f]
    (hj : Function.Surjective j.appTop.hom)
    (hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥)
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (i ⁻¹ᵁ U)
    letI := kernelModule j.appTop.hom hj hJ
    Function.Surjective (i.app U).hom ∧
      RingHom.ker (i.app U).hom * RingHom.ker (i.app U).hom = ⊥ ∧
      ∃ coeff : Γ(Y, i ⁻¹ᵁ U) ⊗[Γ(S, ⊤)] RingHom.ker j.appTop.hom →+ Γ(X, U),
        (∀ b a, coeff ((i.app U).hom b ⊗ₜ[Γ(S, ⊤)] a) =
          b * algebraMap Γ(T, ⊤) Γ(X, U) a.val) ∧
        Function.Injective coeff ∧ Set.range coeff = (RingHom.ker (i.app U).hom : Set Γ(X, U)) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (i ⁻¹ᵁ U)
  letI := kernelModule j.appTop.hom hj hJ
  haveI := flat_chartAlgebra f hU
  have hs : IsPushout (CommRingCat.ofHom j.appTop.hom)
      (CommRingCat.ofHom (algebraMap Γ(T, ⊤) Γ(X, U)))
      (CommRingCat.ofHom (algebraMap Γ(S, ⊤) Γ(Y, i ⁻¹ᵁ U))) (CommRingCat.ofHom (i.app U).hom) := by
    rw [relative_algebraMap f, relative_algebraMap g]
    exact chartSectionPushout sq hU
  obtain ⟨hi, hker⟩ := reduction_surj_ker_of_isPushout j.appTop.hom hj (i.app U).hom hs
  refine ⟨hi, ?_, exists_reductionCoefficient j.appTop.hom hj hJ (i.app U).hom hs⟩
  rw [hker, ← Ideal.map_mul, hJ, Ideal.map_bot]

/-- Pullback on the reduced tensor sections agrees with pullback in the reduction kernel. -/
private theorem chartReductionCoefficient_natural {X' Y' : Scheme.{u}}
    {f' : X' ⟶ T} {g' : Y' ⟶ S} {i' : Y' ⟶ X'}
    (w : X' ⟶ X) (v : Y' ⟶ Y) (hw : w ≫ f = f') (hv : v ≫ g = g')
    (hsq : i' ≫ w = v ≫ i) {U : X.Opens} {V : X'.Opens}
    (h : V ≤ w ⁻¹ᵁ U) (h' : i' ⁻¹ᵁ V ≤ v ⁻¹ᵁ (i ⁻¹ᵁ U))
    (hj : Function.Surjective j.appTop.hom)
    (hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥)
    (hi : Function.Surjective (i.app U).hom) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f' ≫ T.isoSpec.hom) V
    letI := kernelModule j.appTop.hom hj hJ
    ∀ (coeff : CoefficientSections (RingHom.ker j.appTop.hom) g (i ⁻¹ᵁ U) →+ Γ(X, U))
      (coeff' : CoefficientSections (RingHom.ker j.appTop.hom) g' (i' ⁻¹ᵁ V) →+ Γ(X', V)),
      (∀ b a, coeff ((i.app U).hom b ⊗ₜ[Γ(S, ⊤)] a) =
        b * algebraMap Γ(T, ⊤) Γ(X, U) a.val) →
      (∀ b a, coeff' ((i'.app V).hom b ⊗ₜ[Γ(S, ⊤)] a) =
        b * algebraMap Γ(T, ⊤) Γ(X', V) a.val) →
      ∀ z, (w.appLE U V h).hom (coeff z) =
        coeff' (pullbackCoefficient (RingHom.ker j.appTop.hom) g g' v hv h' z) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f' ≫ T.isoSpec.hom) V
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (i ⁻¹ᵁ U)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g' ≫ S.isoSpec.hom) (i' ⁻¹ᵁ V)
  letI := kernelModule j.appTop.hom hj hJ
  intro coeff coeff' hcoeff hcoeff' z
  have hwSpec : w ≫ (f ≫ T.isoSpec.hom) = f' ≫ T.isoSpec.hom :=
    (Category.assoc w f T.isoSpec.hom).symm.trans (congrArg (· ≫ T.isoSpec.hom) hw)
  have hvSpec : v ≫ (g ≫ S.isoSpec.hom) = g' ≫ S.isoSpec.hom :=
    (Category.assoc v g S.isoSpec.hom).symm.trans (congrArg (· ≫ S.isoSpec.hom) hv)
  let m := chartMap w hwSpec h
  let n := chartMap v hvSpec h'
  have hcomm (b : Γ(X, U)) : n ((i.app U).hom b) = (i'.app V).hom (m b) := by
    have happ := appLESquare i i' w v hsq h h'
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app] at happ
    exact congrArg (fun k : Γ(X, U) ⟶ Γ(Y', i' ⁻¹ᵁ V) => k.hom b) happ.symm
  change m (coeff z) = coeff' (n.toLinearMap.rTensor (RingHom.ker j.appTop.hom) z)
  exact reductionCoefficient_natural j.appTop.hom hj hJ (i.app U).hom hi (i'.app V).hom
    m n hcomm coeff coeff' hcoeff hcoeff' z

/-- The reduction coefficient map commutes with restriction to a smaller open. -/
private theorem chartReductionCoefficient_restrict {U V : X.Opens} (h : V ≤ U)
    (hj : Function.Surjective j.appTop.hom)
    (hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥)
    (hi : Function.Surjective (i.app U).hom) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) V
    letI := kernelModule j.appTop.hom hj hJ
    ∀ (coeff : CoefficientSections (RingHom.ker j.appTop.hom) g (i ⁻¹ᵁ U) →+ Γ(X, U))
      (coeff' : CoefficientSections (RingHom.ker j.appTop.hom) g (i ⁻¹ᵁ V) →+ Γ(X, V)),
      (∀ b a, coeff ((i.app U).hom b ⊗ₜ[Γ(S, ⊤)] a) =
        b * algebraMap Γ(T, ⊤) Γ(X, U) a.val) →
      (∀ b a, coeff' ((i.app V).hom b ⊗ₜ[Γ(S, ⊤)] a) =
        b * algebraMap Γ(T, ⊤) Γ(X, V) a.val) →
      ∀ z, restrictSection h (coeff z) =
        coeff' (restrictCoefficient (RingHom.ker j.appTop.hom) g
          ((TopologicalSpace.Opens.map i.base).monotone h) z) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) V
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (i ⁻¹ᵁ U)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (i ⁻¹ᵁ V)
  letI := kernelModule j.appTop.hom hj hJ
  intro coeff coeff' hcoeff hcoeff' z
  let h' : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U := (TopologicalSpace.Opens.map i.base).monotone h
  have hsq : i ≫ 𝟙 X = 𝟙 Y ≫ i := (Category.comp_id i).trans (Category.id_comp i).symm
  have hmap : (chartMap (𝟙 Y) (Category.id_comp (g ≫ S.isoSpec.hom)) h').toLinearMap =
      (OModulePresheaf.unit (g ≫ S.isoSpec.hom)).res h' := by
    refine LinearMap.ext fun b => ?_
    change ((𝟙 Y : Y ⟶ Y).appLE (i ⁻¹ᵁ U) (i ⁻¹ᵁ V) h').hom b =
      (Y.presheaf.map (homOfLE h').op).hom b
    exact congrArg (fun k : Γ(Y, i ⁻¹ᵁ U) ⟶ Γ(Y, i ⁻¹ᵁ V) => k.hom b) (Category.id_comp _)
  have hn := chartReductionCoefficient_natural (𝟙 X) (𝟙 Y) (Category.id_comp f)
    (Category.id_comp g) hsq h h' hj hJ hi coeff coeff' hcoeff hcoeff' z
  change ((𝟙 X : X ⟶ X).appLE U V h).hom (coeff z) =
    coeff' ((chartMap (𝟙 Y) (Category.id_comp (g ≫ S.isoSpec.hom)) h').toLinearMap.rTensor
      (RingHom.ker j.appTop.hom) z) at hn
  rw [hmap] at hn
  have happ : (𝟙 X : X ⟶ X).appLE U V h = X.presheaf.map (homOfLE h).op :=
    Category.id_comp _
  rw [happ] at hn
  exact hn

/-- Normalized multiplicative transitions give an additive Čech cocycle on the reduced charts. -/
private theorem exists_coefficientCocycle_of_transitions (sq : IsPullback i g f j) [Flat f]
    (hj : Function.Surjective j.appTop.hom)
    (hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥)
    {A : Type u} (W : A → X.Opens)
    (hW₂ : ∀ a b, IsAffineOpen (W a ⊓ W b))
    (hW₃ : ∀ a b c, IsAffineOpen (W a ⊓ W b ⊓ W c))
    (t : ∀ a b, Γ(X, W a ⊓ W b))
    (ht : ∀ a b, (i.app (W a ⊓ W b)).hom (t a b) = 1)
    (hmul : ∀ a b c,
      restrictSection (V := W a ⊓ W b ⊓ W c) inf_le_left (t a b) *
        restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (t b c) =
      restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (t a c)) :
    letI := kernelModule j.appTop.hom hj hJ
    ∀ (coeff : ∀ U : X.affineOpens,
        CoefficientSections (RingHom.ker j.appTop.hom) g (i ⁻¹ᵁ U.1) →+ Γ(X, U.1)),
      (∀ U : X.affineOpens,
        letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U.1
        ∀ b a, coeff U ((i.app U.1).hom b ⊗ₜ[Γ(S, ⊤)] a) =
          b * algebraMap Γ(T, ⊤) Γ(X, U.1) a.val) →
      (∀ U, Function.Injective (coeff U) ∧
        Set.range (coeff U) = (RingHom.ker (i.app U.1).hom : Set Γ(X, U.1))) →
      ∃ z : CoefficientOneCochain (RingHom.ker j.appTop.hom) g (fun a => i ⁻¹ᵁ W a),
        IsCoefficientCocycle (RingHom.ker j.appTop.hom) g (fun a => i ⁻¹ᵁ W a) z ∧
          ∀ a b, coeff ⟨W a ⊓ W b, hW₂ a b⟩ (z a b) = t a b - 1 := by
  letI := kernelModule j.appTop.hom hj hJ
  intro coeff hcoeff hker
  have hex (a b : A) : ∃ x, coeff ⟨W a ⊓ W b, hW₂ a b⟩ x = t a b - 1 := by
    change t a b - 1 ∈ Set.range (coeff ⟨W a ⊓ W b, hW₂ a b⟩)
    rw [(hker ⟨W a ⊓ W b, hW₂ a b⟩).2]
    change (i.app (W a ⊓ W b)).hom (t a b - 1) = 0
    rw [map_sub, ht, map_one, sub_self]
  choose z hz using hex
  refine ⟨z, ?_, hz⟩
  intro a b c
  let V : X.affineOpens := ⟨W a ⊓ W b ⊓ W c, hW₃ a b c⟩
  have hstep (d e : A) (hle : V.1 ≤ W d ⊓ W e) :
      coeff V (restrictCoefficient (RingHom.ker j.appTop.hom) g
        ((TopologicalSpace.Opens.map i.base).monotone hle) (z d e)) =
      restrictSection hle (t d e) - 1 := by
    let U : X.affineOpens := ⟨W d ⊓ W e, hW₂ d e⟩
    have hs := (exists_chartReductionCoefficient sq hj hJ U.2).1
    rw [← chartReductionCoefficient_restrict (f := f) hle hj hJ hs (coeff U) (coeff V)
      (hcoeff U) (hcoeff V), hz, map_sub, map_one]
  have hred (d e : A) (hle : V.1 ≤ W d ⊓ W e) :
      (i.app V.1).hom (restrictSection hle (t d e)) = 1 := by
    have hm : restrictSection hle (t d e) - 1 ∈ Set.range (coeff V) :=
      ⟨_, hstep d e hle⟩
    rw [(hker V).2] at hm
    exact sub_eq_zero.mp (by
      simpa only [map_sub, map_one] using (RingHom.mem_ker.mp hm))
  have h₁ : V.1 ≤ W a ⊓ W b := inf_le_left
  have h₂ : V.1 ≤ W b ⊓ W c := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have h₃ : V.1 ≤ W a ⊓ W c := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  exact coefficient_add_of_transition_mul (i.app V.1).hom
    (exists_chartReductionCoefficient sq hj hJ V.2).2.1
    (hred a b h₁) (hred b c h₂) (hmul a b c) (coeff V) (hker V).1
    (hstep a b h₁) (hstep b c h₂) (hstep a c h₃)

/-- A coefficient coboundary gives compatible unit corrections that reduce to one. -/
private theorem exists_transitionCorrection_of_coefficientCoboundary
    (sq : IsPullback i g f j) [Flat f]
    (hj : Function.Surjective j.appTop.hom)
    (hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥)
    {A : Type u} (W : A → X.Opens) (hW₁ : ∀ a, IsAffineOpen (W a))
    (hW₂ : ∀ a b, IsAffineOpen (W a ⊓ W b))
    (t : ∀ a b, Γ(X, W a ⊓ W b))
    (ht : ∀ a b, (i.app (W a ⊓ W b)).hom (t a b) = 1) :
    letI := kernelModule j.appTop.hom hj hJ
    ∀ (coeff : ∀ U : X.affineOpens,
        CoefficientSections (RingHom.ker j.appTop.hom) g (i ⁻¹ᵁ U.1) →+ Γ(X, U.1)),
      (∀ U : X.affineOpens,
        letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ T.isoSpec.hom) U.1
        ∀ b a, coeff U ((i.app U.1).hom b ⊗ₜ[Γ(S, ⊤)] a) =
          b * algebraMap Γ(T, ⊤) Γ(X, U.1) a.val) →
      (∀ U, Set.range (coeff U) = (RingHom.ker (i.app U.1).hom : Set Γ(X, U.1))) →
      ∀ {z : CoefficientOneCochain (RingHom.ker j.appTop.hom) g (fun a => i ⁻¹ᵁ W a)},
        (∀ a b, coeff ⟨W a ⊓ W b, hW₂ a b⟩ (z a b) = t a b - 1) →
        IsCoefficientCoboundary (RingHom.ker j.appTop.hom) g (fun a => i ⁻¹ᵁ W a) z →
        ∃ c : ∀ a, Γ(X, W a),
          (∀ a, IsUnit (c a) ∧ (i.app (W a)).hom (c a) = 1) ∧
          ∀ a b, t a b * restrictSection inf_le_left (c a) =
            restrictSection inf_le_right (c b) := by
  letI := kernelModule j.appTop.hom hj hJ
  intro coeff hcoeff hker z hz hboundary
  obtain ⟨s, hs⟩ := hboundary
  have hzero (U : X.affineOpens) (x : CoefficientSections (RingHom.ker j.appTop.hom) g
      (i ⁻¹ᵁ U.1)) : (i.app U.1).hom (coeff U x) = 0 := by
    have hm : coeff U x ∈ Set.range (coeff U) := ⟨x, rfl⟩
    rw [hker U] at hm
    exact RingHom.mem_ker.mp hm
  let d (a : A) : Γ(X, W a) := coeff ⟨W a, hW₁ a⟩ (s a)
  refine ⟨fun a => 1 + d a, ?_, ?_⟩
  · intro a
    have hd₀ : (i.app (W a)).hom (d a) = 0 := hzero ⟨W a, hW₁ a⟩ (s a)
    have hred : (i.app (W a)).hom (1 + d a) = 1 := by
      rw [map_add, map_one, hd₀, add_zero]
    obtain ⟨hSurj, hSquare, _⟩ := exists_chartReductionCoefficient sq hj hJ (hW₁ a)
    refine ⟨isUnit_of_squareZero_reduction _ hSurj hSquare ?_, hred⟩
    rw [hred]
    exact isUnit_one
  · intro a b
    let V : X.affineOpens := ⟨W a ⊓ W b, hW₂ a b⟩
    let ha : V.1 ≤ W a := inf_le_left
    let hb : V.1 ≤ W b := inf_le_right
    have hres (e : A) (hle : V.1 ≤ W e) : restrictSection hle (d e) =
        coeff V (restrictCoefficient (RingHom.ker j.appTop.hom) g
          ((TopologicalSpace.Opens.map i.base).monotone hle) (s e)) :=
      chartReductionCoefficient_restrict (f := f) hle hj hJ
        (exists_chartReductionCoefficient sq hj hJ (hW₁ e)).1
        (coeff ⟨W e, hW₁ e⟩) (coeff V) (hcoeff ⟨W e, hW₁ e⟩) (hcoeff V) (s e)
    have hcochain : z a b = restrictCoefficient (RingHom.ker j.appTop.hom) g
        ((TopologicalSpace.Opens.map i.base).monotone hb) (s b) -
        restrictCoefficient (RingHom.ker j.appTop.hom) g
          ((TopologicalSpace.Opens.map i.base).monotone ha) (s a) := hs a b
    have hd : t a b - 1 = restrictSection hb (d b) - restrictSection ha (d a) := by
      rw [hres a ha, hres b hb, ← map_sub, ← hcochain]
      exact (hz a b).symm
    have hd₀ : (i.app V.1).hom (restrictSection ha (d a)) = 0 := by
      rw [hres a ha, hzero]
    have hcorrect := correct_transition (i.app V.1).hom
      (exists_chartReductionCoefficient sq hj hJ V.2).2.1 (ht a b) hd₀ hd
    simpa only [map_add, map_one] using hcorrect

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul in
open AlgebraicGeometry.Scheme.Modules.FramePullback
  (smulHom smulHom_app_apply resTop res_resTop) in
/-- Unit corrections to the transitions glue the local generators into a global frame. -/
private theorem exists_lineFrame_of_transitionCorrection {A : Type u}
    (M : X.Modules) (W : A → X.Opens) (hW : ⨆ a, W a = ⊤)
    (frame : ∀ a, Γ(M, W a))
    (hframe : ∀ a, Scheme.Modules.IsFrameOn (frame a) (W a))
    (t : ∀ a b, Γ(X, W a ⊓ W b))
    (ht : ∀ a b, M.presheaf.map (homOfLE inf_le_left).op (frame a) =
      t a b • M.presheaf.map (homOfLE inf_le_right).op (frame b))
    (c : ∀ a, Γ(X, W a)) (hu : ∀ a, IsUnit (c a))
    (hc : ∀ a b, t a b * restrictSection inf_le_left (c a) =
      restrictSection inf_le_right (c b)) :
    ∃ e : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅ M,
      ∀ a, Scheme.Modules.Hom.app e.hom (W a) (1 : Γ(X, W a)) = c a • frame a := by
  let corrected (a : A) : Γ(M, W a) := c a • frame a
  have compatible : TopCat.Presheaf.IsCompatible M.presheaf W corrected := by
    intro a b
    change M.presheaf.map (homOfLE inf_le_left).op (c a • frame a) =
      M.presheaf.map (homOfLE inf_le_right).op (c b • frame b)
    rw [M.map_smul, M.map_smul]
    change restrictSection inf_le_left (c a) •
        M.presheaf.map (homOfLE inf_le_left).op (frame a) =
      restrictSection inf_le_right (c b) •
        M.presheaf.map (homOfLE inf_le_right).op (frame b)
    rw [ht a b, ← mul_smul, mul_comm (restrictSection inf_le_left (c a)), hc a b]
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ W ⊤
    (fun a => homOfLE (le_top : W a ≤ ⊤)) (le_of_eq hW.symm) corrected compatible
  let φ := smulHom M s
  have hs' (a : A) : resTop M (W a) s = corrected a := hs a
  have hφ : @IsIso X.Modules _ _ M φ := by
    apply Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top φ W hW
    intro a V h
    have hlocal : resTop M V s = M.presheaf.map (homOfLE h).op (corrected a) := by
      rw [← hs' a]
      exact (res_resTop M h s).symm
    apply (ConcreteCategory.isIso_iff_bijective _).2
    change Function.Bijective (fun r : Γ(X, V) => (smulHom M s).app V r)
    simp only [smulHom_app_apply, hlocal]
    exact (Scheme.Modules.GlueT2.isFrameOn_unit_smul (hframe a) (c a) (hu a)).bijective h h
  refine ⟨@asIso X.Modules _ _ M φ hφ, fun a => ?_⟩
  change (smulHom M s).app (W a) (1 : Γ(X, W a)) = c a • frame a
  simpa only [smulHom_app_apply, one_smul] using hs' a

section LocalFrames

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul
open AlgebraicGeometry.Scheme.Modules.FramePullback (F eta eta_smul res res_smul res_eta
  res_res resTop res_resTop)

/-- A frame on an affine chart can be rescaled to lift the prescribed reduced frame. -/
private theorem exists_frame_lifting {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) (hs : Scheme.Modules.IsFrameOn s U)
    (s₀ : Γ(F i M, i ⁻¹ᵁ U)) (hs₀ : Scheme.Modules.IsFrameOn s₀ (i ⁻¹ᵁ U))
    (hi : Function.Surjective (i.app U).hom)
    (hI : RingHom.ker (i.app U).hom * RingHom.ker (i.app U).hom = ⊥) :
    ∃ m : Γ(M, U), Scheme.Modules.IsFrameOn m U ∧ eta i M U m = s₀ := by
  have hred : Scheme.Modules.IsFrameOn (eta i M U s) (i ⁻¹ᵁ U) := hs.pullbackLocalSection i
  obtain ⟨r, hr, _⟩ := hred.existsUnique le_rfl le_rfl s₀
  have hr' : r • eta i M U s = s₀ := by
    simpa only [Scheme.Modules.GlueT2.map_refl] using hr
  have hrUnit : IsUnit r := hred.isUnit_of_isFrameOn_smul _ le_rfl le_rfl r (hr.symm ▸ hs₀)
  obtain ⟨b, hb⟩ := hi r
  have hbUnit : IsUnit b := isUnit_of_squareZero_reduction (i.app U).hom hi hI (hb.symm ▸ hrUnit)
  refine ⟨b • s, Scheme.Modules.GlueT2.isFrameOn_unit_smul hs b hbUnit, ?_⟩
  rw [eta_smul]
  change (i.app U).hom b • eta i M U s = s₀
  rw [hb, hr']

/-- An invertible module has an affine cover whose frames lift the chosen global reduced frame. -/
private theorem exists_affineCover_frames_lifting (sq : IsPullback i g f j) [Flat f]
    (hj : Function.Surjective j.appTop.hom)
    (hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥)
    {M : X.Modules} (hM : M.IsInvertible)
    (σ : Γ(F i M, ⊤)) (hσ : Scheme.Modules.IsFrameOn σ ⊤) :
    ∃ (W : X → X.Opens) (frame : ∀ a, Γ(M, W a)),
      (∀ a, IsAffineOpen (W a)) ∧ (⨆ a, W a) = ⊤ ∧
        (∀ a, Scheme.Modules.IsFrameOn (frame a) (W a)) ∧
        ∀ a, eta i M (W a) (frame a) = resTop (F i M) (i ⁻¹ᵁ W a) σ := by
  have localFrame (a : X) : ∃ (U : X.Opens) (m : Γ(M, U)),
      IsAffineOpen U ∧ a ∈ U ∧ Scheme.Modules.IsFrameOn m U ∧
        eta i M U m = resTop (F i M) (i ⁻¹ᵁ U) σ := by
    obtain ⟨V, s, ha, hs⟩ := hM.exists_isFrameOn a
    obtain ⟨_, ⟨U, hU, rfl⟩, haU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show a ∈ (V : Set X) from ha) V.isOpen
    have hsU : Scheme.Modules.IsFrameOn (res M hUV s) U :=
      (hs.map (homOfLE hUV)).mono hUV
    have hσU : Scheme.Modules.IsFrameOn (resTop (F i M) (i ⁻¹ᵁ U) σ) (i ⁻¹ᵁ U) :=
      (hσ.map (homOfLE le_top)).mono le_top
    obtain ⟨hi, hI, _⟩ := exists_chartReductionCoefficient sq hj hJ hU
    obtain ⟨m, hm, hred⟩ := exists_frame_lifting (i := i) (res M hUV s) hsU _ hσU hi hI
    exact ⟨U, m, hU, haU, hm, hred⟩
  choose W frame hWaff hWa hframe hred using localFrame
  refine ⟨W, frame, hWaff, top_unique (fun a _ => ?_), hframe, hred⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, hWa a⟩

/-- Local frames lifting the same reduced frame have normalized, multiplicative transitions. -/
private theorem exists_transitions_of_frame_lifts {A : Type u} (M : X.Modules) (W : A → X.Opens)
    (frame : ∀ a, Γ(M, W a)) (hframe : ∀ a, Scheme.Modules.IsFrameOn (frame a) (W a))
    (σ : Γ(F i M, ⊤)) (hσ : Scheme.Modules.IsFrameOn σ ⊤)
    (hlift : ∀ a, eta i M (W a) (frame a) = resTop (F i M) (i ⁻¹ᵁ W a) σ) :
    ∃ t : ∀ a b, Γ(X, W a ⊓ W b),
      (∀ a b, res M inf_le_left (frame a) = t a b • res M inf_le_right (frame b)) ∧
      (∀ a b, (i.app (W a ⊓ W b)).hom (t a b) = 1) ∧
      ∀ a b c,
        restrictSection (V := W a ⊓ W b ⊓ W c) inf_le_left (t a b) *
          restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (t b c) =
        restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (t a c) := by
  have transition (a b : A) : ∃ t : Γ(X, W a ⊓ W b),
      res M inf_le_left (frame a) = t • res M inf_le_right (frame b) := by
    obtain ⟨t, ht, _⟩ := (hframe b).existsUnique inf_le_right inf_le_right
      (res M inf_le_left (frame a))
    exact ⟨t, ht.symm⟩
  choose t ht using transition
  have reduce {V : X.Opens} (a : A) (hV : V ≤ W a) :
      eta i M V (res M hV (frame a)) = resTop (F i M) (i ⁻¹ᵁ V) σ := by
    rw [← res_eta, hlift a, res_resTop]
  refine ⟨t, ht, ?_, ?_⟩
  · intro a b
    let V := W a ⊓ W b
    have h := congrArg (eta i M V) (ht a b)
    rw [eta_smul, reduce a inf_le_left, reduce b inf_le_right] at h
    apply (hσ.bijective (W := i ⁻¹ᵁ V) le_top le_top).1
    simpa only [one_smul] using h.symm
  · intro a b c
    let V := W a ⊓ W b ⊓ W c
    have ha : V ≤ W a := inf_le_left.trans inf_le_left
    have hb : V ≤ W b := inf_le_left.trans inf_le_right
    have hc : V ≤ W c := inf_le_right
    have restrictTransition (d e : A) (hd : V ≤ W d) (he : V ≤ W e) :
        res M hd (frame d) = restrictSection (le_inf hd he) (t d e) • res M he (frame e) := by
      have h : res M (le_inf hd he) (res M inf_le_left (frame d)) =
          res M (le_inf hd he) (t d e • res M inf_le_right (frame e)) :=
        congrArg (res M (le_inf hd he)) (ht d e)
      simpa only [res_smul, res_res, restrictSection] using h
    apply ((hframe c).bijective hc hc).1
    change (_ * _) • res M hc (frame c) = _ • res M hc (frame c)
    rw [mul_smul, ← restrictTransition b c hb hc, ← restrictTransition a b ha hb,
      restrictTransition a c ha hc]

end LocalFrames

#print axioms chartSectionPushout
#print axioms flat_chartAlgebra
#print axioms exists_chartReductionCoefficient
#print axioms chartReductionCoefficient_natural
#print axioms chartReductionCoefficient_restrict
#print axioms exists_coefficientCocycle_of_transitions
#print axioms exists_transitionCorrection_of_coefficientCoboundary
#print axioms exists_lineFrame_of_transitionCorrection
#print axioms exists_frame_lifting
#print axioms exists_affineCover_frames_lifting
#print axioms exists_transitions_of_frame_lifts

end HodgeLean.Foundations.Library.Families.RelativeCubeReductionCharts
