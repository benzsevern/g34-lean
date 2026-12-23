module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionDefs
import HodgeLean.Adapters.GagaMaps
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
import HodgeLean.Foundations.Library.Analytic.AnalytificationChowProjective
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionGluing
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionProjTwist
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionTwistedGenerators
import HodgeLean.Foundations.Library.BaseChange.CoherentFiniteSums
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTwistTools
import HodgeLean.Foundations.Library.ProjectiveBundle.EpiFree
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackSectionRestriction
import HodgeLean.Foundations.Program.G32Native.ProjectiveSpaceProjectiveBase
import HodgeLean.Ported.Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Submodules.FiniteSectionSubmodule
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerFrames
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Proof targets for degree-zero GAGA by projective completion -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace
open scoped Manifold ContDiff
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {S : Scheme}

private theorem splitModule_isQuasicoherent (L : Line S) : (splitModule L).IsQuasicoherent := by
  let M := unit S
  let N := L.dual.module
  have hN : N.IsInvertible := ⟨fun x ↦ by
    obtain ⟨U, hx, ⟨e⟩⟩ := L.dual.trivial x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app N ≪≫ e⟩⟩⟩
  letI : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_unit_module S
  letI : N.IsQuasicoherent :=
    HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle.isQuasicoherent_of_isInvertible hN
  let A := pairFunction M N
  letI (j : WalkingPair) : (A j).IsQuasicoherent := by
    cases j
    · exact ‹M.IsQuasicoherent›
    · exact ‹N.IsQuasicoherent›
  letI : HasFiniteBiproducts S.Modules := Abelian.hasFiniteBiproducts
  let e := biprod.uniqueUpToIso M N
    ((Bicone.toBinaryBiconeIsBilimit (biproduct.bicone A)).symm (biproduct.isBilimit A))
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso e
    (Scheme.Modules.isQuasicoherent_finite_biproduct A)

private theorem frameGenerators_bijective {L : Line S} (i : AffineFrame L) :
    Function.Bijective (fun ab : Γ(S, i.base) × Γ(S, i.base) ↦
      ab.1 • unitGenerator L i.base + ab.2 • dualGenerator i) := by
  let U : S.Opens := i.base
  let e : Γ(L.dual.module, U) ≃ₗ[Γ(S, U)] Γ(S, U) :=
    Matching.coordinateEquiv (c := L.frameCover.cocycle.dual) i.center i.subordinate
  let inl : unit S ⟶ splitModule L := biprod.inl
  let inr : L.dual.module ⟶ splitModule L := biprod.inr
  let fst : splitModule L ⟶ unit S := biprod.fst
  let snd : splitModule L ⟶ L.dual.module := biprod.snd
  let inlU : Γ(S, U) →ₗ[Γ(S, U)] Γ(splitModule L, U) := (inl.val.app (op U)).hom
  let inrU : Γ(L.dual.module, U) →ₗ[Γ(S, U)] Γ(splitModule L, U) := (inr.val.app (op U)).hom
  let fstU : Γ(splitModule L, U) →ₗ[Γ(S, U)] Γ(S, U) := (fst.val.app (op U)).hom
  let sndU : Γ(splitModule L, U) →ₗ[Γ(S, U)] Γ(L.dual.module, U) := (snd.val.app (op U)).hom
  have hfst_inl (a : Γ(S, U)) : fstU (inlU a) = a := by
    change ((inl ≫ fst).val.app (op U)) a = a
    rw [show inl ≫ fst = 𝟙 _ from biprod.inl_fst]
    rfl
  have hfst_inr (b : Γ(L.dual.module, U)) : fstU (inrU b) = 0 := by
    change ((inr ≫ fst).val.app (op U)) b = 0
    rw [show inr ≫ fst = 0 from biprod.inr_fst]
    rfl
  have hsnd_inl (a : Γ(S, U)) : sndU (inlU a) = 0 := by
    change ((inl ≫ snd).val.app (op U)) a = 0
    rw [show inl ≫ snd = 0 from biprod.inl_snd]
    rfl
  have hsnd_inr (b : Γ(L.dual.module, U)) : sndU (inrU b) = b := by
    change ((inr ≫ snd).val.app (op U)) b = b
    rw [show inr ≫ snd = 𝟙 _ from biprod.inr_snd]
    rfl
  let f := fun ab : Γ(S, U) × Γ(S, U) ↦ inlU ab.1 + inrU (e.symm ab.2)
  have hf (ab : Γ(S, U) × Γ(S, U)) :
      f ab = ab.1 • unitGenerator L i.base + ab.2 • dualGenerator i := by
    change inlU ab.1 + inrU (e.symm ab.2) = ab.1 • inlU 1 + ab.2 • inrU (e.symm 1)
    simp only [← map_smul, smul_eq_mul, mul_one]
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro ab cd h
      apply Prod.ext
      · have hp : ab.1 + 0 = cd.1 + 0 := by
          simpa only [f, map_add, hfst_inl, hfst_inr] using congrArg fstU h
        exact (add_zero ab.1).symm.trans (hp.trans (add_zero cd.1))
      · apply e.symm.injective
        have hp : 0 + e.symm ab.2 = 0 + e.symm cd.2 := by
          simpa only [f, map_add, hsnd_inl, hsnd_inr] using congrArg sndU h
        exact (zero_add (e.symm ab.2)).symm.trans (hp.trans (zero_add (e.symm cd.2)))
    · intro t
      refine ⟨(fstU t, e (sndU t)), ?_⟩
      change inlU (fstU t) + inrU (e.symm (e (sndU t))) = t
      rw [e.symm_apply_apply]
      have htotal : fst ≫ inl + snd ≫ inr = 𝟙 (splitModule L) := biprod.total
      exact congrArg (fun g : splitModule L ⟶ splitModule L ↦ g.val.app (op U) t) htotal
  exact (show f = _ from funext hf) ▸ hbij

theorem rankTwo_relativeProj_aux
    (L : Line S) :
    ∃ hqc : (splitModule L).IsQuasicoherent,
      (∀ x : S, ∃ i : AffineFrame L, x ∈ (i.base : S.Opens)) ∧
      (∀ i : AffineFrame L,
        Function.Bijective (fun ab : Γ(S, i.base) × Γ(S, i.base) ↦
          ab.1 • unitGenerator L i.base + ab.2 • dualGenerator i)) ∧
      (∀ U : S.affineOpens,
        IsPullback (affineProjectiveBundle.π Γ(S, U) Γ(splitModule L, U) ≫
          (affineOpens_isAffineOpen U).isoSpec.inv)
          (projInclusion L U) (U : S.Opens).ι (splitModule L).projectiveBundleπ) := by
  letI := splitModule_isQuasicoherent L
  refine ⟨inferInstance, ?_, frameGenerators_bijective, ?_⟩
  · intro x
    have hx : x ∈ L.frameCover.opens x := (L.trivial x).choose_spec.1
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hle⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hx (L.frameCover.opens x).isOpen
    exact ⟨⟨x, ⟨U, hU⟩, hle⟩, hxU⟩
  · intro U
    exact (projectiveBundleGluingData (splitModule L)).isPullback_natTrans_ι_toBase U

private abbrev unitBasicOpen (L : Line S) (U : S.affineOpens) :
    (affineProjectiveBundle Γ(S, U) Γ(splitModule L, U)).Opens :=
  Proj.basicOpen _ (SymmetricAlgebra.ι _ _ (unitGenerator L U))

private theorem restriction_unitGenerator (L : Line S) {U V : S.affineOpens} (f : U ⟶ V) :
    (splitModule L).restrictionMap f.le (unitGenerator L V) = unitGenerator L U := by
  have hn := (biprod.inl : unit S ⟶ splitModule L).val.naturality
    (homOfLE (X := S.Opens) f.le).op
  have h := ConcreteCategory.congr_hom hn (1 : Γ(S, V))
  change ((biprod.inl : unit S ⟶ splitModule L).val.app (op (U : S.Opens)))
    ((S.presheaf.map (homOfLE (X := S.Opens) f.le).op) 1) = _ at h
  rw [map_one] at h
  exact h.symm

private theorem preimage_unitBasicOpen (L : Line S) [(splitModule L).IsQuasicoherent]
    {U V : S.affineOpens} (f : U ⟶ V) :
    (projectiveBundleFunctor (splitModule L)).map f ⁻¹ᵁ unitBasicOpen L V =
      unitBasicOpen L U := by
  let φ := (S.presheaf.map (homOfLE (X := S.Opens) f.le).op).hom
  let g := (splitModule L).restrictionMap f.le
  let w := unitGenerator L V
  have hg : SymmetricAlgebra.gradedMap φ g (SymmetricAlgebra.ι _ _ w) =
      SymmetricAlgebra.ι _ _ (unitGenerator L U) :=
    (SymmetricAlgebra.gradedMap_ι φ g w).trans
      (congrArg (SymmetricAlgebra.ι Γ(S, U) Γ(splitModule L, U)) (restriction_unitGenerator L f))
  calc
    _ = Proj.basicOpen (SymmetricAlgebra.grading Γ(S, U) Γ(splitModule L, U))
        (SymmetricAlgebra.gradedMap φ g (SymmetricAlgebra.ι _ _ w)) :=
      Proj.map_preimage_basicOpen _ _ _
    _ = unitBasicOpen L U :=
      congrArg (Proj.basicOpen (SymmetricAlgebra.grading Γ(S, U) Γ(splitModule L, U))) hg

private theorem finiteChartOpen_eq_image_unitBasicOpen (L : Line S)
    [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    (↑(finiteChartOpen L U) : Set (splitModule L).projectiveBundle) =
      projInclusion L U '' (↑(unitBasicOpen L U) : Set _) := by
  let a : Spec ↧(finiteChartRing L U) ⟶ affineProjectiveBundle Γ(S, U) Γ(splitModule L, U) :=
    Proj.awayι (SymmetricAlgebra.grading Γ(S, U) Γ(splitModule L, U)) _
      (SymmetricAlgebra.ι_mem_grading_one (unitGenerator L U)) one_pos
  have ha : a.opensRange = unitBasicOpen L U :=
    Proj.opensRange_awayι _ _ (SymmetricAlgebra.ι_mem_grading_one (unitGenerator L U)) one_pos
  have hRange : Set.range a = (↑(unitBasicOpen L U) : Set _) := by
    rw [← Scheme.Hom.coe_opensRange a, ha]
  rw [finiteChartOpen, Scheme.Hom.image_top_eq_opensRange]
  change Set.range (projInclusion L U ∘ a) = _
  rw [Set.range_comp, hRange]

theorem finiteChart_restriction_aux
    (L : Line S) [(splitModule L).IsQuasicoherent] :
    ∀ U : S.affineOpens, finiteOpen L ⊓ ((splitModule L).projectiveBundleπ ⁻¹ᵁ
      (U : S.Opens)) = finiteChartOpen L U := by
  intro U
  let d := projectiveBundleGluingData (splitModule L)
  have hbase : (splitModule L).projectiveBundleπ ⁻¹' (↑(U : S.Opens) : Set S) =
      Set.range (projInclusion L U) := by
    rw [← Scheme.Opens.range_ι]
    exact d.preimage_toBase_eq_range_ι U
  apply le_antisymm
  · intro p hp
    obtain ⟨hpFinite, hpBase⟩ := hp
    have hpRange : p ∈ Set.range (projInclusion L U) := by
      rw [← hbase]
      exact hpBase
    obtain ⟨y, hy⟩ := hpRange
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hpFinite
    change p ∈ (↑(finiteChartOpen L V) : Set _) at hV
    rw [finiteChartOpen_eq_image_unitBasicOpen] at hV
    obtain ⟨z, hz, hzp⟩ := hV
    have heq : d.cover.f U y = d.cover.f V z := hy.trans hzp.symm
    obtain ⟨W, f, g, t, htU, htV⟩ := d.cover.exists_of_f_eq_f y z heq
    change (projectiveBundleFunctor (splitModule L)).map f t = y at htU
    change (projectiveBundleFunctor (splitModule L)).map g t = z at htV
    have ht : t ∈ unitBasicOpen L W := by
      rw [← preimage_unitBasicOpen L g]
      change (projectiveBundleFunctor (splitModule L)).map g t ∈ unitBasicOpen L V
      rw [htV]
      exact hz
    rw [← preimage_unitBasicOpen L f] at ht
    change (projectiveBundleFunctor (splitModule L)).map f t ∈ unitBasicOpen L U at ht
    rw [htU] at ht
    change p ∈ (↑(finiteChartOpen L U) : Set _)
    rw [finiteChartOpen_eq_image_unitBasicOpen]
    exact ⟨y, ht, hy⟩
  · intro p hp
    refine ⟨le_iSup (finiteChartOpen L) U hp, ?_⟩
    change p ∈ (↑(finiteChartOpen L U) : Set _) at hp
    rw [finiteChartOpen_eq_image_unitBasicOpen] at hp
    obtain ⟨y, _, hy⟩ := hp
    change p ∈ (splitModule L).projectiveBundleπ ⁻¹' (↑(U : S.Opens) : Set S)
    rw [hbase]
    exact ⟨y, hy⟩

section PolynomialChart

open Polynomial

variable {L : Line S} (i : AffineFrame L)

private abbrev chartUnitCoordinate : Γ(splitModule L, i.base) →ₗ[Γ(S, i.base)] Γ(S, i.base) :=
  ((biprod.fst : splitModule L ⟶ unit S).val.app (op (i.base : S.Opens))).hom

private abbrev chartDualCoordinate : Γ(splitModule L, i.base) →ₗ[Γ(S, i.base)] Γ(S, i.base) :=
  (Matching.coordinateEquiv (c := L.frameCover.cocycle.dual) i.center i.subordinate).toLinearMap.comp
    ((biprod.snd : splitModule L ⟶ L.dual.module).val.app (op (i.base : S.Opens))).hom

private theorem chartFrame_expand (x : Γ(splitModule L, i.base)) :
    chartUnitCoordinate i x • unitGenerator L i.base + chartDualCoordinate i x • dualGenerator i = x := by
  let U : S.Opens := i.base
  let a : Γ(S, i.base) →ₗ[Γ(S, i.base)] Γ(splitModule L, i.base) :=
    ((biprod.inl : unit S ⟶ splitModule L).val.app (op U)).hom
  let b : Γ(L.dual.module, i.base) →ₗ[Γ(S, i.base)] Γ(splitModule L, i.base) :=
    ((biprod.inr : L.dual.module ⟶ splitModule L).val.app (op U)).hom
  let c := Matching.coordinateEquiv (c := L.frameCover.cocycle.dual) i.center i.subordinate
  let x₀ := chartUnitCoordinate i x
  let x₁ : Γ(L.dual.module, i.base) :=
    ((biprod.snd : splitModule L ⟶ L.dual.module).val.app (op U)) x
  have ha : x₀ • a 1 = a x₀ := (a.map_smul x₀ 1).symm.trans (congrArg a (mul_one x₀))
  have hc : c x₁ • c.symm 1 = x₁ :=
    (c.symm.map_smul (c x₁) 1).symm.trans
      ((congrArg c.symm (mul_one (c x₁))).trans (c.symm_apply_apply x₁))
  have hb : c x₁ • b (c.symm 1) = b x₁ :=
    (b.map_smul (c x₁) (c.symm 1)).symm.trans (congrArg b hc)
  exact (congrArg₂ (· + ·) ha hb).trans <| congrArg
    (fun e : splitModule L ⟶ splitModule L => e.val.app (op U) x) biprod.total

private def chartPolynomialCoordinates :
    Γ(splitModule L, i.base) →ₗ[Γ(S, i.base)] Polynomial Γ(S, i.base) :=
  (chartUnitCoordinate i).smulRight 1 + (chartDualCoordinate i).smulRight X

private theorem chartPolynomialCoordinates_unit :
    chartPolynomialCoordinates i (unitGenerator L i.base) = 1 := by
  have h₀ : chartUnitCoordinate i (unitGenerator L i.base) = 1 := by
    change ((biprod.inl ≫ biprod.fst : unit S ⟶ unit S).val.app (op (i.base : S.Opens)))
      (1 : Γ(S, i.base)) = (1 : Γ(S, i.base))
    rw [biprod.inl_fst]
    rfl
  have h₁ : chartDualCoordinate i (unitGenerator L i.base) = 0 := by
    change Matching.coordinate (c := L.frameCover.cocycle.dual) i.center i.subordinate
      (((biprod.inl ≫ biprod.snd : unit S ⟶ L.dual.module).val.app
        (op (i.base : S.Opens))) (1 : Γ(S, i.base))) = 0
    rw [biprod.inl_snd]
    exact (Matching.coordinateEquiv (c := L.frameCover.cocycle.dual) i.center i.subordinate).map_zero
  simp only [chartPolynomialCoordinates, LinearMap.add_apply, LinearMap.smulRight_apply,
    h₀, h₁, one_smul, zero_smul, add_zero]

private theorem chartPolynomialCoordinates_dual :
    chartPolynomialCoordinates i (dualGenerator i) = X := by
  have h₀ : chartUnitCoordinate i (dualGenerator i) = 0 := by
    change ((biprod.inr ≫ biprod.fst : L.dual.module ⟶ unit S).val.app (op (i.base : S.Opens)))
      (Matching.chartSection (c := L.frameCover.cocycle.dual) i.center i.subordinate 1) = 0
    rw [biprod.inr_fst]
    rfl
  have h₁ : chartDualCoordinate i (dualGenerator i) = 1 := by
    change Matching.coordinate (c := L.frameCover.cocycle.dual) i.center i.subordinate
      (((biprod.inr ≫ biprod.snd : L.dual.module ⟶ L.dual.module).val.app
        (op (i.base : S.Opens))) (Matching.chartSection i.center i.subordinate 1)) = 1
    rw [biprod.inr_snd]
    exact Matching.coordinate_chartSection _ _ _
  simp only [chartPolynomialCoordinates, LinearMap.add_apply, LinearMap.smulRight_apply,
    h₀, h₁, zero_smul, one_smul, zero_add]

theorem finiteChart_polynomial_bijective_aux
    (L : Line S) [(splitModule L).IsQuasicoherent] :
    ∀ i : AffineFrame L, Function.Bijective (chartPolynomialMap i) := by
  intro i
  let R := Γ(S, i.base)
  let M := Γ(splitModule L, i.base)
  let u : M := unitGenerator L i.base
  let v : M := dualGenerator i
  let e := SymmetricAlgebra.ι R M u
  let d := SymmetricAlgebra.dehom e u rfl
  let f := chartPolynomialMap i
  let g := chartPolynomialCoordinates i
  have hg (r : R) (x : M) : g (r • x) = C r * g x := by
    rw [map_smul, Algebra.smul_def]
    rfl
  let inv := SymmetricAlgebra.awayLift e u rfl C g.toAddMonoidHom hg
    (chartPolynomialCoordinates_unit i)
  have hfC (r : R) : f (C r) = SymmetricAlgebra.toAway e r := Polynomial.eval₂_C _ _
  have hfX : f X = d (SymmetricAlgebra.ι R M v) :=
    (Polynomial.eval₂_X _ _).trans (SymmetricAlgebra.dehom_ι e u rfl v).symm
  have hInvC (r : R) : inv (SymmetricAlgebra.toAway e r) = C r :=
    SymmetricAlgebra.awayLift_toAway e u rfl C g.toAddMonoidHom hg _ r
  have hInvX (x : M) : inv (d (SymmetricAlgebra.ι R M x)) = g x :=
    SymmetricAlgebra.awayLift_frac e u rfl C g.toAddMonoidHom hg _ x
  have hd (r : R) (x : M) :
      d (SymmetricAlgebra.ι R M (r • x)) =
        SymmetricAlgebra.toAway e r * d (SymmetricAlgebra.ι R M x) := by
    rw [map_smul, Algebra.smul_def, map_mul]
    exact congrArg (· * d (SymmetricAlgebra.ι R M x))
      (SymmetricAlgebra.dehom_algebraMap e u rfl r)
  have hdu : d (SymmetricAlgebra.ι R M u) = 1 := SymmetricAlgebra.dehom_e e u rfl
  have hgu : g u = 1 := chartPolynomialCoordinates_unit i
  have hgv : g v = X := chartPolynomialCoordinates_dual i
  have hLeft : inv.comp f = RingHom.id (Polynomial R) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, hfC, hInvC, RingHom.id_apply]
    · rw [RingHom.comp_apply, hfX, hInvX, RingHom.id_apply]
      exact chartPolynomialCoordinates_dual i
  have hRight : f.comp inv = RingHom.id (finiteChartRing L i.base) := by
    apply SymmetricAlgebra.away_ringHom_ext e u rfl
    · intro r
      rw [RingHom.comp_apply, hInvC, hfC, RingHom.id_apply]
    · intro x
      rw [RingHom.comp_apply, hInvX, RingHom.id_apply]
      have hx : x = chartUnitCoordinate i x • u + chartDualCoordinate i x • v :=
        (chartFrame_expand i x).symm
      conv_lhs => rw [hx, map_add, hg, hg, hgu, hgv, mul_one, map_add, map_mul, hfC, hfC, hfX]
      conv_rhs => rw [hx, map_add, map_add, hd, hd, hdu, mul_one]
  change Function.Bijective f
  have hLeftInv : Function.LeftInverse inv f := fun p => RingHom.congr_fun hLeft p
  have hRightInv : Function.RightInverse inv f := fun z => RingHom.congr_fun hRight z
  exact ⟨hLeftInv.injective, hRightInv.surjective⟩

end PolynomialChart

section Overlap

open SymmetricAlgebra HomogeneousLocalization

universe u

variable {L : Line S} [(splitModule L).IsQuasicoherent]

private abbrev unitChart (L : Line S) (U : S.affineOpens) :=
  Proj.awayι (grading Γ(S, U) Γ(splitModule L, U)) _
    (ι_mem_grading_one (unitGenerator L U)) one_pos

private theorem unitGenerator_restrict {U V : S.affineOpens} (h : U ≤ V) :
    (splitModule L).restrictionMap h (unitGenerator L V) = unitGenerator L U := by
  have hn := PresheafOfModules.naturality_apply (biprod.inl : unit S ⟶ splitModule L).val
    (homOfLE (show (U : S.Opens) ≤ V from h)).op (1 : Γ(S, V))
  change (biprod.inl : unit S ⟶ splitModule L).val.app (op (U : S.Opens))
    (S.presheaf.map (homOfLE (show (U : S.Opens) ≤ V from h)).op (1 : Γ(S, V))) =
      (splitModule L).restrictionMap h (unitGenerator L V) at hn
  rw [map_one] at hn
  exact hn.symm

private theorem reciprocalChartSection_overlap {c : Cocycle S} {A B U : S.Opens}
    (i j : c.I) (hi : A ≤ c.opens i) (hj : B ≤ c.opens j) (hA : U ≤ A) (hB : U ≤ B) :
    Matching.restrict (c := c.dual) hB (Matching.chartSection (c := c.dual) j hj 1) =
      (c.value i j U (hA.trans hi) (hB.trans hj) : Γ(S, U)) •
        Matching.restrict (c := c.dual) hA (Matching.chartSection (c := c.dual) i hi 1) := by
  let t := c.value i j U (hA.trans hi) (hB.trans hj)
  let si : Matching c.dual A := Matching.chartSection (c := c.dual) i hi 1
  let sj : Matching c.dual B := Matching.chartSection (c := c.dual) j hj 1
  let e := Matching.coordinateEquiv (c := c.dual) j (hB.trans hj)
  change Matching.restrict (c := c.dual) hB sj = (t : Γ(S, U)) • Matching.restrict (c := c.dual) hA si
  apply e.injective
  have hsj : e (Matching.restrict (c := c.dual) hB sj) = 1 := by
    change Matching.coordinate (c := c.dual) j (hB.trans hj) (Matching.restrict (c := c.dual) hB sj) = 1
    rw [Matching.coordinate_restrict (c := c.dual) j hj (hB.trans hj) hB sj]
    rw [show Matching.coordinate (c := c.dual) j hj sj = 1 from Matching.coordinate_chartSection (c := c.dual) j hj 1, map_one]
  have hsi : e (Matching.restrict (c := c.dual) hA si) = (↑t⁻¹ : Γ(S, U)) := by
    have h₁ := Matching.compatible_on (c := c.dual) si i j U hA (hA.trans hi) (hB.trans hj)
    have h₂ : S.presheaf.map (homOfLE hA).op (Matching.coordinate (c := c.dual) i hi si) = 1 := by
      rw [show Matching.coordinate (c := c.dual) i hi si = 1 from Matching.coordinate_chartSection (c := c.dual) i hi 1, map_one]
    change Matching.coordinate (c := c.dual) j (hB.trans hj) (Matching.restrict (c := c.dual) hA si) = ↑t⁻¹
    simp only [Matching.coordinate, Matching.restrict_value, Matching.ring_map_map]
    rw [h₁, ← Matching.ring_map_map hA (le_inf le_rfl hi)]
    change (↑t⁻¹ : Γ(S, U)) *
      S.presheaf.map (homOfLE hA).op (Matching.coordinate (c := c.dual) i hi si) = ↑t⁻¹
    rw [h₂, mul_one]
  rw [hsj, e.map_smul, hsi, smul_eq_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem dualGenerator_restrict_overlap (i j : AffineFrame L) (U : S.affineOpens)
    (hi : (U : S.Opens) ≤ i.base) (hj : (U : S.Opens) ≤ j.base) :
    (splitModule L).restrictionMap hj (dualGenerator j) =
      (L.frameCover.cocycle.value i.center j.center U (hi.trans i.subordinate)
        (hj.trans j.subordinate) : Γ(S, U)) •
      (splitModule L).restrictionMap hi (dualGenerator i) := by
  let c := L.frameCover.cocycle
  let t := c.value i.center j.center U (hi.trans i.subordinate) (hj.trans j.subordinate)
  let si := Matching.chartSection (c := c.dual) i.center i.subordinate 1
  let sj := Matching.chartSection (c := c.dual) j.center j.subordinate 1
  let b := ((biprod.inr : L.dual.module ⟶ splitModule L).val.app (op (U : S.Opens))).hom
  have restrict_inr (k : AffineFrame L) (h : U ≤ k.base) (s : Γ(L.dual.module, k.base)) :
      (splitModule L).restrictionMap h
        ((biprod.inr : L.dual.module ⟶ splitModule L).val.app (op (k.base : S.Opens)) s) =
        b (Matching.restrict h s) :=
    (PresheafOfModules.naturality_apply (biprod.inr : L.dual.module ⟶ splitModule L).val
      (homOfLE (show (U : S.Opens) ≤ k.base from h)).op s).symm
  have hs : Matching.restrict hj sj = (t : Γ(S, U)) • Matching.restrict hi si :=
    reciprocalChartSection_overlap (c := c) i.center j.center i.subordinate j.subordinate hi hj
  change (splitModule L).restrictionMap hj
    ((biprod.inr : L.dual.module ⟶ splitModule L).val.app (op (j.base : S.Opens)) sj) =
      (t : Γ(S, U)) • (splitModule L).restrictionMap hi
        ((biprod.inr : L.dual.module ⟶ splitModule L).val.app (op (i.base : S.Opens)) si)
  rw [restrict_inr j hj sj, restrict_inr i hi si]
  exact (congrArg b hs).trans (b.map_smul (t : Γ(S, U)) _)

private theorem awayChartMap
    {R M T N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing T] [AddCommGroup N] [Module T N]
    (φ : R →+* T) (f : M →ₛₗ[φ] N) (hspan : Submodule.span T (Set.range f) = ⊤)
    (u : M) (e : SymmetricAlgebra T N) (he : ι T N (f u) = e) :
    ∃ ρ : Away (grading R M) (ι R M u) →+* Away (grading T N) e,
      IsPullback (Spec.map (CommRingCat.ofHom ρ))
        (Proj.awayι _ e (e_mem_grading_one e (f u) he) one_pos)
        (Proj.awayι _ (ι R M u) (ι_mem_grading_one u) one_pos)
        (affineProjectiveBundle.map φ f hspan) ∧
      ∀ x, ρ (frac (ι R M u) u rfl x) = frac e (f u) he (f x) := by
  have h : gradedMap φ f (ι R M u) = e := (gradedMap_ι φ f u).trans he
  cases h
  exact ⟨Away.map (gradedMap φ f) (ι R M u),
    affineProjectiveBundle.isPullback_awayι_map φ f hspan u, awayMap_frac φ f u⟩

private theorem finiteChartTransition (i : AffineFrame L) (U : S.affineOpens) (h : U ≤ i.base) :
    ∃ ρ : finiteChartRing L i.base →+* finiteChartRing L U,
      IsPullback (Spec.map (CommRingCat.ofHom ρ)) (unitChart L U) (unitChart L i.base)
        ((projectiveBundleFunctor (splitModule L)).map (homOfLE h)) ∧
      ρ (frameRatio i) =
        frac (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)) (unitGenerator L U) rfl
          ((splitModule L).restrictionMap h (dualGenerator i)) := by
  let φ := S.presheaf.map (homOfLE (show (U : S.Opens) ≤ i.base from h)).op
  let f := (splitModule L).restrictionMap h
  have hu := unitGenerator_restrict (L := L) h
  obtain ⟨ρ, hp, hc⟩ := awayChartMap φ.hom f
    (Scheme.Modules.span_range_restrictionMap_eq_top (splitModule L)
      (affineOpens_isAffineOpen U) (affineOpens_isAffineOpen i.base) h)
    (unitGenerator L i.base) _ (congrArg (ι Γ(S, U) Γ(splitModule L, U)) hu)
  refine ⟨ρ, hp, (hc (dualGenerator i)).trans ?_⟩
  unfold frac
  rfl

private theorem finiteChartTransition_comp {U V : S.affineOpens} (h : U ≤ V)
    {ρ : finiteChartRing L V →+* finiteChartRing L U}
    (hp : IsPullback (Spec.map (CommRingCat.ofHom ρ)) (unitChart L U) (unitChart L V)
      ((projectiveBundleFunctor (splitModule L)).map (homOfLE h))) :
    Spec.map (CommRingCat.ofHom ρ) ≫ finiteChartInclusion L V = finiteChartInclusion L U := by
  let D := projectiveBundleGluingData (splitModule L)
  let q := Spec.map (CommRingCat.ofHom ρ)
  let m := (projectiveBundleFunctor (splitModule L)).map (homOfLE h)
  calc
    q ≫ (unitChart L V ≫ projInclusion L V) = (q ≫ unitChart L V) ≫ projInclusion L V :=
      (Category.assoc q (unitChart L V) (projInclusion L V)).symm
    _ = (unitChart L U ≫ m) ≫ projInclusion L V :=
      congrArg (· ≫ projInclusion L V) hp.w
    _ = unitChart L U ≫ (m ≫ projInclusion L V) := Category.assoc _ _ _
    _ = unitChart L U ≫ projInclusion L U :=
      congrArg (unitChart L U ≫ ·) (colimit.w D.functor (show U ⟶ V from homOfLE h))

private theorem finiteChart_projection (U : S.affineOpens) :
    finiteChartInclusion L U ≫ (splitModule L).projectiveBundleπ =
      Spec.map (CommRingCat.ofHom (toAway (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)))) ≫
        (affineOpens_isAffineOpen U).fromSpec := by
  let D := projectiveBundleGluingData (splitModule L)
  let q := unitChart L U
  let j := projInclusion L U
  let π := (splitModule L).projectiveBundleπ
  let p := affineProjectiveBundle.π Γ(S, U) Γ(splitModule L, U)
  let a := (affineOpens_isAffineOpen U).fromSpec
  calc
    (q ≫ j) ≫ π = q ≫ (j ≫ π) := Category.assoc q j π
    _ = q ≫ (p ≫ a) := congrArg (q ≫ ·) (D.ι_toBase U)
    _ = (q ≫ p) ≫ a := (Category.assoc q p a).symm
    _ = _ := congrArg (· ≫ a) (affineProjectiveBundle.awayι_π _ (ι_mem_grading_one _))

private theorem finiteChartOpen_le_base (U : S.affineOpens) :
    finiteChartOpen L U ≤ (splitModule L).projectiveBundleπ ⁻¹ᵁ (U : S.Opens) := by
  rw [finiteChartOpen, Scheme.Hom.image_top_eq_opensRange]
  intro y hy
  obtain ⟨z, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
  change (finiteChartInclusion L U ≫ (splitModule L).projectiveBundleπ) z ∈ (U : S.Opens)
  rw [finiteChart_projection (L := L) U, Scheme.Hom.comp_apply]
  let a := (affineOpens_isAffineOpen U).fromSpec
  let w : Spec Γ(S, U) := Spec.map (CommRingCat.ofHom
    (toAway (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)))) z
  have hw : a w ∈ a.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩
  exact (affineOpens_isAffineOpen U).opensRange_fromSpec.le hw

private theorem finiteChartOpen_eq_opensRange (U : S.affineOpens) :
    finiteChartOpen L U = (finiteChartInclusion L U).opensRange :=
  Scheme.Hom.image_top_eq_opensRange _

private theorem finiteChartOpen_mono {U V : S.affineOpens}
    {ρ : finiteChartRing L V →+* finiteChartRing L U}
    (h : Spec.map (CommRingCat.ofHom ρ) ≫ finiteChartInclusion L V = finiteChartInclusion L U) :
    finiteChartOpen L U ≤ finiteChartOpen L V := by
  simp only [finiteChartOpen, Scheme.Hom.image_top_eq_opensRange]
  intro z hz
  obtain ⟨x, rfl⟩ := Scheme.Hom.mem_opensRange.mp hz
  refine Scheme.Hom.mem_opensRange.mpr ⟨Spec.map (CommRingCat.ofHom ρ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, h]

private theorem chart_appLE_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem chart_restrict_appIso {X Y Z : Scheme} (k : X ⟶ Z) (j : Y ⟶ Z) (q : X ⟶ Y)
    [IsOpenImmersion k] [IsOpenImmersion j] (h : q ≫ j = k) (hm : k ''ᵁ ⊤ ≤ j ''ᵁ ⊤) :
    Z.presheaf.map (homOfLE hm).op ≫ (k.appIso ⊤).hom = (j.appIso ⊤).hom ≫ q.appTop := by
  have hX : ⊤ ≤ k ⁻¹ᵁ k ''ᵁ ⊤ := (k.preimage_image_eq ⊤).ge
  have hY : ⊤ ≤ j ⁻¹ᵁ j ''ᵁ ⊤ := (j.preimage_image_eq ⊤).ge
  have hq : (⊤ : X.Opens) ≤ q ⁻¹ᵁ ⊤ := le_top
  have htop : q.appTop = q.appLE ⊤ ⊤ hq := q.app_eq_appLE
  rw [k.appIso_hom', k.map_appLE, j.appIso_hom', htop]
  change k.appLE (j ''ᵁ ⊤) ⊤ (hX.trans (k.preimage_mono hm)) =
    j.appLE (j ''ᵁ ⊤) ⊤ hY ≫ q.appLE ⊤ ⊤ hq
  rw [Scheme.Hom.appLE_comp_appLE]
  exact chart_appLE_eq h.symm _ _ _ _

private theorem chart_appLE_appIso {X Y Z : Scheme} (k : X ⟶ Y) [IsOpenImmersion k]
    (p : Y ⟶ Z) (U V : Z.Opens) (hUV : U ≤ V)
    (hV : k ''ᵁ ⊤ ≤ p ⁻¹ᵁ V) (hk : ⊤ ≤ (k ≫ p) ⁻¹ᵁ U) :
    p.appLE V (k ''ᵁ ⊤) hV ≫ (k.appIso ⊤).hom =
      Z.presheaf.map (homOfLE hUV).op ≫ (k ≫ p).appLE U ⊤ hk := by
  rw [k.appIso_hom', Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]

private theorem chart_appLE_fromSpec {R : CommRingCat} {X : Scheme} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Spec R ⟶ X) (φ : Γ(X, U) ⟶ R)
    (h : f = Spec.map φ ≫ hU.fromSpec) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    f.appLE U ⊤ e = φ ≫ (Scheme.ΓSpecIso R).inv := by
  subst f
  have ha := IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map φ ≫ hU.fromSpec) hU
    (isAffineOpen_top _) e
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp] at ha
  exact Spec.map_injective ((cancel_mono hU.fromSpec).mp ha)

private theorem pull_fibreCoordinate (i : AffineFrame L) (U : S.affineOpens)
    (ρ : finiteChartRing L i.base →+* finiteChartRing L U)
    (h : Spec.map (CommRingCat.ofHom ρ) ≫ finiteChartInclusion L i.base = finiteChartInclusion L U)
    (hm : finiteChartOpen L U ≤ finiteChartOpen L i.base) :
    ((finiteChartInclusion L U).appIso ⊤).hom
      ((splitModule L).projectiveBundle.presheaf.map (homOfLE hm).op (fibreCoordinate i)) =
      (Scheme.ΓSpecIso ↧(finiteChartRing L U)).inv (ρ (frameRatio i)) := by
  let k := finiteChartInclusion L U
  let j := finiteChartInclusion L i.base
  let q := Spec.map (CommRingCat.ofHom ρ)
  let s := (Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).inv (frameRatio i)
  have hvalue : (j.appIso ⊤).hom (fibreCoordinate i) = s :=
    ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id s
  exact (ConcreteCategory.congr_hom (chart_restrict_appIso k j q h hm) (fibreCoordinate i)).trans
    ((congrArg q.appTop hvalue).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ)).symm
        (frameRatio i)))

private theorem pull_baseCoefficient (U : S.affineOpens) {V : S.Opens} (hUV : (U : S.Opens) ≤ V)
    (hV : finiteChartOpen L U ≤ (splitModule L).projectiveBundleπ ⁻¹ᵁ V) (t : Γ(S, V)) :
    ((finiteChartInclusion L U).appIso ⊤).hom
      ((splitModule L).projectiveBundleπ.appLE V (finiteChartOpen L U) hV t) =
      (Scheme.ΓSpecIso ↧(finiteChartRing L U)).inv
        (toAway (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U))
          (S.presheaf.map (homOfLE hUV).op t)) := by
  let k := finiteChartInclusion L U
  let p := (splitModule L).projectiveBundleπ
  let φ : Γ(S, U) ⟶ CommRingCat.of (finiteChartRing L U) :=
    CommRingCat.ofHom (toAway (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)))
  have hU := finiteChartOpen_le_base (L := L) U
  have hk : ⊤ ≤ (k ≫ p) ⁻¹ᵁ (U : S.Opens) :=
    (k.preimage_image_eq ⊤).ge.trans (k.preimage_mono hU)
  have happ := chart_appLE_fromSpec (affineOpens_isAffineOpen U) (k ≫ p) φ
    (finiteChart_projection (L := L) U) hk
  exact (ConcreteCategory.congr_hom (chart_appLE_appIso k p U V hUV hV hk) t).trans
    (ConcreteCategory.congr_hom happ (S.presheaf.map (homOfLE hUV).op t))

private theorem finiteChartOverlap_cover (i j : AffineFrame L)
    (x : (splitModule L).projectiveBundle) (hx : x ∈ finiteChartOpen L i.base ⊓ finiteChartOpen L j.base) :
    ∃ (U : S.affineOpens) (hi : U ≤ i.base) (hj : U ≤ j.base),
      x ∈ finiteChartOpen L U := by
  let D := projectiveBundleGluingData (splitModule L)
  have hxi : x ∈ (finiteChartInclusion L i.base).opensRange :=
    finiteChartOpen_eq_opensRange (L := L) i.base ▸ hx.1
  have hxj : x ∈ (finiteChartInclusion L j.base).opensRange :=
    finiteChartOpen_eq_opensRange (L := L) j.base ▸ hx.2
  obtain ⟨xi, hxi⟩ := Scheme.Hom.mem_opensRange.mp hxi
  obtain ⟨xj, hxj⟩ := Scheme.Hom.mem_opensRange.mp hxj
  have h : D.cover.f i.base (unitChart L i.base xi) = D.cover.f j.base (unitChart L j.base xj) :=
    hxi.trans hxj.symm
  obtain ⟨U₀, hi, hj, y, hy, _⟩ := D.cover.exists_of_f_eq_f _ _ h
  let U : S.affineOpens := U₀
  have hi' : U ≤ i.base := leOfHom (show U ⟶ i.base from hi)
  have hj' : U ≤ j.base := leOfHom (show U ⟶ j.base from hj)
  obtain ⟨ρ, hp, _⟩ := finiteChartTransition i U hi'
  have hy' : unitChart L i.base xi =
      (projectiveBundleFunctor (splitModule L)).map (homOfLE hi') y := hy.symm
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback hp xi y hy'
  refine ⟨U, hi', hj', ?_⟩
  rw [finiteChartOpen_eq_opensRange]
  refine Scheme.Hom.mem_opensRange.mpr ⟨z, ?_⟩
  have hc := finiteChartTransition_comp hi' hp
  calc
    finiteChartInclusion L U z = (Spec.map (CommRingCat.ofHom ρ) ≫ finiteChartInclusion L i.base) z :=
      congrArg (fun f : Spec ↧(finiteChartRing L U) ⟶ (splitModule L).projectiveBundle => f z) hc.symm
    _ = x := by
      change finiteChartInclusion L i.base (Spec.map (CommRingCat.ofHom ρ) z) = x
      exact (congrArg (finiteChartInclusion L i.base) hz).trans hxi

private theorem chartFrac_smul {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (u x : M) (r : R) :
    frac (ι R M u) u rfl (r • x) = toAway (ι R M u) r * frac (ι R M u) u rfl x := by
  simp only [← dehom_ι, map_smul, Algebra.smul_def, map_mul, dehom_algebraMap]

private theorem chartRatio_overlap (i j : AffineFrame L) (U : S.affineOpens)
    (hi : (U : S.Opens) ≤ i.base) (hj : (U : S.Opens) ≤ j.base)
    (ρi : finiteChartRing L i.base →+* finiteChartRing L U)
    (ρj : finiteChartRing L j.base →+* finiteChartRing L U)
    (hri : ρi (frameRatio i) =
      frac (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)) (unitGenerator L U) rfl
        ((splitModule L).restrictionMap hi (dualGenerator i)))
    (hrj : ρj (frameRatio j) =
      frac (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)) (unitGenerator L U) rfl
        ((splitModule L).restrictionMap hj (dualGenerator j))) :
    ρj (frameRatio j) = toAway (ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U))
      (L.frameCover.cocycle.value i.center j.center U (hi.trans i.subordinate)
        (hj.trans j.subordinate) : Γ(S, U)) * ρi (frameRatio i) := by
  rw [hri, hrj, dualGenerator_restrict_overlap i j U hi hj]
  exact chartFrac_smul (unitGenerator L U) _ _

private theorem finiteChartOverlap_on_refinement
    (i j : AffineFrame L) (U : S.affineOpens) (hi : U ≤ i.base) (hj : U ≤ j.base)
    (W : (splitModule L).projectiveBundle.Opens)
    (hWi : W ≤ finiteChartOpen L i.base) (hWj : W ≤ finiteChartOpen L j.base)
    (hKW : finiteChartOpen L U ≤ W) (V : S.Opens)
    (hVi : V ≤ L.frameCover.opens i.center) (hVj : V ≤ L.frameCover.opens j.center)
    (hUV : (U : S.Opens) ≤ V) (hW : W ≤ (splitModule L).projectiveBundleπ ⁻¹ᵁ V) :
    let P := (splitModule L).projectiveBundle
    P.presheaf.map (homOfLE hKW).op (P.presheaf.map (homOfLE hWj).op (fibreCoordinate j)) =
      P.presheaf.map (homOfLE hKW).op
        ((splitModule L).projectiveBundleπ.appLE V W hW
          (L.frameCover.cocycle.value i.center j.center V hVi hVj) *
          P.presheaf.map (homOfLE hWi).op (fibreCoordinate i)) := by
  obtain ⟨ρi, hpi, hri⟩ := finiteChartTransition i U hi
  obtain ⟨ρj, hpj, hrj⟩ := finiteChartTransition j U hj
  have hci := finiteChartTransition_comp hi hpi
  have hcj := finiteChartTransition_comp hj hpj
  let P := (splitModule L).projectiveBundle
  let π := (splitModule L).projectiveBundleπ
  let k := finiteChartInclusion L U
  let κ := (P.presheaf.map (homOfLE hKW).op ≫ (k.appIso ⊤).hom).hom
  let e := ι Γ(S, U) Γ(splitModule L, U) (unitGenerator L U)
  let φ := (Scheme.ΓSpecIso ↧(finiteChartRing L U)).inv
  let t := L.frameCover.cocycle.value i.center j.center V hVi hVj
  let r := S.presheaf.map (homOfLE hUV).op (t : Γ(S, V))
  have hπ := ConcreteCategory.congr_hom (π.appLE_map hW (homOfLE hKW).op) (t : Γ(S, V))
  have hBase : κ (π.appLE V W hW (t : Γ(S, V))) = φ (toAway e r) :=
    (congrArg ((k.appIso ⊤).hom) hπ).trans
      (pull_baseCoefficient U hUV (hKW.trans hW) (t : Γ(S, V)))
  have hFibre (l : AffineFrame L) (hl : W ≤ finiteChartOpen L l.base)
      (ρ : finiteChartRing L l.base →+* finiteChartRing L U)
      (hc : Spec.map (CommRingCat.ofHom ρ) ≫ finiteChartInclusion L l.base = k) :
      κ (P.presheaf.map (homOfLE hl).op (fibreCoordinate l)) = φ (ρ (frameRatio l)) :=
    (congrArg ((k.appIso ⊤).hom) (Matching.ring_map_map hKW hl (fibreCoordinate l))).trans
      (pull_fibreCoordinate l U ρ hc (hKW.trans hl))
  have hRatio : ρj (frameRatio j) = toAway e r * ρi (frameRatio i) := by
    let tU : Γ(S, U) := L.frameCover.cocycle.value i.center j.center U
      ((show (U : S.Opens) ≤ i.base from hi).trans i.subordinate)
      ((show (U : S.Opens) ≤ j.base from hj).trans j.subordinate)
    have hrt : r = tU := Matching.value_restrict (c := L.frameCover.cocycle)
      i.center j.center V U hVi hVj hUV
    exact (chartRatio_overlap i j U hi hj ρi ρj hri hrj).trans
      (congrArg (fun q : Γ(S, U) => toAway e q * ρi (frameRatio i)) hrt.symm)
  apply (ConcreteCategory.bijective_of_isIso (k.appIso ⊤).hom).injective
  change κ (P.presheaf.map (homOfLE hWj).op (fibreCoordinate j)) =
    κ (π.appLE V W hW (t : Γ(S, V)) * P.presheaf.map (homOfLE hWi).op (fibreCoordinate i))
  calc
    _ = φ (ρj (frameRatio j)) := hFibre j hWj ρj hcj
    _ = φ (toAway e r * ρi (frameRatio i)) := congrArg φ hRatio
    _ = φ (toAway e r) * φ (ρi (frameRatio i)) := φ.hom.map_mul _ _
    _ = _ := (κ.map_mul _ _).trans (congrArg₂ (· * ·) hBase (hFibre i hWi ρi hci)) |>.symm

theorem finiteChart_overlap_aux
    (L : Line S) [(splitModule L).IsQuasicoherent] :
    ∀ i j : AffineFrame L,
      let V : S.Opens := (i.base : S.Opens) ⊓ j.base
      let W := finiteChartOpen L i.base ⊓ finiteChartOpen L j.base
      ∃ hW : W ≤ (splitModule L).projectiveBundleπ ⁻¹ᵁ V,
        ((splitModule L).projectiveBundle.presheaf.map (homOfLE inf_le_right).op)
          (fibreCoordinate j) =
        ((splitModule L).projectiveBundleπ.appLE V W hW)
          (L.frameCover.cocycle.value i.center j.center V
            (inf_le_left.trans i.subordinate) (inf_le_right.trans j.subordinate)) *
        ((splitModule L).projectiveBundle.presheaf.map (homOfLE inf_le_left).op)
          (fibreCoordinate i) := by
  intro i j
  let P := (splitModule L).projectiveBundle
  let π := (splitModule L).projectiveBundleπ
  let V : S.Opens := (i.base : S.Opens) ⊓ j.base
  let W : P.Opens := finiteChartOpen L i.base ⊓ finiteChartOpen L j.base
  have hW : W ≤ π ⁻¹ᵁ V := fun _ hx =>
    ⟨finiteChartOpen_le_base i.base hx.1, finiteChartOpen_le_base j.base hx.2⟩
  refine ⟨hW, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext
    (show TopCat.Presheaf.IsSheaf P.presheaf from P.sheaf.property)
  intro x hx
  obtain ⟨U, hi, hj, hxU⟩ := finiteChartOverlap_cover i j x hx
  obtain ⟨ρi, hpi, _⟩ := finiteChartTransition i U hi
  obtain ⟨ρj, hpj, _⟩ := finiteChartTransition j U hj
  have hKW : finiteChartOpen L U ≤ W := le_inf
    (finiteChartOpen_mono (finiteChartTransition_comp hi hpi))
    (finiteChartOpen_mono (finiteChartTransition_comp hj hpj))
  exact ⟨finiteChartOpen L U, hKW, hxU,
    finiteChartOverlap_on_refinement i j U hi hj W inf_le_left inf_le_right hKW V
      (inf_le_left.trans i.subordinate) (inf_le_right.trans j.subordinate) (le_inf hi hj) hW⟩

end Overlap

private theorem exists_epi_free_succ {N : SheafOfModules S.ringCatSheaf}
    (G : N.GeneratingSections) (hG : G.IsFiniteType) :
    ∃ (n : ℕ) (q : SheafOfModules.free (Fin (n + 1)) ⟶ N), Epi q := by
  letI : Finite G.I := hG.finite
  letI := Fintype.ofFinite G.I
  let n := Fintype.card G.I
  let index : G.I ≃ Fin n := Fintype.equivFin G.I
  let padded : Fin (n + 1) → N.sections := Fin.lastCases (N.topSection 0) (fun i => G.s (index.symm i))
  let q := N.freeHomEquiv.symm padded
  letI : Epi G.π := G.epi
  refine ⟨n, q, epi_of_epi_fac (h := G.π) (f := SheafOfModules.freeMap (Fin.castSucc ∘ index)) ?_⟩
  refine (SheafOfModules.freeHomEquiv_symm_comp
    (fun i : G.I => SheafOfModules.freeSection (Fin.castSucc (index i))) q).trans ?_
  apply congrArg N.freeHomEquiv.symm
  funext i
  exact (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection padded
    (Fin.castSucc (index i))).trans
    (by simp only [padded, Fin.lastCases_castSucc, Equiv.symm_apply_apply])

theorem completion_isProjective_aux
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    IsProjective (completion X L).hom := by
  obtain ⟨T, _, d, V, _, _, hV, hs, G, hG⟩ := exists_splitModule_twisted_generatingSections X L
  let F := splitModule L
  let N := Scheme.Modules.tensor F (T.tensorPow d)
  have hf i := (hs i).tensorPowSection_monoidalV2 d
  letI (i : _) : (N.over (V i)).IsQuasicoherent :=
    Scheme.Modules.IsFrameOn.isQuasicoherent_tensor_over F (hf i) le_top
  letI : N.IsQuasicoherent := SheafOfModules.IsQuasicoherent.of_coversTop N V
    ((Opens.coversTop_iff X.left V).mpr hV)
  obtain ⟨n, q, hq⟩ := exists_epi_free_succ (N := N) G hG
  let E : X.left.Modules := SheafOfModules.free (R := X.left.ringCatSheaf) (Fin (n + 1))
  obtain ⟨j, hjClosed, hj⟩ := @exists_isClosedImmersion_projectiveBundle_of_epi
    X.left E N inferInstance inferInstance q hq
  letI : IsClosedImmersion j := hjClosed
  let e : Over.mk N.projectiveBundleπ ≅ Over.mk F.projectiveBundleπ :=
    GAGALineCompletionProjTwist.projectiveBundleIsoOfFrames F (T.tensorPow d) V hV _ hf
  let t := projectiveBundleFreeIsoProjectiveSpace X.left n
  let p := ProjectiveSpace.toBase (Fin (n + 1)) X.left
  have he : e.inv.left ≫ N.projectiveBundleπ = F.projectiveBundleπ := Over.w e.inv
  have ht : t.hom.left ≫ p = E.projectiveBundleπ := Over.w t.hom
  letI : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget X.left).map e.inv))
  letI : IsIso t.hom.left := inferInstanceAs (IsIso ((Over.forget X.left).map t.hom))
  let k := e.inv.left ≫ j ≫ t.hom.left
  letI : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion (e.inv.left ≫ j ≫ t.hom.left))
  have hk : k ≫ p = F.projectiveBundleπ := by
    dsimp only [k]
    rw [Category.assoc, Category.assoc, ht, hj, he]
  letI : IsProjective (p ≫ X.hom) :=
    HodgeLean.Foundations.Program.g32l4_projectiveSpace_over_projective X.hom n
  change IsProjective (F.projectiveBundleπ ≫ X.hom)
  rw [← hk, Category.assoc]
  exact AnalytificationChow_isProjective_comp_of_isClosedImmersion k (p ≫ X.hom)

private def frameCoordinates {L : Line S} (i : AffineFrame L) :
    Γ(splitModule L, i.base) ≃ₗ[Γ(S, i.base)] Γ(S, i.base) × Γ(S, i.base) := by
  let ev : S.Modules ⥤ ModuleCat Γ(S, i.base) :=
    SheafOfModules.evaluation S.ringCatSheaf (op (i.base : S.Opens))
  letI : PreservesFiniteLimits ev := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation S.ringCatSheaf (op (i.base : S.Opens))))
  letI : PreservesBinaryBiproducts ev := preservesBinaryBiproducts_of_preservesBinaryProducts ev
  exact ((ev.mapBiprod (unit S) L.dual.module ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
      (Matching.coordinateEquiv (c := L.frameCover.cocycle.dual) i.center i.subordinate))

private theorem exists_affineFrame (L : Line S) (x : S) :
    ∃ i : AffineFrame L, x ∈ (i.base : S.Opens) := by
  obtain ⟨j, hj⟩ := L.frameCover.covers x
  obtain ⟨U, hU, hxU, hle⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens hj
  exact ⟨⟨j, ⟨U, hU⟩, hle⟩, hxU⟩

private theorem projInclusion_range (L : Line S) [(splitModule L).IsQuasicoherent]
    (U : S.affineOpens) :
    Set.range (projInclusion L U) =
      (splitModule L).projectiveBundleπ ⁻¹' (U : S.Opens).carrier := by
  refine ((projectiveBundleGluingData (splitModule L)).preimage_toBase_eq_range_ι U).symm.trans ?_
  exact congrArg (fun V : S.Opens ↦ (splitModule L).projectiveBundleπ ⁻¹' V.carrier)
    (Scheme.Opens.opensRange_ι (U : S.Opens))

private theorem projInclusion_π (L : Line S) [(splitModule L).IsQuasicoherent]
    (U : S.affineOpens) :
    projInclusion L U ≫ (splitModule L).projectiveBundleπ =
      affineProjectiveBundle.π Γ(S, U) Γ(splitModule L, U) ≫
        (affineOpens_isAffineOpen U).isoSpec.inv ≫ (U : S.Opens).ι :=
  ((projectiveBundleGluingData (splitModule L)).ι_toBase U).trans (Category.assoc _ _ _)

private def nonemptyFrameCover (L : Line S) [(splitModule L).IsQuasicoherent] :
    (splitModule L).projectiveBundle.OpenCover where
  I₀ := {i : AffineFrame L // ((i.base : S.Opens).carrier : Set S).Nonempty}
  X i := affineProjectiveBundle Γ(S, i.val.base) Γ(splitModule L, i.val.base)
  f i := projInclusion L i.val.base
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ (projectiveBundleGluingData (splitModule L)).cover.map_prop i.val.base⟩
    obtain ⟨i, hi⟩ := exists_affineFrame L ((splitModule L).projectiveBundleπ x)
    refine ⟨⟨i, _, hi⟩, ?_⟩
    rw [projInclusion_range]
    exact hi

section AffineCharts

open SymmetricAlgebra HomogeneousLocalization

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

private theorem pair_expansion (e : M ≃ₗ[R] R × R) (v : M) :
    (e v).1 • e.symm (1, 0) + (e v).2 • e.symm (0, 1) = v := by
  apply e.injective
  simp [Prod.smul_mk]

/-- In the first chart, the two frame coordinates dehomogenize to `1` and `X`. -/
private def polynomialChart (e : M ≃ₗ[R] R × R) :
    Polynomial R ≃+* Away (grading R M) (ι R M (e.symm (1, 0))) := by
  let x₀ := e.symm (1, 0)
  let x₁ := e.symm (0, 1)
  let a := ι R M x₀
  let d := dehom a x₀ rfl
  let f := Polynomial.eval₂RingHom (toAway a) (d (ι R M x₁))
  let g : M →ₗ[R] Polynomial R :=
    (Algebra.linearMap R (Polynomial R)).comp (LinearMap.fst R R R ∘ₗ e.toLinearMap) +
      (Polynomial.X : Polynomial R) • ((Algebra.linearMap R (Polynomial R)).comp
        (LinearMap.snd R R R ∘ₗ e.toLinearMap))
  have gx₀ : g x₀ = 1 := by simp [g, x₀, mul_comm]
  have gx₁ : g x₁ = Polynomial.X := by simp [g, x₁, mul_comm]
  have gmul (r : R) (v : M) : g (r • v) = Polynomial.C r * g v := by
    rw [g.map_smul, Algebra.smul_def, Polynomial.algebraMap_eq]
  let k := awayLift a x₀ rfl Polynomial.C g.toAddMonoidHom gmul gx₀
  have kC (r : R) : k (toAway a r) = Polynomial.C r :=
    awayLift_toAway a x₀ rfl _ _ _ _ r
  have kι (v : M) : k (d (ι R M v)) = g v :=
    (awayLift_dehom a x₀ rfl _ _ _ _ _).trans (liftₛₗ_ι _ _ _ _)
  have fC (r : R) : f (Polynomial.C r) = toAway a r := by simp [f]
  have fX : f Polynomial.X = d (ι R M x₁) := by simp [f]
  have hkf : k.comp f = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      exact (congrArg k (fC r)).trans (kC r)
    · exact (congrArg k fX).trans ((kι x₁).trans gx₁)
  have hfk : f.comp k = RingHom.id _ := by
    apply away_ringHom_ext a x₀ rfl
    · intro r
      exact (congrArg f (kC r)).trans (fC r)
    · intro v
      change f (k (d (ι R M v))) = d (ι R M v)
      have h₀ : f (g (e.symm (1, 0))) = d (ι R M (e.symm (1, 0))) := by
        change f (g x₀) = d (ι R M x₀)
        rw [gx₀, map_one]
        exact (dehom_e a x₀ rfl).symm
      have h₁ : f (g (e.symm (0, 1))) = d (ι R M (e.symm (0, 1))) := by
        change f (g x₁) = d (ι R M x₁)
        rw [gx₁, fX]
      have dC (r : R) : d (algebraMap R (SymmetricAlgebra R M) r) = toAway a r :=
        dehom_algebraMap a x₀ rfl r
      rw [kι, ← pair_expansion e v]
      simp only [map_add, map_smul, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul,
        fC, h₀, h₁, dC]
  exact { f with
    invFun := k
    left_inv := RingHom.congr_fun hkf
    right_inv := RingHom.congr_fun hfk }

private def chartCoordinates (e : M ≃ₗ[R] R × R) (b : Bool) : M ≃ₗ[R] R × R :=
  if b then e.trans (LinearEquiv.prodComm R R R) else e

private abbrev affineLineCover (e : M ≃ₗ[R] R × R) :
    (affineProjectiveBundle R M).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grading R M)
    (fun b : Bool ↦ ι R M ((chartCoordinates e b).symm (1, 0))) (m := fun _ ↦ 1)
    (fun _ ↦ ι_mem_grading_one _) (fun _ ↦ one_pos) <| by
      refine irrelevant_le_span_ι.trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨v, rfl⟩
      let J := Ideal.span (Set.range fun b : Bool ↦ ι R M ((chartCoordinates e b).symm (1, 0)))
      have hgen (b : Bool) : ι R M ((chartCoordinates e b).symm (1, 0)) ∈ J :=
        Ideal.subset_span ⟨b, rfl⟩
      have h₀ : ι R M (e.symm (1, 0)) ∈ J := hgen false
      have h₁ : ι R M (e.symm (0, 1)) ∈ J := hgen true
      change ι R M v ∈ J
      rw [← pair_expansion e v, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₀) (Ideal.mul_mem_left _ _ h₁)

private theorem affineLineCover_comp_π (e : M ≃ₗ[R] R × R) (b : Bool) :
    (affineLineCover e).f b ≫ affineProjectiveBundle.π R M =
      Spec.map (CommRingCat.ofHom (toAway (ι R M ((chartCoordinates e b).symm (1, 0))))) :=
  affineProjectiveBundle.awayι_π _ _

private theorem polynomialChart_constants (e : M ≃ₗ[R] R × R) :
    (polynomialChart e).toRingHom.comp Polynomial.C = toAway (ι R M (e.symm (1, 0))) :=
  Polynomial.eval₂RingHom_comp_C _ _

private theorem affineProjectiveBundle_smooth (e : M ≃ₗ[R] R × R) :
    Smooth (affineProjectiveBundle.π R M) := by
  have hloc : IsZariskiLocalAtSource @Smooth.{0} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0}) (affineLineCover e).openCover ?_
  intro b
  refine (affineLineCover_comp_π e b).symm ▸ ?_
  refine (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mpr ?_
  let E := polynomialChart (chartCoordinates e b)
  have hC : (Polynomial.C : R →+* Polynomial R).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  exact polynomialChart_constants (chartCoordinates e b) ▸
    hC.comp (RingHom.Smooth.of_bijective E.bijective)

private theorem affineProjectiveBundle_surjective (e : M ≃ₗ[R] R × R) :
    Function.Surjective (affineProjectiveBundle.π R M) := by
  let e₀ := chartCoordinates e false
  let E := polynomialChart e₀
  let a := ι R M (e₀.symm (1, 0))
  let ev := (Polynomial.evalRingHom (0 : R)).comp E.symm.toRingHom
  have hsplit : ev.comp (toAway a) = RingHom.id R := by
    apply RingHom.ext
    intro r
    have hr : E (Polynomial.C r) = toAway a r :=
      RingHom.congr_fun (polynomialChart_constants e₀) r
    change (E.symm (toAway a r)).eval 0 = r
    rw [← hr, E.symm_apply_apply, Polynomial.eval_C]
  have hsec : Spec.map (CommRingCat.ofHom ev) ≫
      ((affineLineCover e).f false ≫ affineProjectiveBundle.π R M) = 𝟙 _ := by
    calc
      _ = Spec.map (CommRingCat.ofHom ev) ≫ Spec.map (CommRingCat.ofHom (toAway a)) :=
        congrArg (fun k : Spec ↧(Away (grading R M) a) ⟶ Spec ↧R ↦
          Spec.map (CommRingCat.ofHom ev) ≫ k) (affineLineCover_comp_π e false)
      _ = Spec.map (CommRingCat.ofHom (ev.comp (toAway a))) := (Spec.map_comp _ _).symm
      _ = 𝟙 _ := hsplit.symm ▸ Spec.map_id _
  intro x
  exact ⟨(affineLineCover e).f false (Spec.map (CommRingCat.ofHom ev) x),
    congrArg (fun f : Spec ↧R ⟶ Spec ↧R ↦ f x) hsec⟩

private theorem affineProjectiveBundle_integral [IsDomain R] (e : M ≃ₗ[R] R × R) :
    IsIntegral (affineProjectiveBundle R M) := by
  let C := affineLineCover e
  letI (b : C.openCover.I₀) : IsReduced (C.openCover.X b) := by
    let E := polynomialChart (chartCoordinates e b)
    letI : IsDomain (Away (grading R M) (ι R M ((chartCoordinates e b).symm (1, 0)))) :=
      E.symm.toMulEquiv.isDomain (Polynomial R)
    change IsReduced (Spec ↧(Away (grading R M) (ι R M ((chartCoordinates e b).symm (1, 0)))))
    infer_instance
  letI : IsReduced (affineProjectiveBundle R M) :=
    IsReduced.of_openCover (affineProjectiveBundle R M) C.openCover
  -- Over a domain the zero homogeneous prime is the generic point of this Proj.
  let B := (Module.Basis.finTwoProd R).map e.symm
  let E := SymmetricAlgebra.equivMvPolynomial B
  letI : IsDomain (SymmetricAlgebra R M) := E.toRingEquiv.toMulEquiv.isDomain (MvPolynomial (Fin 2) R)
  have h₀ : ι R M (B 0) ≠ 0 := by
    intro hz
    have h := congrArg (SymmetricAlgebra.equivMvPolynomial B) hz
    rw [equivMvPolynomial_ι_apply, map_zero] at h
    exact MvPolynomial.X_ne_zero 0 h
  let p : ProjectiveSpectrum (grading R M) :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance, fun h ↦ h₀ <| by
      exact Ideal.mem_bot.mp (h (HomogeneousIdeal.mem_irrelevant_of_mem
        (grading R M) one_pos (ι_mem_grading_one _)))⟩
  have hd : closure ({p} : Set (affineProjectiveBundle R M)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ (ProjectiveSpectrum.le_iff_mem_closure _ p q).mp ?_
    change (⊥ : HomogeneousIdeal (grading R M)) ≤ q.asHomogeneousIdeal
    exact bot_le
  have h : IsIrreducible (Set.univ : Set (affineProjectiveBundle R M)) :=
    hd ▸ isIrreducible_singleton.closure
  letI : IrreducibleSpace (affineProjectiveBundle R M) := (irreducibleSpace_def _).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end AffineCharts

theorem completion_isIntegral_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    IsIntegral (completion X L).left := by
  let C := nonemptyFrameCover L
  let P := (splitModule L).projectiveBundle
  let π := (splitModule L).projectiveBundleπ
  letI (i : C.I₀) : IsIntegral (C.X i) := by
    let U := i.val.base
    letI : Nonempty (U : X.left.Opens) := i.property.to_subtype
    letI : IsDomain Γ(X.left, U) := IsIntegral.component_integral (U : X.left.Opens)
    exact affineProjectiveBundle_integral (frameCoordinates i.val)
  letI (i : C.I₀) : IsReduced (C.X i) := inferInstance
  letI : IsReduced P := IsReduced.of_openCover P C
  have hsurj : Function.Surjective π := by
    intro x
    obtain ⟨i, hi⟩ := exists_affineFrame L x
    let U := i.base
    let I := (affineOpens_isAffineOpen U).isoSpec
    obtain ⟨z, hz⟩ := affineProjectiveBundle_surjective (frameCoordinates i) (I.hom ⟨x, hi⟩)
    refine ⟨projInclusion L U z, ?_⟩
    change (projInclusion L U ≫ π) z = x
    rw [projInclusion_π, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]
    change ((I.hom ≫ I.inv) ⟨x, hi⟩).val = x
    rw [I.hom_inv_id]
    rfl
  let V (i : C.I₀) : Set P := Set.range (C.f i)
  have ho (i : C.I₀) : IsOpen (V i) := IsOpenImmersion.isOpen_range (C.f i)
  have hi (i : C.I₀) : IsIrreducible (V i) := by
    change IsIrreducible (Set.range (C.f i))
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (C.X i)).image _ (C.f i).continuous.continuousOn
  have hmeet (i j : C.I₀) : (V i ∩ V j).Nonempty := by
    obtain ⟨x, hxi, hxj⟩ := nonempty_preirreducible_inter
      (i.val.base : X.left.Opens).isOpen (j.val.base : X.left.Opens).isOpen i.property j.property
    obtain ⟨y, rfl⟩ := hsurj x
    refine ⟨y, ?_, ?_⟩
    · change y ∈ Set.range (projInclusion L i.val.base)
      rw [projInclusion_range]
      exact hxi
    · change y ∈ Set.range (projInclusion L j.val.base)
      rw [projInclusion_range]
      exact hxj
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨i, hix⟩ := exists_affineFrame L x
  let j : C.I₀ := ⟨i, x, hix⟩
  -- Each frame open meets the chosen frame open in a dense open of the former.
  have hd : closure (V j) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨k, z, rfl⟩ := C.exists_eq y
    exact closure_mono Set.inter_subset_right
      (subset_closure_inter_of_isPreirreducible_of_isOpen (hi k).2 (ho j)
        (hmeet k j) ⟨z, rfl⟩)
  have huniv : IsIrreducible (Set.univ : Set P) := hd ▸ (hi j).closure
  letI : IrreducibleSpace P := (irreducibleSpace_def P).mpr huniv
  exact isIntegral_of_irreducibleSpace_of_isReduced P

theorem completion_isSmooth_aux
    (X : Over (Spec ↧ℂ)) [Smooth X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    Smooth (completion X L).hom := by
  have hloc : IsZariskiLocalAtSource @Smooth.{0} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0}) (nonemptyFrameCover L) ?_
  intro i
  let U := i.val.base
  change Smooth (projInclusion L U ≫ ((splitModule L).projectiveBundleπ ≫ X.hom))
  rw [← Category.assoc, projInclusion_π, Category.assoc, Category.assoc]
  letI := affineProjectiveBundle_smooth (frameCoordinates i.val)
  infer_instance

theorem holomorphic_section_into_completion_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent]
    [IsIntegral (completion X L).left] [Smooth (completion X L).hom]
    [IsProjective (completion X L).hom]
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤)) :
    ∃ F : ComplexPoint X → ComplexPoint (completion X L),
      ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim (completion X L).left) → ℂ)) ω F ∧
      (∀ x, Point.map (projection X L) (F x) = x) ∧
      (∀ (i : AffineFrame L) (x : analyticOpen X i.base),
        (F x.val).underlying ∈ finiteChartOpen L i.base ∧
        Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i) (F x.val) =
          analyticCoefficient i s x) := by
  exact holomorphicSectionOfFiniteCharts s (finiteChart_restriction_aux L)
    (finiteChart_polynomial_bijective_aux L) (finiteChart_overlap_aux L)

theorem algebraize_finite_chart_section_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent]
    [IsIntegral (completion X L).left] [Smooth (completion X L).hom]
    [IsProjective (completion X L).hom]
    (F : ComplexPoint X → ComplexPoint (completion X L))
    (hF : ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim (completion X L).left) → ℂ)) ω F)
    (hbase : ∀ x, Point.map (projection X L) (F x) = x)
    (hfinite : ∀ x, (F x).underlying ∈ finiteOpen L) :
    ∃ f : X ⟶ completion X L, Point.map f = F ∧ f ≫ projection X L = 𝟙 X ∧
      ∃ g : X.left ⟶ (finiteOpen L).toScheme, g ≫ (finiteOpen L).ι = f.left := by
  obtain ⟨f, hf⟩ := HodgeLean.Adapters.gagam_algebraize X (completion X L) F hF
  have hprojection : f ≫ projection X L = 𝟙 X := by
    apply Over.hom_ext_of_point_map
    funext x
    simpa only [Point.map_comp_apply, Point.map_id, hf] using hbase x
  have hclosed : IsClosed (f.left ⁻¹' (↑(finiteOpen L) : Set (splitModule L).projectiveBundle)ᶜ) :=
    (finiteOpen L).isOpen.isClosed_compl.preimage f.left.continuous
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hrange : Set.range f.left ⊆ Set.range (finiteOpen L).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    by_contra hy
    obtain ⟨z, hz, hzclosed⟩ := nonempty_inter_closedPoints ⟨y, hy⟩ hclosed.isLocallyClosed
    let p : ComplexPoint X :=
      Over.homMk (pointOfClosedPoint X.hom z hzclosed) (pointOfClosedPoint_comp X.hom z hzclosed)
    have hp : p.underlying = z := pointOfClosedPoint_apply X.hom z hzclosed _
    have hmem : f.left z ∈ finiteOpen L := by
      simpa only [← hf, Point.underlying_map, hp] using hfinite p
    exact hz hmem
  exact ⟨f, hf, hprojection, IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩

private theorem sectionAppLE_eq_id {Y : Scheme} (k : Y ⟶ Y) (hk : k = 𝟙 Y)
    (V : Y.Opens) (hV : V ≤ k ⁻¹ᵁ V) : k.appLE V V hV = 𝟙 _ := by
  subst k
  exact (congrArg₂ (fun (a b : Γ(Y, V) ⟶ Γ(Y, V)) ↦ a ≫ b)
    (Scheme.Hom.id_app V) (Y.presheaf.map_id (op V))).trans (Category.id_comp _)

theorem section_of_finite_chart_factorization_aux
    (X : Over (Spec ↧ℂ)) (L : Line X.left) [(splitModule L).IsQuasicoherent]
    (f : X ⟶ completion X L) (hbase : f ≫ projection X L = 𝟙 X)
    (g : X.left ⟶ (finiteOpen L).toScheme) (hg : g ≫ (finiteOpen L).ι = f.left) :
    ∃ t : Γ(L.module, ⊤), ∀ i : AffineFrame L,
      ∃ hi : (i.base : X.left.Opens) ≤ f.left ⁻¹ᵁ (finiteChartOpen L i.base),
        algebraicCoefficient i t =
          f.left.appLE (finiteChartOpen L i.base) i.base hi (fibreCoordinate i) := by
  let π : (completion X L).left ⟶ X.left := (splitModule L).projectiveBundleπ
  have hπ : f.left ≫ π = 𝟙 X.left := congrArg (fun k : X ⟶ X ↦ k.left) hbase
  have hfinite (y : X.left) : f.left y ∈ finiteOpen L := by
    rw [← hg, Scheme.Hom.comp_apply]
    exact (g y).property
  have hchart (i : AffineFrame L) : (i.base : X.left.Opens) ≤
      f.left ⁻¹ᵁ (finiteChartOpen L i.base) := by
    rw [← finiteChart_restriction_aux L i.base]
    intro y hy
    have hpoint : π (f.left y) = y := by
      rw [← Scheme.Hom.comp_apply, hπ]
      rfl
    exact ⟨hfinite y, (π.mem_preimage).2 (hpoint.symm ▸ hy)⟩
  let c (i : AffineFrame L) : Γ(X.left, i.base) :=
    f.left.appLE (finiteChartOpen L i.base) i.base (hchart i) (fibreCoordinate i)
  let s (i : AffineFrame L) : Γ(L.module, i.base) :=
    (L.frameCover.coordinate i.center i.base i.subordinate).symm (c i)
  have hcompatible (i j : AffineFrame L) :
      L.module.presheaf.map (homOfLE (inf_le_left :
        (i.base : X.left.Opens) ⊓ j.base ≤ i.base)).op (s i) =
      L.module.presheaf.map (homOfLE inf_le_right).op (s j) := by
    let V : X.left.Opens := (i.base : X.left.Opens) ⊓ j.base
    let W := finiteChartOpen L i.base ⊓ finiteChartOpen L j.base
    have hi : V ≤ L.frameCover.opens i.center := inf_le_left.trans i.subordinate
    have hj : V ≤ L.frameCover.opens j.center := inf_le_right.trans j.subordinate
    have hVW : V ≤ f.left ⁻¹ᵁ W := fun _ hy ↦ ⟨hchart i hy.1, hchart j hy.2⟩
    obtain ⟨hW, htransition⟩ := finiteChart_overlap_aux L i j
    let u : Γ(X.left, V) := L.frameCover.cocycle.value i.center j.center V hi hj
    let pull := f.left.appLE W V hVW
    have hscalar : pull (π.appLE V W hW u) = u := by
      change (π.appLE V W hW ≫ pull) u = u
      rw [Scheme.Hom.appLE_comp_appLE, sectionAppLE_eq_id _ hπ]
      rfl
    have pullCoordinate (k : AffineFrame L) (hVk : V ≤ k.base)
        (hWk : W ≤ finiteChartOpen L k.base) :
        pull ((completion X L).left.presheaf.map (homOfLE hWk).op (fibreCoordinate k)) =
          X.left.presheaf.map (homOfLE hVk).op (c k) := by
      change (((completion X L).left.presheaf.map (homOfLE hWk).op ≫ pull)
        (fibreCoordinate k)) =
        ((f.left.appLE (finiteChartOpen L k.base) k.base (hchart k) ≫
          X.left.presheaf.map (homOfLE hVk).op) (fibreCoordinate k))
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    have hc : X.left.presheaf.map (homOfLE (inf_le_right : V ≤ j.base)).op (c j) =
        u * X.left.presheaf.map (homOfLE (inf_le_left : V ≤ i.base)).op (c i) := by
      calc
        _ = pull ((completion X L).left.presheaf.map (homOfLE inf_le_right).op
            (fibreCoordinate j)) := (pullCoordinate j inf_le_right inf_le_right).symm
        _ = pull (π.appLE V W hW u *
            (completion X L).left.presheaf.map (homOfLE inf_le_left).op
              (fibreCoordinate i)) := congrArg pull htransition
        _ = _ := by
          change pull.hom (_ * _) = _
          rw [pull.hom.map_mul]
          exact congrArg₂ (· * ·) hscalar (pullCoordinate i inf_le_left inf_le_left)
    apply (L.frameCover.coordinate j.center V hj).injective
    rw [L.frameCover.coordinate_change i.center j.center V hi hj,
      L.frameCover.naturality i.center i.base V i.subordinate hi inf_le_left,
      L.frameCover.naturality j.center j.base V j.subordinate hj inf_le_right]
    change u * X.left.presheaf.map (homOfLE inf_le_left).op
      ((L.frameCover.coordinate i.center i.base i.subordinate)
        ((L.frameCover.coordinate i.center i.base i.subordinate).symm (c i))) =
      X.left.presheaf.map (homOfLE inf_le_right).op
        ((L.frameCover.coordinate j.center j.base j.subordinate)
          ((L.frameCover.coordinate j.center j.base j.subordinate).symm (c j)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hc.symm
  have hcover : (⊤ : X.left.Opens) ≤ ⨆ i : AffineFrame L, (i.base : X.left.Opens) := by
    intro y _
    obtain ⟨U, hU, hy, hsub⟩ := (Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens)
      (L.trivial y).choose_spec.1
    exact Opens.mem_iSup.mpr ⟨⟨y, ⟨U, hU⟩, hsub⟩, hy⟩
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (F := ⟨L.module.presheaf, L.module.isSheaf⟩)
    (fun i : AffineFrame L ↦ (i.base : X.left.Opens)) ⊤ (fun _ ↦ homOfLE le_top)
    hcover s hcompatible
  refine ⟨t, fun i ↦ ⟨hchart i, ?_⟩⟩
  unfold algebraicCoefficient
  rw [ht i]
  exact LinearEquiv.apply_symm_apply _ _

private theorem sectionMorphism_app_one {T : TopCat} {R : TopCat.Sheaf RingCat T}
    {M : SheafOfModules R} (m : SheafOfModules.unit R ⟶ M) (V : Opens T) :
    m.val.app (op V) (1 : R.obj.obj (op V)) =
      M.val.map (homOfLE (le_top : V ≤ ⊤)).op (globalSectionMorphEquiv R M m) := by
  let ι := (homOfLE (le_top : V ≤ ⊤)).op
  have h := PresheafOfModules.naturality_apply m.val ι (1 : R.obj.obj (op ⊤))
  change m.val.app (op V) (R.obj.map ι 1) = _ at h
  rw [(R.obj.map ι).hom.map_one] at h
  exact h

theorem analyticCoefficient_analytifyGlobalSection_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (i : AffineFrame L) (t : Γ(L.module, ⊤))
    (x : analyticOpen X i.base) :
    analyticCoefficient i (analytifyGlobalSection X L.module t) x =
      Point.evaluate i.base (algebraicCoefficient i t) x.val := by
  let U := L.frameCover.opens i.center
  let V : X.left.Opens := i.base
  let V' := analyticOpen X V
  let f := analyticToZariski X
  let φ := analytificationRingMap X
  let e := frameOver (L.trivial i.center).choose_spec.2.some
  let m := globalSectionMorph X.left.ringCatSheaf L.module t
  let n := (trivialAnalyticComparison X).inv ≫ (analytifyModules X).map m
  let e' := StageTwo.AnalyticPullback.pullbackFrame f φ U e
  let hV' : V' ≤ analyticOpen X U := (Opens.map f).monotone i.subordinate
  have h := StageTwo.AnalyticPullback.pullbackSectionOver_coordinate f φ U
    ((SheafOfModules.overFunctor X.left.ringCatSheaf U).map m) e
    (Over.mk (homOfLE i.subordinate))
  have hrestrict := StageTwo.AnalyticPullback.pullbackSectionOver_restrict f φ U m
  change _ = (SheafOfModules.overFunctor (analyticRing X) (analyticOpen X U)).map n at hrestrict
  rw [hrestrict] at h
  change localSheafFrameCoordinate e' V' hV'
      (n.val.app (op V') (1 : (analyticRing X).obj.obj (op V'))) =
    φ.hom.app (op V) (L.frameCover.coordinate i.center V i.subordinate
      (m.val.app (op V) (1 : Γ(X.left, V)))) at h
  have hn : globalSectionMorphEquiv (analyticRing X) ((analytifyModules X).obj L.module) n =
      analytifyGlobalSection X L.module t := rfl
  have hm : globalSectionMorphEquiv X.left.ringCatSheaf L.module m = t :=
    globalSectionMorph_top_one _ _ _
  have hnr := (sectionMorphism_app_one (R := analyticRing X) n V').trans
    (congrArg (((analytifyModules X).obj L.module).val.map
      (homOfLE (le_top : V' ≤ ⊤)).op) hn)
  have hmr := (sectionMorphism_app_one (R := X.left.ringCatSheaf) m V).trans
    (congrArg (L.module.val.map (homOfLE (le_top : V ≤ ⊤)).op) hm)
  have hcoeff := (congrArg (localSheafFrameCoordinate e' V' hV') hnr.symm).trans
    (h.trans (congrArg (fun s ↦ φ.hom.app (op V)
      (L.frameCover.coordinate i.center V i.subordinate s)) hmr))
  exact congrArg (fun a : (analyticRing X).obj.obj (op V') ↦
    (show (f4_analytification X).atlas.holSubring (V' : Set (ComplexPoint X)) from a).val x) hcoeff

theorem gagaLineGlobalSectionSurjectivity_aux : GAGALineGlobalSectionSurjectivity := by
  intro X _ _ _ L s
  obtain ⟨hqc, hcover, _, _⟩ := rankTwo_relativeProj_aux L
  letI : (splitModule L).IsQuasicoherent := hqc
  letI : IsIntegral (completion X L).left := completion_isIntegral_aux X L
  letI : Smooth (completion X L).hom := completion_isSmooth_aux X L
  letI : IsProjective (completion X L).hom := completion_isProjective_aux X L
  obtain ⟨F, hF, hbase, hchart⟩ := holomorphic_section_into_completion_aux X L s
  have hfinite (x : ComplexPoint X) : (F x).underlying ∈ finiteOpen L := by
    obtain ⟨i, hi⟩ := hcover x.underlying
    exact le_iSup (finiteChartOpen L) i.base (hchart i ⟨x, hi⟩).1
  obtain ⟨f, hf, hprojection, g, hg⟩ := algebraize_finite_chart_section_aux X L F hF hbase hfinite
  obtain ⟨t, ht⟩ := section_of_finite_chart_factorization_aux X L f hprojection g hg
  have hcoeff (i : AffineFrame L) (x : analyticOpen X i.base) :
      analyticCoefficient i (analytifyGlobalSection X L.module t) x = analyticCoefficient i s x := by
    obtain ⟨hi, hti⟩ := ht i
    have hx : x.val ∈ Point.overOpen (i.base : X.left.Opens) := x.property
    calc
      analyticCoefficient i (analytifyGlobalSection X L.module t) x =
          Point.evaluate i.base (algebraicCoefficient i t) x.val :=
        analyticCoefficient_analytifyGlobalSection_aux X L i t x
      _ = Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i) (Point.map f x.val) := by
        rw [hti, Point.evaluate_map, Point.evaluate_res hi _ x.val hx]
        rfl
      _ = analyticCoefficient i s x := by rw [hf, (hchart i x).2]
  refine ⟨t, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq'
    ((SheafOfModules.toSheaf (analyticRing X)).obj ((analytifyModules X).obj L.module))
    (fun i : AffineFrame L ↦ analyticOpen X i.base) ⊤ (fun _ ↦ homOfLE le_top) ?_ _ _ ?_
  · intro x _
    obtain ⟨i, hi⟩ := hcover x.underlying
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    let U := L.frameCover.opens i.center
    let V := analyticOpen X i.base
    letI : (Over.post (X := U) (Opens.map (analyticToZariski X))).IsContinuous
        ((Opens.grothendieckTopology X.left).over U)
        ((Opens.grothendieckTopology (TopCat.of (ComplexPoint X))).over (analyticOpen X U)) :=
      StageTwo.AnalyticPullback.opensOverPostSiteContinuous (analyticToZariski X) U
    let e := StageTwo.AnalyticPullback.pullbackFrame (analyticToZariski X)
      (analytificationRingMap X) U (frameOver (L.trivial i.center).choose_spec.2.some)
    apply (localSheafFrameCoordinate e V
      ((Opens.map (analyticToZariski X)).map (homOfLE i.subordinate)).le).injective
    exact Subtype.ext (funext (hcoeff i))

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.rankTwo_relativeProj_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChart_restriction_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChart_polynomial_bijective_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChart_overlap_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.completion_isProjective_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.completion_isIntegral_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.completion_isSmooth_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.holomorphic_section_into_completion_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.algebraize_finite_chart_section_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.section_of_finite_chart_factorization_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.analyticCoefficient_analytifyGlobalSection_aux
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.gagaLineGlobalSectionSurjectivity_aux
