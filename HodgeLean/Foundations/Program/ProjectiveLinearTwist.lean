module

public import HodgeLean.Foundations.Program.SchoenCycleS3LinearOver
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistingReconstruction
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_of_iSup_monoidalV2
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafPolynomialSections
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts

/-! Algebraic transport of the degree-one projective twist under linear substitution. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle

namespace HodgeLean.Foundations.Program.ProjectiveLinearTwist

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G[" n "]" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
local notation "P[" n "]" => Proj (G[n])
local notation "L[" n "]" => ProjSpace.twistingSheaf ℂ n
local notation "D[" f "]" => Proj.basicOpen _ (Subtype.val f)

private abbrev coordinate (n : ℕ) (i : Fin (n + 1)) : G[n] 1 :=
  ⟨MvPolynomial.X i, ProjSpace.X_mem_one ℂ n i⟩

local notation "coord[" n ", " i "]" => coordinate n i

private def fraction {n : ℕ} (f g : G[n] 1) :
    HomogeneousLocalization.Away (G[n]) f.val :=
  Away.mk (G[n]) f.property 1 g.val
    (by simpa only [nsmul_eq_mul, Nat.cast_id, one_mul] using g.property)

private def ratioSection {n : ℕ} (f g : G[n] 1) : Γ(P[n], D[f]) :=
  Proj.awayToSection _ f.val (fraction f g)

private theorem ratioSection_self {n : ℕ} (f : G[n] 1) :
    ratioSection f f = 1 := by
  unfold ratioSection
  have h : fraction f f = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [fraction, Away.val_mk, HomogeneousLocalization.val_one, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [pow_one, Submonoid.coe_one, one_mul, mul_one]⟩
  rw [h, map_one]

private theorem ratioSection_mul {n : ℕ} (f g h : G[n] 1)
    {V : (P[n]).Opens} (hf : V ≤ D[f]) (hg : V ≤ D[g]) :
    rO hf (ratioSection f g) * rO hg (ratioSection g h) = rO hf (ratioSection f h) := by
  apply Subtype.ext
  funext x
  haveI : x.val.asHomogeneousIdeal.toIdeal.IsPrime :=
    (show ProjectiveSpectrum (G[n]) from x.val).isPrime
  have hxF : f.val ∈ x.val.asHomogeneousIdeal.toIdeal.primeCompl := hf x.property
  have hxG : g.val ∈ x.val.asHomogeneousIdeal.toIdeal.primeCompl := hg x.property
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.mapId (G[n]) (Submonoid.powers_le.mpr hxF)
      (fraction f g) * HomogeneousLocalization.mapId (G[n]) (Submonoid.powers_le.mpr hxG)
      (fraction g h)).val =
    (HomogeneousLocalization.mapId (G[n]) (Submonoid.powers_le.mpr hxF)
      (fraction f h)).val
  rw [HomogeneousLocalization.val_mul]
  change Localization.mk g.val ⟨f.val ^ 1, pow_mem hxF 1⟩ *
      Localization.mk h.val ⟨g.val ^ 1, pow_mem hxG 1⟩ =
    Localization.mk h.val ⟨f.val ^ 1, pow_mem hxF 1⟩
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, pow_one, one_mul]
  ring

private theorem ratioSection_unit {n : ℕ} (f g : G[n] 1)
    {V : (P[n]).Opens} (hf : V ≤ D[f]) (hg : V ≤ D[g]) :
    IsUnit (rO hf (ratioSection f g)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨rO hg (ratioSection g f), (ratioSection_mul f g f hf hg).trans ?_⟩
  rw [ratioSection_self, map_one]

private def linearCoordinate {n : ℕ} (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    (i : Fin (n + 1)) : G[n] 1 :=
  ⟨s2e_gradedLinearSubstitution T (MvPolynomial.X i),
    (s2e_gradedLinearSubstitution T).map_mem (ProjSpace.X_mem_one ℂ n i)⟩

private theorem linearProj_standardOpen {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    (s2e_linearProjIso T).hom ⁻¹ᵁ ProjSpace.standardOpen ℂ n i = D[linearCoordinate T i] :=
  Proj.map_preimage_basicOpen _ _ _

private theorem linearProj_ratioSection {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) (i j : Fin (n + 1)) :
    ((s2e_linearProjIso T).hom.appLE (ProjSpace.standardOpen ℂ n i)
      (D[linearCoordinate T i]) (linearProj_standardOpen T i).ge)
        (ProjSpace.coordinateRatioSection ℂ n i j) =
      ratioSection (linearCoordinate T i) (linearCoordinate T j) := by
  let φ := s2e_gradedLinearSubstitution T
  let hφ := s2e_gradedLinearSubstitution_irrelevant T
  let t : Away (G[n]) (MvPolynomial.X i) := ProjSpace.ratio ℂ n i j
  have ht : Away.map φ (MvPolynomial.X i) t =
      fraction (linearCoordinate T i) (linearCoordinate T j) := by
    simp only [t, ProjSpace.ratio, Away.map_mk, fraction, linearCoordinate, φ]
  change (Proj.awayToSection (G[n]) (MvPolynomial.X i) ≫
    (Proj.map φ hφ).appLE (Proj.basicOpen (G[n]) (MvPolynomial.X i))
      (Proj.basicOpen (G[n]) (φ (MvPolynomial.X i))) (by rfl)) t = _
  rw [Proj.awayToSection_comp_appLE φ hφ (ProjSpace.X_mem_one ℂ n i)]
  rw [CategoryTheory.comp_apply]
  change Proj.awayToSection (G[n]) (φ (MvPolynomial.X i))
    (Away.map φ (MvPolynomial.X i) t) = _
  rw [ht]
  rfl

private abbrev restrictSection {X : Scheme} (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (s : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op s

private theorem restrictSection_comp {X : Scheme} (M : X.Modules) {U V W : X.Opens}
    (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(M, U)) :
    restrictSection M hWV (restrictSection M hVU s) =
      restrictSection M (hWV.trans hVU) s := by
  unfold restrictSection
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

private theorem polynomialTwist_restrict {n : ℕ} (f : G[n] 1) (k : Fin (n + 1))
    {W : (P[n]).Opens} (h : W ≤ ProjSpace.standardOpen ℂ n k) :
    restrictSection ((L[n]).tensorPow 1) (le_top : W ≤ ⊤)
        (ProjSpace.polynomialTwistingSection ℂ n 1 f) =
      rO h (ratioSection (coord[n, k]) f) •
        restrictSection ((L[n]).tensorPow 1) (le_top : W ≤ ⊤)
          (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n k) 1) := by
  let M := (L[n]).tensorPow 1
  have hσ : restrictSection M (le_top : ProjSpace.standardOpen ℂ n k ≤ ⊤)
        (ProjSpace.polynomialTwistingSection ℂ n 1 f) =
      ProjSpace.homogeneousRatioSection ℂ n 1 f k •
        restrictSection M le_top (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n k) 1) :=
    ProjSpace.polynomialTwistingSection_restrict ℂ n 1 f k
  rw [← restrictSection_comp M (le_top : ProjSpace.standardOpen ℂ n k ≤ ⊤) h, hσ]
  change M.presheaf.map (homOfLE h).op (_ • _) = _
  rw [M.map_smul]
  change rO h (ratioSection (coord[n, k]) f) • restrictSection M h
    (restrictSection M le_top (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n k) 1)) = _
  rw [restrictSection_comp]

private theorem polynomialTwist_isFrameOn {n : ℕ} (f : G[n] 1) :
    IsFrameOn (ProjSpace.polynomialTwistingSection ℂ n 1 f) D[f] := by
  let M := (L[n]).tensorPow 1
  let U : (P[n]).Opens := D[f]
  let V (k : ULift.{0} (Fin (n + 1))) := U ⊓ ProjSpace.twistingCover ℂ n k
  have hc : (⨆ k, V k) = U := by
    change (⨆ k, U ⊓ ProjSpace.twistingCover ℂ n k) = U
    rw [← inf_iSup_eq, ProjSpace.iSup_twistingCover, inf_top_eq]
  change IsFrameOn (ProjSpace.polynomialTwistingSection ℂ n 1 f) U
  rw [← hc]
  refine IsFrameOn.of_iSup_monoidalV2 V (fun k ↦ ?_)
  have hStandard : V k ≤ ProjSpace.standardOpen ℂ n k.down := inf_le_right
  have hF : V k ≤ D[f] := inf_le_left
  have hFrame := IsFrameOn.tensorPowSection_monoidalV2
    (ProjSpace.isFrameOn_twistingCoordinateSection ℂ n k.down) 1
  have hFrame' := (hFrame.map (homOfLE (le_top : V k ≤ ⊤))).mono hStandard
  have hScaled := GlueT2.isFrameOn_unit_smul hFrame'
    (rO hStandard (ratioSection (coord[n, k.down]) f))
    (ratioSection_unit (coord[n, k.down]) f hStandard hF)
  rw [← polynomialTwist_restrict f k.down hStandard] at hScaled
  intro W hWU hWV
  have hb := hScaled hWV hWV
  simpa only [restrictSection_comp] using hb

private theorem linearProj_presentationRatio {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) (i j : Fin (n + 1)) :
    let g := (s2e_linearProjIso T).hom
    let U := g ⁻¹ᵁ ProjSpace.standardOpen ℂ n i
    let M := (L[n]).tensorPow 1
    let σ := fun a ↦ ProjSpace.polynomialTwistingSection ℂ n 1 (linearCoordinate T a)
    g.app (ProjSpace.standardOpen ℂ n i) (ProjSpace.coordinateRatioSection ℂ n i j) •
      restrictSection M (le_top : U ≤ ⊤) (σ i) =
      restrictSection M (le_top : U ≤ ⊤) (σ j) := by
  let g := (s2e_linearProjIso T).hom
  let U := g ⁻¹ᵁ ProjSpace.standardOpen ℂ n i
  let M := (L[n]).tensorPow 1
  let σ := fun a ↦ ProjSpace.polynomialTwistingSection ℂ n 1 (linearCoordinate T a)
  let V (k : ULift.{0} (Fin (n + 1))) := U ⊓ ProjSpace.twistingCover ℂ n k
  have hc : U ≤ ⨆ k, V k := by
    change U ≤ ⨆ k, U ⊓ ProjSpace.twistingCover ℂ n k
    rw [← inf_iSup_eq, ProjSpace.iSup_twistingCover, inf_top_eq]
  let a := g.app (ProjSpace.standardOpen ℂ n i) (ProjSpace.coordinateRatioSection ℂ n i j)
  change a • restrictSection M (le_top : U ≤ ⊤) (σ i) =
    restrictSection M (le_top : U ≤ ⊤) (σ j)
  apply TopCat.Sheaf.eq_of_locally_eq' (F := ⟨M.presheaf, M.isSheaf⟩)
    V U (fun _ ↦ homOfLE inf_le_left) hc
  intro k
  have hVU : V k ≤ U := inf_le_left
  have hStd : V k ≤ ProjSpace.standardOpen ℂ n k.down := inf_le_right
  have hLin : V k ≤ D[linearCoordinate T i] :=
    hVU.trans (linearProj_standardOpen T i).le
  have hApp : rO hVU a = rO hLin (ratioSection (linearCoordinate T i) (linearCoordinate T j)) := by
    rw [← linearProj_ratioSection T i j]
    have hRestrict := congrArg (fun f ↦ f (ProjSpace.coordinateRatioSection ℂ n i j))
      (g.appLE_map (linearProj_standardOpen T i).ge (homOfLE hLin).op)
    exact hRestrict.symm
  change restrictSection M hVU (a • restrictSection M le_top (σ i)) =
    restrictSection M hVU (restrictSection M le_top (σ j))
  change M.presheaf.map (homOfLE hVU).op _ = _
  rw [M.map_smul]
  change rO hVU a • restrictSection M hVU (restrictSection M le_top (σ i)) = _
  rw [restrictSection_comp, restrictSection_comp, hApp,
    polynomialTwist_restrict (linearCoordinate T i) k.down hStd,
    polynomialTwist_restrict (linearCoordinate T j) k.down hStd, smul_smul, mul_comm,
    ratioSection_mul (coord[n, k.down]) (linearCoordinate T i) (linearCoordinate T j) hStd hLin]

private def linearProj_presentation {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) :
    ((L[n]).tensorPow 1).ProjPresentation (ProjSpace.π ℂ n) n where
  σ i := ProjSpace.polynomialTwistingSection ℂ n 1 (linearCoordinate T i)
  toProj := (s2e_linearProjIso T).hom
  toProj_π := by
    unfold ProjSpace.π
    rw [← Category.assoc, s2e_linearProjIso_toSpecZero]
  frame i W hW :=
    polynomialTwist_isFrameOn (linearCoordinate T i) le_top
      (hW.trans (linearProj_standardOpen T i).le)
  app_ratio_smul i j := linearProj_presentationRatio T i j

/-- Homogeneous linear substitution preserves the degree-one twisting sheaf.
Source: Mathlib `Proj.awayToSection_comp_appLE` and the polynomial-section construction
in `ProjSpace.polynomialTwistingSection_restrict`. -/
theorem pullback_twistingSheaf_iso {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) :
    Nonempty (((Scheme.Modules.pullback (s2e_linearProjIso T).hom).obj (L[n])) ≅ L[n]) := by
  let e := s2e_linearProjIso T
  obtain ⟨p, _, hp⟩ :=
    ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq e.hom
      (linearProj_presentation T.symm)
  have hBase : e.hom ≫ ProjSpace.π ℂ n = ProjSpace.π ℂ n :=
    (linearProj_presentation T).toProj_π
  have hProj : p.toProj = 𝟙 _ := hp.trans e.hom_inv_id
  have hReconstruct (f : P[n] ⟶ Spec ↧ℂ) (hπ : f = ProjSpace.π ℂ n)
      (q : ((Scheme.Modules.pullback e.hom).obj ((L[n]).tensorPow 1)).ProjPresentation f n)
      (hq : q.toProj = 𝟙 _) :
      Nonempty (((Scheme.Modules.pullback e.hom).obj ((L[n]).tensorPow 1)) ≅ L[n]) := by
    subst f
    exact HodgeLean.Foundations.Library.Hilbert.twistingSheaf_iso_of_identityPresentation
      ℂ n _ q hq
  obtain ⟨h⟩ := hReconstruct _ hBase p hProj
  exact ⟨(Scheme.Modules.pullback e.hom).mapIso (L[n]).tensorPowOneIso.symm ≪≫ h⟩

end HodgeLean.Foundations.Program.ProjectiveLinearTwist

#print axioms HodgeLean.Foundations.Program.ProjectiveLinearTwist.pullback_twistingSheaf_iso
