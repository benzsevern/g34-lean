module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMapProofs
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafPolynomialSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.SectionsGluing
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame

@[expose] public section

/-! # Sections of `O(d)` on a subscheme of `ℙⁿ_S` and on its copy in `Proj Γ(S)[X]`

Let `e : Proj Γ(S)[X] ≅ ℙⁿ_S` be the identification of the two projective spaces over an affine
base, `J` an ideal sheaf on `ℙⁿ_S` with subscheme `Z`, and `Z'` the subscheme of `J.comap e.hom`.
The map `e` restricts to an isomorphism `Z' ≅ Z`. On both subschemes the restriction of `O(d)`
is framed on the standard charts by the `d`-th powers of the coordinate sections, with the same
transition functions `(X_j / X_i)^d`. This module transports sections along these frames:
a section of `O_{Z'}(d)` goes to the section of `O_Z(d)` with the same chart coefficients.
The polynomial section of a form `f` with coefficients in `Γ(S)`, restricted to `Z'`, goes to the
graded section map of `f`, by the chart formulas of `ProjectiveGradedSectionMapProofs`.

The generic step is `exists_surjective_of_frames`: two modules on isomorphic schemes, with frames
on matching covers and matching transition functions, have their global sections identified by
the chart coefficients.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveSubschemeTransport

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Restricting a multiple of a restricted global section. -/
theorem smul_restrict {Y : Scheme.{u}} (N : Y.Modules) (x : Γ(N, ⊤)) {U V : Y.Opens}
    (h : V ≤ U) (c : Γ(Y, U)) :
    N.presheaf.map (homOfLE h).op (c • N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) =
      Y.presheaf.map (homOfLE h).op c • N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x :=
  (Scheme.Modules.map_smul N (homOfLE h) c _).trans
    (congrArg (fun z => Y.presheaf.map (homOfLE h).op c • z)
      (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_res
        N le_top h x))

/-- Restricting a restricted global section. -/
theorem map_restrict {Y : Scheme.{u}} (N : Y.Modules) (x : Γ(N, ⊤)) {U V : Y.Opens}
    (h : V ≤ U) :
    N.presheaf.map (homOfLE h).op (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) =
      N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x :=
  AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_res
    N le_top h x

/-- Two restricted section maps compose, elementwise. -/
theorem appLE_appLE_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (x : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ x) =
      (f ≫ g).appLE U W (e₂.trans (f.preimage_mono e₁)) x :=
  (CategoryTheory.comp_apply (g.appLE U V e₁) (f.appLE V W e₂) x).symm.trans
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂) x)

/-- Restriction on both sides of a restricted section map, elementwise. -/
theorem map_appLE_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {U U₀ : Y.Opens} {V V₀ : X.Opens}
    (hU : U₀ ≤ U) (hV : V₀ ≤ V) (e : V ≤ f ⁻¹ᵁ U) (e₀ : V₀ ≤ f ⁻¹ᵁ U₀) (x : Γ(Y, U)) :
    X.presheaf.map (homOfLE hV).op (f.appLE U V e x) =
      f.appLE U₀ V₀ e₀ (Y.presheaf.map (homOfLE hU).op x) :=
  ((CategoryTheory.comp_apply (f.appLE U V e) (X.presheaf.map (homOfLE hV).op) x).symm.trans
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f e (homOfLE hV).op) x)).trans
  ((ConcreteCategory.congr_hom (Scheme.Hom.map_appLE f e₀ (homOfLE hU).op) x).symm.trans
    (CategoryTheory.comp_apply (Y.presheaf.map (homOfLE hU).op) (f.appLE U₀ V₀ e₀) x))

/-- Global sections of two modules on isomorphic schemes, framed on matching covers with
matching transition functions, are identified by their chart coefficients: there is a surjection
from the sections of `N'` onto those of `N` sending `σ` to `t` whenever, on every chart, the
coefficient of `σ` is the image of the coefficient of `t`. -/
theorem exists_surjective_of_frames {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [IsIso g]
    (N : Y.Modules) (N' : Y'.Modules) {I : Type u} (W : I → Y.Opens) (W' : I → Y'.Opens)
    (hW : ⊤ ≤ ⨆ i, W i) (hW' : ∀ i, W' i = g ⁻¹ᵁ W i)
    (s : I → Γ(N, ⊤)) (s' : I → Γ(N', ⊤))
    (hs : ∀ i, ∀ V : Y.Opens, V ≤ W i → Function.Bijective fun c : Γ(Y, V) =>
      c • (N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (s i) : Γ(N, V)))
    (hs' : ∀ i, ∀ V : Y'.Opens, V ≤ W' i → Function.Bijective fun c : Γ(Y', V) =>
      c • (N'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (s' i) : Γ(N', V)))
    (a : ∀ i : I, I → Γ(Y, W i))
    (ha : ∀ i j, N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s j) =
      a i j • N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i))
    (ha' : ∀ i j, N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op (s' j) =
      g.appLE (W i) (W' i) (hW' i).le (a i j) •
        N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op (s' i)) :
    ∃ τ : Γ(N', ⊤) → Γ(N, ⊤), Function.Surjective τ ∧
      ∀ (σ : Γ(N', ⊤)) (t : Γ(N, ⊤)), (∀ i, ∃ c : Γ(Y, W i),
          N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op σ =
            g.appLE (W i) (W' i) (hW' i).le c •
              N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op (s' i) ∧
          N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op t =
            c • N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) →
        τ σ = t := by
  classical
  let Corr : Γ(N', ⊤) → Γ(N, ⊤) → Prop := fun σ t => ∀ i, ∃ c : Γ(Y, W i),
    N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op σ =
        g.appLE (W i) (W' i) (hW' i).le c •
          N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op (s' i) ∧
      N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op t =
        c • N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)
  have huniq : ∀ (σ : Γ(N', ⊤)) (t t₀ : Γ(N, ⊤)), Corr σ t → Corr σ t₀ → t = t₀ := by
    intro σ t t₀ ht ht₀
    refine (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible N W ⊤
      (fun _ => le_top) hW).1 t t₀ fun i => ?_
    obtain ⟨c, hσc, htc⟩ := ht i
    obtain ⟨c₀, hσc₀, htc₀⟩ := ht₀ i
    have h1 : g.appLE (W i) (W' i) (hW' i).le c = g.appLE (W i) (W' i) (hW' i).le c₀ :=
      (hs' i (W' i) le_rfl).1 (hσc.symm.trans hσc₀)
    have h2 : c = c₀ :=
      ProjectiveGradedSectionMapProofs.appLE_injective_of_isIso g (W i) (W' i) (hW' i) h1
    exact htc.trans ((congrArg (fun z : Γ(Y, W i) =>
      z • N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) h2).trans htc₀.symm)
  have hW'top : ⊤ ≤ ⨆ i, W' i := by
    have h : (⨆ i, W' i) = g ⁻¹ᵁ ⨆ i, W i :=
      (iSup_congr hW').trans (Scheme.Hom.preimage_iSup g W).symm
    rw [h]
    exact g.preimage_mono hW
  have hex : ∀ t : Γ(N, ⊤), ∃ σ, Corr σ t := by
    intro t
    choose c hc using fun i =>
      (hs i (W i) le_rfl).2 (N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op t)
    have hc' : ∀ i, c i • N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i) =
        N.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op t := hc
    have hcij : ∀ i j, Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (c i) =
        Y.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (c j) *
          Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (a i j) := by
      intro i j
      have e1 : Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (c i) •
            N.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op (s i) =
          N.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op t :=
        (smul_restrict N (s i) (inf_le_left : W i ⊓ W j ≤ W i) (c i)).symm.trans
          ((congrArg (fun z => N.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op z)
            (hc' i)).trans (map_restrict N t (inf_le_left : W i ⊓ W j ≤ W i)))
      have e2 : (Y.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (c j) *
              Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (a i j)) •
            N.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op (s i) =
          N.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op t := by
        rw [mul_smul, ← smul_restrict N (s i) (inf_le_left : W i ⊓ W j ≤ W i) (a i j), ← ha i j,
          map_restrict N (s j) (inf_le_left : W i ⊓ W j ≤ W i),
          ← smul_restrict N (s j) (inf_le_right : W i ⊓ W j ≤ W j) (c j), hc' j,
          map_restrict N t (inf_le_right : W i ⊓ W j ≤ W j)]
      exact (hs i (W i ⊓ W j) inf_le_left).1 (e1.trans e2.symm)
    have hcompat : ∀ i j,
        N'.presheaf.map (homOfLE (inf_le_left : W' i ⊓ W' j ≤ W' i)).op
          (g.appLE (W i) (W' i) (hW' i).le (c i) •
            N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op (s' i)) =
        N'.presheaf.map (homOfLE (inf_le_right : W' i ⊓ W' j ≤ W' j)).op
          (g.appLE (W j) (W' j) (hW' j).le (c j) •
            N'.presheaf.map (homOfLE (le_top : W' j ≤ ⊤)).op (s' j)) := by
      intro i j
      have hO : W' i ⊓ W' j ≤ g ⁻¹ᵁ (W i ⊓ W j) :=
        (inf_le_inf (hW' i).le (hW' j).le).trans_eq (Scheme.Hom.preimage_inf g).symm
      have hcoef : Y'.presheaf.map (homOfLE (inf_le_left : W' i ⊓ W' j ≤ W' i)).op
            (g.appLE (W i) (W' i) (hW' i).le (c i)) =
          Y'.presheaf.map (homOfLE (inf_le_right : W' i ⊓ W' j ≤ W' j)).op
              (g.appLE (W j) (W' j) (hW' j).le (c j)) *
            Y'.presheaf.map (homOfLE (inf_le_left : W' i ⊓ W' j ≤ W' i)).op
              (g.appLE (W i) (W' i) (hW' i).le (a i j)) :=
        (map_appLE_apply g inf_le_left inf_le_left (hW' i).le hO (c i)).trans
          ((congrArg (fun z => g.appLE (W i ⊓ W j) (W' i ⊓ W' j) hO z) (hcij i j)).trans
            ((map_mul (ConcreteCategory.hom (g.appLE (W i ⊓ W j) (W' i ⊓ W' j) hO)) _ _).trans
              (congrArg₂ (· * ·)
              (map_appLE_apply g inf_le_right inf_le_right (hW' j).le hO (c j)).symm
              (map_appLE_apply g inf_le_left inf_le_left (hW' i).le hO (a i j)).symm)))
      have hs'j : N'.presheaf.map (homOfLE (le_top : W' i ⊓ W' j ≤ ⊤)).op (s' j) =
          Y'.presheaf.map (homOfLE (inf_le_left : W' i ⊓ W' j ≤ W' i)).op
              (g.appLE (W i) (W' i) (hW' i).le (a i j)) •
            N'.presheaf.map (homOfLE (le_top : W' i ⊓ W' j ≤ ⊤)).op (s' i) := by
        rw [← map_restrict N' (s' j) (inf_le_left : W' i ⊓ W' j ≤ W' i), ha' i j,
          smul_restrict]
      rw [smul_restrict, smul_restrict, hs'j, ← mul_smul, hcoef]
    obtain ⟨σ, hσ⟩ := (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible N' W'
      ⊤ (fun _ => le_top) hW'top).2 (fun i => g.appLE (W i) (W' i) (hW' i).le (c i) •
        N'.presheaf.map (homOfLE (le_top : W' i ≤ ⊤)).op (s' i)) hcompat
    exact ⟨σ, fun i => ⟨c i, hσ i, (hc' i).symm⟩⟩
  let τ : Γ(N', ⊤) → Γ(N, ⊤) := fun σ => if h : ∃ t, Corr σ t then h.choose else 0
  have hτ : ∀ (σ : Γ(N', ⊤)) (t : Γ(N, ⊤)), Corr σ t → τ σ = t := by
    intro σ t h
    have hσ : ∃ t, Corr σ t := ⟨t, h⟩
    change (if h : ∃ t, Corr σ t then h.choose else 0) = t
    rw [dite_eq_left hσ]
    exact huniq σ _ _ hσ.choose_spec h
  refine ⟨τ, fun t => ?_, hτ⟩
  obtain ⟨σ, hσ⟩ := hex t
  exact ⟨σ, hτ σ t hσ⟩

/-- The coordinate ratio `X_j / X_i` is compatible with extending coefficients. -/
theorem map_appLE_coordinateRatioSection (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (i j : Fin (n + 1)) :
    (ProjSpace.map R A n).appLE (ProjSpace.standardOpen R n i) (ProjSpace.standardOpen A n i)
        (ProjectiveGradedSectionMapProofs.map_standardOpen_le R A n i)
        (ProjSpace.coordinateRatioSection R n i j) =
      ProjSpace.coordinateRatioSection A n i j := by
  have h := ProjectiveGradedSectionMapProofs.map_appLE_homogeneousRatioSection R A n 1
    ⟨MvPolynomial.X j, ProjSpace.X_mem_one R n j⟩ i
  have hX : (⟨ProjSpace.mvMapGraded R A n (MvPolynomial.X j),
        (ProjSpace.mvMapGraded R A n).map_mem (ProjSpace.X_mem_one R n j)⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A 1) =
      ⟨MvPolynomial.X j, ProjSpace.X_mem_one A n j⟩ :=
    Subtype.ext (ProjSpace.mvMapGraded_X R A n j)
  exact h.trans (congrArg (fun p => ProjSpace.homogeneousRatioSection A n 1 p i) hX)

/-- On the preimage of the `i`-th chart, the pulled-back `d`-th power of the `j`-th coordinate
section is `(X_j / X_i)^d` times that of the `i`-th one. -/
theorem pullback_coordinateFrame_transition (R : Type u) [CommRing R] (n d : ℕ) {Y : Scheme.{u}}
    (p : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i j : Fin (n + 1)) :
    ((Scheme.Modules.pullback p).obj ((ProjSpace.twistingSheaf R n).tensorPow d)).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ ProjSpace.standardOpen R n i ≤ ⊤)).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤)
          (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d)) =
      p.app (ProjSpace.standardOpen R n i) (ProjSpace.coordinateRatioSection R n i j ^ d) •
        ((Scheme.Modules.pullback p).obj ((ProjSpace.twistingSheaf R n).tensorPow d)).presheaf.map
          (homOfLE (le_top : p ⁻¹ᵁ ProjSpace.standardOpen R n i ≤ ⊤)).op
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤)
            (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)) := by
  let L := (ProjSpace.twistingSheaf R n).tensorPow d
  let U := ProjSpace.standardOpen R n i
  have h1 := ProjectiveGradedSectionMapProofs.FramePullback.res_eta p L (le_top : U ≤ ⊤)
    (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d)
  have h2 := ProjectiveGradedSectionMapProofs.FramePullback.res_eta p L (le_top : U ≤ ⊤)
    (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)
  have h3 := ProjSpace.coordinateRatioSection_pow_smul_twistingCoordinateSection R n d i j
  have h4 := ProjectiveGradedSectionMapProofs.FramePullback.eta_smul p L U
    (ProjSpace.coordinateRatioSection R n i j ^ d)
    (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d))
  refine h1.trans ?_
  refine (congrArg (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.eta
    p L U) h3.symm).trans ?_
  refine h4.trans ?_
  exact congrArg (fun z => p.app U (ProjSpace.coordinateRatioSection R n i j ^ d) • z) h2.symm

/-- On the preimage of the `i`-th chart, the pulled-back polynomial section of a form `f` is
`f / X_i^d` times the pulled-back `d`-th power of the `i`-th coordinate section. -/
theorem pullback_polynomialSection_restrict (R : Type u) [CommRing R] (n d : ℕ)
    {Y : Scheme.{u}} (p : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    ((Scheme.Modules.pullback p).obj ((ProjSpace.twistingSheaf R n).tensorPow d)).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ ProjSpace.standardOpen R n i ≤ ⊤)).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤)
          (ProjSpace.polynomialTwistingSection R n d f)) =
      p.app (ProjSpace.standardOpen R n i) (ProjSpace.homogeneousRatioSection R n d f i) •
        ((Scheme.Modules.pullback p).obj ((ProjSpace.twistingSheaf R n).tensorPow d)).presheaf.map
          (homOfLE (le_top : p ⁻¹ᵁ ProjSpace.standardOpen R n i ≤ ⊤)).op
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤)
            (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)) := by
  let L := (ProjSpace.twistingSheaf R n).tensorPow d
  let U := ProjSpace.standardOpen R n i
  have h1 := ProjectiveGradedSectionMapProofs.FramePullback.res_eta p L (le_top : U ≤ ⊤)
    (ProjSpace.polynomialTwistingSection R n d f)
  have h2 := ProjectiveGradedSectionMapProofs.FramePullback.res_eta p L (le_top : U ≤ ⊤)
    (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)
  have h3 := ProjSpace.polynomialTwistingSection_restrict R n d f i
  have h4 := ProjectiveGradedSectionMapProofs.FramePullback.eta_smul p L U
    (ProjSpace.homogeneousRatioSection R n d f i)
    (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d))
  refine h1.trans ?_
  refine (congrArg (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.eta
    p L U) h3).trans ?_
  refine h4.trans ?_
  exact congrArg (fun z => p.app U (ProjSpace.homogeneousRatioSection R n d f i) • z) h2.symm

/-- The pulled-back `d`-th power of the `i`-th coordinate section is a frame over the preimage
of the `i`-th chart. -/
theorem pullback_coordinateFrame_bijective (R : Type u) [CommRing R] (n d : ℕ)
    {Y : Scheme.{u}} (p : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) (V : Y.Opens) (hV : V ≤ p ⁻¹ᵁ ProjSpace.standardOpen R n i) :
    Function.Bijective fun c : Γ(Y, V) =>
      c • (((Scheme.Modules.pullback p).obj ((ProjSpace.twistingSheaf R n).tensorPow d)).presheaf.map
        (homOfLE (le_top : V ≤ ⊤)).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤)
          (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)) :
        Γ((Scheme.Modules.pullback p).obj ((ProjSpace.twistingSheaf R n).tensorPow d), V)) :=
  Scheme.Modules.bijective_smul_unit_app_of_bijective_smul p
    ((ProjSpace.twistingSheaf R n).tensorPow d)
    (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)
    (V := ProjSpace.standardOpen R n i)
    (fun _ hU =>
      ((ProjSpace.isFrameOn_twistingCoordinateSection R n i).tensorPowSection_monoidalV2 d)
        le_top hU) V hV

/-- A section restricted along `ι` and then transported along `g` is the restriction along `ι'`
of its image under `φ`, when `g ≫ ι = ι' ≫ φ`. -/
theorem appLE_transport_of_comp {Y Y' X P : Scheme.{u}} (ι : Y ⟶ X) (ι' : Y' ⟶ P) (φ : P ⟶ X)
    (g : Y' ⟶ Y) (hg : g ≫ ι = ι' ≫ φ) (V : X.Opens) (D : P.Opens) (hD : D ≤ φ ⁻¹ᵁ V)
    (h : ι' ⁻¹ᵁ D ≤ g ⁻¹ᵁ (ι ⁻¹ᵁ V)) (y : Γ(X, V)) :
    g.appLE (ι ⁻¹ᵁ V) (ι' ⁻¹ᵁ D) h (ι.app V y) = ι'.app D (φ.appLE V D hD y) := by
  calc g.appLE (ι ⁻¹ᵁ V) (ι' ⁻¹ᵁ D) h (ι.app V y)
      = g.appLE (ι ⁻¹ᵁ V) (ι' ⁻¹ᵁ D) h (ι.appLE V (ι ⁻¹ᵁ V) le_rfl y) :=
        congrArg (fun z => g.appLE (ι ⁻¹ᵁ V) (ι' ⁻¹ᵁ D) h z)
          (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE ι) y)
    _ = (g ≫ ι).appLE V (ι' ⁻¹ᵁ D) _ y :=
        appLE_appLE_apply g ι V (ι ⁻¹ᵁ V) (ι' ⁻¹ᵁ D) le_rfl h y
    _ = (ι' ≫ φ).appLE V (ι' ⁻¹ᵁ D) (ι'.preimage_mono hD) y :=
        ConcreteCategory.congr_hom
          (ProjectiveGradedSectionMapProofs.appLE_eq_of_eq hg V (ι' ⁻¹ᵁ D) _ _) y
    _ = ι'.appLE D (ι' ⁻¹ᵁ D) le_rfl (φ.appLE V D hD y) :=
        (appLE_appLE_apply ι' φ V D (ι' ⁻¹ᵁ D) hD le_rfl y).symm
    _ = ι'.app D (φ.appLE V D hD y) :=
        ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app ι') _

/-- When `g ≫ q = ι' ≫ ProjSpace.map K A n`, the preimage of the `i`-th chart of `ℙⁿ_A` under
`ι'` is the preimage under `g` of the preimage of the `i`-th chart of `ℙⁿ_K` under `q`. -/
theorem preimage_standardOpen_of_comp (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    (n : ℕ) {Y Y' : Scheme.{0}}
    (q : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    (ι' : Y' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) (g : Y' ⟶ Y)
    (hgq : g ≫ q = ι' ≫ ProjSpace.map K A n) (i : Fin (n + 1)) :
    ι' ⁻¹ᵁ ProjSpace.standardOpen A n i = g ⁻¹ᵁ (q ⁻¹ᵁ ProjSpace.standardOpen K n i) := by
  rw [← Scheme.Hom.comp_preimage g q, hgq]
  exact congrArg (fun U => ι' ⁻¹ᵁ U)
    (ProjectiveGradedSectionMapProofs.map_preimage_standardOpen K A n i).symm

/-- Pulled back along `q : Y ⟶ ℙⁿ_K` and along `ι' : Y' ⟶ ℙⁿ_A`, with an isomorphism
`g : Y' ⟶ Y` such that `g ≫ q = ι' ≫ ProjSpace.map K A n`, the sections of `O(d)` are
identified by their coefficients against the pulled-back coordinate frames. -/
theorem exists_surjective_pullback_twist (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    (n d : ℕ) {Y Y' : Scheme.{0}}
    (q : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    (ι' : Y' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) (g : Y' ⟶ Y)
    [IsIso g] (hgq : g ≫ q = ι' ≫ ProjSpace.map K A n) :
    ∃ τ : Γ((Scheme.Modules.pullback ι').obj ((ProjSpace.twistingSheaf A n).tensorPow d), ⊤) →
        Γ((Scheme.Modules.pullback q).obj ((ProjSpace.twistingSheaf K n).tensorPow d), ⊤),
      Function.Surjective τ ∧
      ∀ (σ : Γ((Scheme.Modules.pullback ι').obj ((ProjSpace.twistingSheaf A n).tensorPow d), ⊤))
        (t : Γ((Scheme.Modules.pullback q).obj ((ProjSpace.twistingSheaf K n).tensorPow d), ⊤)),
        (∀ i : Fin (n + 1), ∃ c : Γ(Y, q ⁻¹ᵁ ProjSpace.standardOpen K n i),
          ((Scheme.Modules.pullback ι').obj
              ((ProjSpace.twistingSheaf A n).tensorPow d)).presheaf.map
              (homOfLE (le_top : ι' ⁻¹ᵁ ProjSpace.standardOpen A n i ≤ ⊤)).op σ =
            g.appLE (q ⁻¹ᵁ ProjSpace.standardOpen K n i) (ι' ⁻¹ᵁ ProjSpace.standardOpen A n i)
                (preimage_standardOpen_of_comp K A n q ι' g hgq i).le c •
              ((Scheme.Modules.pullback ι').obj
                  ((ProjSpace.twistingSheaf A n).tensorPow d)).presheaf.map
                (homOfLE (le_top : ι' ⁻¹ᵁ ProjSpace.standardOpen A n i ≤ ⊤)).op
                ((((Scheme.Modules.pullbackPushforwardAdjunction ι').unit.app
                  ((ProjSpace.twistingSheaf A n).tensorPow d)).app ⊤)
                  (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection A n i) d)) ∧
          ((Scheme.Modules.pullback q).obj
              ((ProjSpace.twistingSheaf K n).tensorPow d)).presheaf.map
              (homOfLE (le_top : q ⁻¹ᵁ ProjSpace.standardOpen K n i ≤ ⊤)).op t =
            c • ((Scheme.Modules.pullback q).obj
                  ((ProjSpace.twistingSheaf K n).tensorPow d)).presheaf.map
                (homOfLE (le_top : q ⁻¹ᵁ ProjSpace.standardOpen K n i ≤ ⊤)).op
                ((((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
                  ((ProjSpace.twistingSheaf K n).tensorPow d)).app ⊤)
                  (Scheme.Modules.tensorPowSection
                    (ProjSpace.twistingCoordinateSection K n i) d))) →
        τ σ = t := by
  have hW' := preimage_standardOpen_of_comp K A n q ι' g hgq
  have hW : ⊤ ≤ ⨆ i, q ⁻¹ᵁ ProjSpace.standardOpen K n i :=
    (q.iSup_preimage_eq_top (Proj.iSup_basicOpen_eq_top
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
      (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
      (ProjSpace.irrelevant_le_span_X K n))).ge
  have hga : ∀ i j : Fin (n + 1),
      g.appLE (q ⁻¹ᵁ ProjSpace.standardOpen K n i) (ι' ⁻¹ᵁ ProjSpace.standardOpen A n i)
          (hW' i).le
          (q.app (ProjSpace.standardOpen K n i) (ProjSpace.coordinateRatioSection K n i j ^ d)) =
        ι'.app (ProjSpace.standardOpen A n i) (ProjSpace.coordinateRatioSection A n i j ^ d) :=
    fun i j =>
      (appLE_transport_of_comp q ι' (ProjSpace.map K A n) g hgq (ProjSpace.standardOpen K n i)
        (ProjSpace.standardOpen A n i) (ProjectiveGradedSectionMapProofs.map_standardOpen_le K A n i)
        (hW' i).le _).trans
      (congrArg (fun z => ι'.app (ProjSpace.standardOpen A n i) z)
        ((map_pow (ConcreteCategory.hom ((ProjSpace.map K A n).appLE
            (ProjSpace.standardOpen K n i) (ProjSpace.standardOpen A n i)
            (ProjectiveGradedSectionMapProofs.map_standardOpen_le K A n i))) _ _).trans
          (congrArg (· ^ d) (map_appLE_coordinateRatioSection K A n i j))))
  exact exists_surjective_of_frames g _ _ (fun i => q ⁻¹ᵁ ProjSpace.standardOpen K n i)
    (fun i => ι' ⁻¹ᵁ ProjSpace.standardOpen A n i) hW hW'
    (fun i => (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
      ((ProjSpace.twistingSheaf K n).tensorPow d)).app ⊤)
      (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection K n i) d))
    (fun i => (((Scheme.Modules.pullbackPushforwardAdjunction ι').unit.app
      ((ProjSpace.twistingSheaf A n).tensorPow d)).app ⊤)
      (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection A n i) d))
    (fun i V hV => pullback_coordinateFrame_bijective K n d q i V hV)
    (fun i V hV => pullback_coordinateFrame_bijective A n d ι' i V hV)
    (fun i j => q.app (ProjSpace.standardOpen K n i)
      (ProjSpace.coordinateRatioSection K n i j ^ d))
    (fun i j => pullback_coordinateFrame_transition K n d q i j)
    (fun i j => (pullback_coordinateFrame_transition A n d ι' i j).trans
      (congrArg (fun z => z • ((Scheme.Modules.pullback ι').obj
          ((ProjSpace.twistingSheaf A n).tensorPow d)).presheaf.map
        (homOfLE (le_top : ι' ⁻¹ᵁ ProjSpace.standardOpen A n i ≤ ⊤)).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction ι').unit.app
          ((ProjSpace.twistingSheaf A n).tensorPow d)).app ⊤)
          (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection A n i) d)))
        (hga i j).symm))

set_option maxHeartbeats 400000 in
/-- Along an identification `e` of `Proj Γ(S)[X]` with `ℙⁿ_S`, the sections of `O(d)` on the
subscheme of `J.comap e.hom` map onto the sections of `O(d)` on the subscheme of `J` pushed to
`S`, and the restriction of the polynomial section of a form `f` goes to the graded section map
of `f`. This is the statement of `projectiveGradedSectionMap_restriction_transport`. -/
theorem restrictionTransport (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ) :
    ∃ τ : Γ((Scheme.Modules.pushforward (J.comap e.hom).subschemeι).obj
          ((Scheme.Modules.pullback (J.comap e.hom).subschemeι).obj
            ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)), ⊤) →
        Γ(projectiveFlatteningSections n J d, ⊤),
      Function.Surjective τ ∧
      ∀ f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d,
        τ ((((Scheme.Modules.pullbackPushforwardAdjunction (J.comap e.hom).subschemeι).unit.app
            ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)).app ⊤)
              (ProjSpace.polynomialTwistingSection Γ(S.left, ⊤) n d f)) =
          projectiveGradedSectionMap n J d f := by
  let _ : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  have hmap : e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.map ℂ Γ(S.left, ⊤) n := hfst
  obtain ⟨g, hgiso, hg⟩ : ∃ g : (J.comap e.hom).subscheme ⟶ J.subscheme,
      IsIso g ∧ g ≫ J.subschemeι = (J.comap e.hom).subschemeι ≫ e.hom :=
    ⟨(J.comapIso e.hom).hom ≫ pullback.snd e.hom J.subschemeι, inferInstance, by
      rw [Category.assoc, ← pullback.condition,
        Scheme.IdealSheafData.comapIso_hom_fst_assoc]⟩
  have hgq : g ≫ J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
      (J.comap e.hom).subschemeι ≫ ProjSpace.map ℂ Γ(S.left, ⊤) n := by
    rw [← Category.assoc, hg, Category.assoc, hmap]
  have hDR : ∀ i : Fin (n + 1), ProjSpace.standardOpen Γ(S.left, ⊤) n i ≤
      e.hom ⁻¹ᵁ (pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ
        ProjSpace.standardOpen ℂ n i) := by
    intro i
    have h := ProjectiveGradedSectionMapProofs.map_standardOpen_le ℂ Γ(S.left, ⊤) n i
    rw [← hmap] at h
    exact h
  obtain ⟨τ, hτs, hτ⟩ := @exists_surjective_pullback_twist ℂ Γ(S.left, ⊤) _ _ _ n d _ _
    (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom)
    (J.comap e.hom).subschemeι g hgiso hgq
  refine ⟨τ, hτs, fun f => hτ _ _ fun i => ⟨J.subschemeι.appLE
    (pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ ProjSpace.standardOpen ℂ n i)
    ((J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom) ⁻¹ᵁ
      ProjSpace.standardOpen ℂ n i)
    le_rfl (ProjectiveGradedSectionMapProofs.chartNumerator n d f i), ?_, ?_⟩⟩
  · refine (pullback_polynomialSection_restrict Γ(S.left, ⊤) n d (J.comap e.hom).subschemeι i
      f).trans ?_
    refine congrArg (fun z => z • _) ?_
    refine Eq.symm ?_
    refine (congrArg (fun z => g.appLE _ _ _ z)
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app J.subschemeι)
        (ProjectiveGradedSectionMapProofs.chartNumerator n d f i))).trans ?_
    refine (appLE_transport_of_comp J.subschemeι (J.comap e.hom).subschemeι e.hom g hg
      (pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ ProjSpace.standardOpen ℂ n i)
      (ProjSpace.standardOpen Γ(S.left, ⊤) n i) (hDR i) _ _).trans ?_
    exact congrArg (fun z => (J.comap e.hom).subschemeι.app
        (ProjSpace.standardOpen Γ(S.left, ⊤) n i) z)
      (ProjectiveGradedSectionMapProofs.chartNumerator_appLE n e hfst hsnd d f i (hDR i))
  · exact ProjectiveGradedSectionMapProofs.chart_restrict n J d f i

#print axioms exists_surjective_of_frames
#print axioms exists_surjective_pullback_twist
#print axioms restrictionTransport

end HodgeLean.Foundations.Library.Hilbert.ProjectiveSubschemeTransport
