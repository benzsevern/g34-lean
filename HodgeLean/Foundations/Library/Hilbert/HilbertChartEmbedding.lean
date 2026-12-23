module

public import HodgeLean.Foundations.Library.Hilbert.HilbertChartSurjective
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistProjective
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMapProofs
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputs

/-! # The chart embedding of a projective family over an affine open (H-hilb U9, gap G1)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp. 90-94).
The paper is silent; standard source EGA II 2.8.10 / Stacks Tag 01MX (`Proj` commutes with
base change: `Proj R[x₀..x_N] ≅ Spec R ×_ℤ Proj ℤ[x₀..x_N]`), citation not checked against the text.

The base change of projective space is, in the general form
`Proj A[x] ≅ Spec A ×_{Spec R} Proj R[x]` with its charts and naturality:
`AlgebraicGeometry.ProjSpace.coefficientExtension_isPullback` (gluing),
`AlgebraicGeometry.ProjSpace.chartCoefficient_isPushout` and `chartMap_isPullback` (chart-wise),
`AlgebraicGeometry.ProjSpace.map_preimage_coordinate` (the charts `D₊(x_j)`),
`ProjectivePresentsBaseChange.projSpace_map_comp` (naturality in the coefficient ring) and, for
`R → ℤ`, `AlgebraicGeometry.ProjSpace.integerProjectiveSpace_isPullback` and `projectiveSpaceIso`.

This file builds what U9 needs on top of it. For a projective family `Z ⊂ A ×_S H` and an affine
open `U ⊂ H` with `R = Γ(H, U)`:
* `chartEmbedding`: the morphism `Z_U → Proj R[x₀..x_N]` given by `Z_U → U → Spec R` and
  `chartProjMap : Z → Proj ℤ[x₀..x_N]` through `integerProjectiveSpace_isPullback`;
* `chartEmbedding_preimage_basicOpen`: it pulls `D₊(x_j)` back to the chart `chartOpen j`;
* `chartEmbedding_app_dehom`: on `D₊(x_j)` it sends the dehomogenization of `P ∈ R[x]` to
  `chartRingHom j P` (scalars by `chartEmbedding_app_algebraMap`, coordinates `x_k / x_j` by
  `chartEmbedding_app_ratio`);
* `chartEmbedding_isClosedImmersion`: it is a closed immersion (the charts are affine and
  `chartRingHom j` is surjective);
* `chartEmbedding_J`: its saturated ideal `ClosedImmCech.J` is `chartIdeal`;
* `chartIdeal_highTwist_projective_of_flatSections`: the U9 projectivity body from flat twist
  sections on `Z_U` (`chartIdeal_highTwist_projective_of_chartEmbedding` at `chartEmbedding`);
* `chartEmbedding_flatSections`: for a flat family those sections are flat (`chartBaseMap_flat`
  and `invertibleTwist_flatSections`), so `chartIdeal_highTwist_projective_of_flat` gives the U9
  projectivity body from flatness of `Z → H` alone.
Not claimed: the relative form along `t : T ⟶ H` (gap G2 of the U9 note), which the body
`chartIdeal_highTwist_baseChange_injective_aux` still needs.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
  Opposite
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (J testAt)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

section Generic

/-- The inverse of `Γ(W, ⊤) ≅ Γ(X, W)` is the section map of the inclusion `W ⟶ X`. -/
theorem chartEmbedding_topIso_inv_eq {X : Scheme.{0}} (W : X.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (by rw [Scheme.Opens.ι_preimage_self]) := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
  exact congrArg (fun φ => X.presheaf.map φ) (Subsingleton.elim _ _)

/-- On a standard chart, the scalars of `R[x₀..xₙ]_(x_i)` are the pullbacks of the global
functions of `Spec R` along the structure morphism. -/
theorem projSpace_awayToSection_fromZero (R : Type) [CommRing R] (n : ℕ) (i : Fin (n + 1))
    (r : R) :
    (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)).hom
        ((HomogeneousLocalization.fromZeroRingHom _ _) (ProjSpace.grad0Equiv R n r)) =
      (ProjSpace.π R n).appLE ⊤ (ProjSpace.standardOpen R n i) le_top
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  have h := AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.canonicalAlg_eq
    (A := R) (n := n)
    (𝟙 (Proj (homogeneousSubmodule (Fin (n + 1)) R))) {i}
    (Finset.singleton_nonempty i) r
  have hp : (∏ j ∈ ({i} : Finset (Fin (n + 1))), (MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) R)) = MvPolynomial.X i := by simp
  rw [hp] at h
  simp only [Scheme.Hom.id_app] at h
  exact h.trans rfl

/-- Dehomogenization at `x_j`: the ring map `R[x₀..xₙ] → R[x₀..xₙ]_(x_j)` (degree zero) sending
`x_k` to `x_k / x_j`. -/
def projSpaceDehom (R : Type) [CommRing R] (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →+* Away (homogeneousSubmodule (Fin (n + 1)) R) (X j) :=
  eval₂Hom (algebraMap R _) (ProjSpace.ratio R n j)

/-- On a form of degree `d`, dehomogenization at `x_j` is `m / x_j ^ d`. -/
theorem projSpaceDehom_of_mem (R : Type) [CommRing R] (n : ℕ) (j : Fin (n + 1)) (d : ℕ)
    (m : MvPolynomial (Fin (n + 1)) R) (hm : m ∈ homogeneousSubmodule (Fin (n + 1)) R (d • 1)) :
    projSpaceDehom R n j m =
      Away.mk (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n j) d m hm := by
  classical
  have hm' : m.IsHomogeneous d := (mem_homogeneousSubmodule d m).mp (by simpa using hm)
  have hdeg : ∀ e ∈ m.support, (e : Fin (n + 1) →₀ ℕ).degree = d := fun e he => by
    rw [Finsupp.degree_eq_weight_one]; exact hm' (MvPolynomial.mem_support_iff.mp he)
  have hsum : Away.mk (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n j) d m hm
      = ∑ e ∈ m.support.attach,
          Away.mk (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n j) d
            (monomial e.1 (m.coeff e.1))
            ((mem_homogeneousSubmodule _ _).mpr
              (isHomogeneous_monomial _
                (by simp only [smul_eq_mul, mul_one]; exact hdeg e.1 e.2))) := by
    apply HomogeneousLocalization.val_injective
    have hval : (HomogeneousLocalization.val :
        Away (homogeneousSubmodule (Fin (n + 1)) R) (X j) → Localization.Away (X j))
        = (algebraMap (Away (homogeneousSubmodule (Fin (n + 1)) R) (X j))
            (Localization.Away (X j))) := rfl
    rw [hval, map_sum]
    simp only [← hval, Away.val_mk]
    rw [Finset.sum_attach m.support
      (fun e => Localization.mk (monomial e (m.coeff e))
        (⟨(X j) ^ d, ⟨d, rfl⟩⟩ :
          Submonoid.powers (X j : MvPolynomial (Fin (n + 1)) R))),
      ← Localization.mk_sum]
    congr 1
    exact MvPolynomial.as_sum m
  have hdehom : projSpaceDehom R n j m =
      ∑ e ∈ m.support, projSpaceDehom R n j (monomial e (m.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum m]
    rw [map_sum]
  rw [hsum, hdehom,
    ← Finset.sum_attach m.support (fun e => projSpaceDehom R n j (monomial e (m.coeff e)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ProjSpace.awayMk_monomial R n j d e.1 (hdeg e.1 e.2) (m.coeff e.1)]
  simp only [projSpaceDehom, coe_eval₂Hom, eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

end Generic

section Embedding

variable {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p] (h : H ⟶ S)
  (Z : (pullback p h).IdealSheafData) (U : H.affineOpens)

/-- The part `Z_U` of the family over the affine open `U`. -/
abbrev chartFamilyOpen : Z.subscheme.Opens :=
  (Z.subschemeι ≫ pullback.snd p h) ⁻¹ᵁ U.1

/-- The map `Z_U → U → Spec Γ(H, U)`. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.2,
Prop. 2.3(c) and Ex. II.2.4 (morphisms to an affine scheme are ring maps on global sections)
(citation not checked against the text). -/
def chartBaseMap : (chartFamilyOpen p h Z U).toScheme ⟶ Spec (CommRingCat.of Γ(H, U)) :=
  (chartFamilyOpen p h Z U).toSpecΓ ≫
    Spec.map ((Z.subschemeι ≫ pullback.snd p h).app U.1 : CommRingCat.of Γ(H, U) ⟶ _)

/-- The chart embedding `Z_U → Proj Γ(H, U)[x₀..x_N]`: the morphism with components
`Z_U → Spec Γ(H, U)` and `Z_U → Z → Proj ℤ[x₀..x_N]` (`chartProjMap`), through
`Proj Γ(H, U)[x] = Spec Γ(H, U) ×_ℤ Proj ℤ[x]`. Source: Hartshorne, Algebraic Geometry, GTM 52
(1977), §II.7 (`ℙⁿ_Y = ℙⁿ_ℤ ×_ℤ Y`) (citation not checked against the text); Grothendieck, EGA II,
Publ. Math. IHÉS 8 (1961), Prop. 2.8.10 (citation not checked against the text). -/
def chartEmbedding : (chartFamilyOpen p h Z U).toScheme ⟶
    Proj (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) :=
  (ProjSpace.integerProjectiveSpace_isPullback Γ(H, U)
      (chartPresentation p).ambientDimension).lift
    (chartBaseMap p h Z U) ((chartFamilyOpen p h Z U).ι ≫ chartProjMap p h Z)
    (terminal.hom_ext _ _)

theorem chartEmbedding_π :
    chartEmbedding p h Z U ≫ ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension =
      chartBaseMap p h Z U :=
  IsPullback.lift_fst _ _ _ _

theorem chartEmbedding_map :
    chartEmbedding p h Z U ≫ @ProjSpace.map (ULift.{0} ℤ) _ Γ(H, U) _
        (ProjSpace.integerCoefficientAlgebra Γ(H, U)) (chartPresentation p).ambientDimension =
      (chartFamilyOpen p h Z U).ι ≫ chartProjMap p h Z :=
  IsPullback.lift_snd _ _ _ _

/-- The chart embedding pulls `D₊(x_j)` back to the preimage of `D₊(x_j) ⊂ Proj ℤ[x]`. -/
theorem chartEmbedding_preimage_basicOpen_int
    (j : Fin ((chartPresentation p).ambientDimension + 1)) :
    chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j) =
      ((chartFamilyOpen p h Z U).ι ≫ chartProjMap p h Z) ⁻¹ᵁ Proj.basicOpen
        (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension) (X j) := by
  letI := ProjSpace.integerCoefficientAlgebra Γ(H, U)
  rw [← ProjSpace.map_preimage_coordinate (ULift.{0} ℤ) Γ(H, U)
      (chartPresentation p).ambientDimension j, ← Scheme.Hom.comp_preimage, chartEmbedding_map]

/-- The chart embedding pulls `D₊(x_j)` back to the chart `W j = Z_U ∩ D₊(x_j)`. -/
theorem chartEmbedding_preimage_basicOpen (j : Fin ((chartPresentation p).ambientDimension + 1)) :
    chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j) =
      (chartFamilyOpen p h Z U).ι ⁻¹ᵁ chartOpen p h Z U j := by
  rw [chartEmbedding_preimage_basicOpen_int, chartOpen, Scheme.Hom.preimage_inf,
    Scheme.Opens.ι_preimage_self, top_inf_eq, Scheme.Hom.comp_preimage]

/-- Restricting sections from the chart `W j ⊂ Z` to its preimage in `Z_U` is bijective. -/
theorem chartEmbedding_restrict_bijective (j : Fin ((chartPresentation p).ambientDimension + 1)) :
    Function.Bijective ((chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j)
      (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
      (chartEmbedding_preimage_basicOpen p h Z U j).le).hom := by
  have heq : (chartFamilyOpen p h Z U).ι ''ᵁ (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j)) =
      chartOpen p h Z U j := by
    rw [chartEmbedding_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr inf_le_left
  have hiso : IsIso (homOfLE (le_of_eq heq)) :=
    ⟨⟨homOfLE (ge_of_eq heq), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  rw [Scheme.Opens.ι_appLE]
  exact ConcreteCategory.bijective_of_isIso (Z.subscheme.presheaf.map (homOfLE (le_of_eq heq)).op)

/-- `Z_U → Spec Γ(H, U)` on global functions is the restriction from `U`. -/
theorem chartBaseMap_appLE (V : (chartFamilyOpen p h Z U).toScheme.Opens) (r : Γ(H, U)) :
    ((chartBaseMap p h Z U).appLE ⊤ V le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(H, U))).inv.hom r) =
      ((chartFamilyOpen p h Z U).toScheme.presheaf.map (homOfLE le_top).op).hom
        ((chartFamilyOpen p h Z U).topIso.inv.hom
          (((Z.subschemeι ≫ pullback.snd p h).app U.1).hom r)) := by
  have key : (Scheme.ΓSpecIso (CommRingCat.of Γ(H, U))).inv ≫ (chartBaseMap p h Z U).appTop =
      ((Z.subschemeι ≫ pullback.snd p h).app U.1 : CommRingCat.of Γ(H, U) ⟶ _) ≫
        (chartFamilyOpen p h Z U).topIso.inv := by
    rw [chartBaseMap, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Scheme.Opens.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  have key' := congrArg (fun φ => φ.hom r) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at key'
  change ((chartBaseMap p h Z U).appTop ≫
      (chartFamilyOpen p h Z U).toScheme.presheaf.map (homOfLE le_top).op).hom _ = _
  rw [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg _ key'

set_option maxHeartbeats 400000 in
/-- On `D₊(x_j)`, the chart embedding sends the scalar `r` to `chartRingHom j (C r)`. -/
theorem chartEmbedding_app_algebraMap (j : Fin ((chartPresentation p).ambientDimension + 1))
    (r : Γ(H, U)) :
    ((chartEmbedding p h Z U).app (Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
          (X j))).hom
        ((Proj.awayToSection
          (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
            (X j)).hom (algebraMap Γ(H, U) _ r)) =
      ((chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
          (chartEmbedding_preimage_basicOpen p h Z U j).le).hom
        (chartRingHom p h Z U j (C r)) := by
  have h1 := projSpace_awayToSection_fromZero Γ(H, U) (chartPresentation p).ambientDimension j r
  have h2 : algebraMap Γ(H, U) (Away
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j)) r =
      (HomogeneousLocalization.fromZeroRingHom _ _)
        (ProjSpace.grad0Equiv Γ(H, U) (chartPresentation p).ambientDimension r) := rfl
  have hc := Scheme.Hom.appLE_comp_appLE (chartEmbedding p h Z U)
    (ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension) ⊤
    (Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
    (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
    le_top le_rfl
  rw [h2, h1, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE]
  erw [hc]
  rw [appLE_congr_of_eq (chartEmbedding_π p h Z U) ⊤ _ _ le_top]
  erw [chartBaseMap_appLE]
  have e : chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j) ≤
      (chartFamilyOpen p h Z U).ι ⁻¹ᵁ chartFamilyOpen p h Z U := by
    rw [Scheme.Opens.ι_preimage_self]; exact le_top
  have hL : (chartFamilyOpen p h Z U).topIso.inv ≫
      (chartFamilyOpen p h Z U).toScheme.presheaf.map (homOfLE le_top).op =
      (chartFamilyOpen p h Z U).ι.appLE (chartFamilyOpen p h Z U) _ e := by
    rw [chartEmbedding_topIso_inv_eq, Scheme.Hom.appLE_map]
  have hR : Z.subscheme.presheaf.map (homOfLE (inf_le_left :
        chartOpen p h Z U j ≤ chartFamilyOpen p h Z U)).op ≫
      (chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
        (chartEmbedding_preimage_basicOpen p h Z U j).le =
      (chartFamilyOpen p h Z U).ι.appLE (chartFamilyOpen p h Z U) _ e := by
    exact Scheme.Hom.map_appLE _ _ _
  rw [show chartRingHom p h Z U j (C r) = _ from
    RingHom.congr_fun (chartRingHom_comp_C p h Z U j inf_le_left) r, RingHom.comp_apply]
  change ((chartFamilyOpen p h Z U).topIso.inv ≫
      (chartFamilyOpen p h Z U).toScheme.presheaf.map (homOfLE le_top).op).hom _ = _
  rw [hL, ← hR]
  rfl

/-- On `D₊(x_j)`, the chart embedding sends the coordinate `x_k / x_j` to
`chartRingHom j (X k)`. -/
theorem chartEmbedding_app_ratio (j k : Fin ((chartPresentation p).ambientDimension + 1)) :
    ((chartEmbedding p h Z U).app (Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
          (X j))).hom
        ((Proj.awayToSection
          (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
            (X j)).hom (ProjSpace.ratio Γ(H, U) (chartPresentation p).ambientDimension j k)) =
      ((chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
          (chartEmbedding_preimage_basicOpen p h Z U j).le).hom
        (chartRingHom p h Z U j (X k)) := by
  letI := ProjSpace.integerCoefficientAlgebra Γ(H, U)
  have h1 := ProjectiveGradedSectionMapProofs.map_appLE_homogeneousRatioSection (ULift.{0} ℤ)
    Γ(H, U) (chartPresentation p).ambientDimension 1
    ⟨X k, ProjSpace.X_mem_one _ (chartPresentation p).ambientDimension k⟩ j
  have h2 : ∀ (q : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
      (hq : q = X k)
      (hq1 : q ∈ homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1))
        Γ(H, U) 1),
      ProjSpace.homogeneousRatioSection Γ(H, U) (chartPresentation p).ambientDimension 1
          ⟨q, hq1⟩ j =
        (Proj.awayToSection
          (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
            (X j)).hom (ProjSpace.ratio Γ(H, U) (chartPresentation p).ambientDimension j k) := by
    rintro q rfl hq1
    rfl
  have hc := Scheme.Hom.appLE_comp_appLE (chartEmbedding p h Z U)
    (@ProjSpace.map (ULift.{0} ℤ) _ Γ(H, U) _
        (ProjSpace.integerCoefficientAlgebra Γ(H, U)) (chartPresentation p).ambientDimension)
    (ProjSpace.standardOpen (ULift.{0} ℤ) (chartPresentation p).ambientDimension j)
    (Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
    (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
    (ProjectiveGradedSectionMapProofs.map_standardOpen_le (ULift.{0} ℤ) Γ(H, U)
      (chartPresentation p).ambientDimension j) le_rfl
  rw [← h2 _ (ProjSpace.mvMapGraded_X (ULift.{0} ℤ) Γ(H, U) _ k)
      ((ProjSpace.mvMapGraded (ULift.{0} ℤ) Γ(H, U) (chartPresentation p).ambientDimension).map_mem
        (ProjSpace.X_mem_one (ULift.{0} ℤ) (chartPresentation p).ambientDimension k)), ← h1, ← CommRingCat.comp_apply,
    Scheme.Hom.app_eq_appLE]
  erw [hc]
  rw [appLE_congr_of_eq (chartEmbedding_map p h Z U) _ _ _
      (chartEmbedding_preimage_basicOpen_int p h Z U j).le,
    Scheme.Hom.comp_appLE]
  have hR : Z.subscheme.presheaf.map (homOfLE (inf_le_right :
        chartOpen p h Z U j ≤ chartProjMap p h Z ⁻¹ᵁ Proj.basicOpen
          (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension)
            (X j))).op ≫
      (chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
        (chartEmbedding_preimage_basicOpen p h Z U j).le =
      (chartFamilyOpen p h Z U).ι.appLE (chartProjMap p h Z ⁻¹ᵁ Proj.basicOpen
          (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension) (X j)) _
        ((chartEmbedding_preimage_basicOpen_int p h Z U j).trans
          (Scheme.Hom.comp_preimage _ _ _)).le := by
    exact Scheme.Hom.map_appLE _ _ _
  rw [show chartRingHom p h Z U j (X k) = chartCoordinate p h Z U j k from
    MvPolynomial.eval₂Hom_X' _ _ k, chartCoordinate, ← hR]
  rfl

/-- On `D₊(x_j)`, the chart embedding sends the dehomogenization of `P` to `chartRingHom j P`. -/
theorem chartEmbedding_app_dehom (j : Fin ((chartPresentation p).ambientDimension + 1))
    (P : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) :
    ((chartEmbedding p h Z U).app (Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
          (X j))).hom
        ((Proj.awayToSection
          (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
            (X j)).hom (projSpaceDehom Γ(H, U) (chartPresentation p).ambientDimension j P)) =
      ((chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
          (chartEmbedding_preimage_basicOpen p h Z U j).le).hom
        (chartRingHom p h Z U j P) := by
  have hext := MvPolynomial.ringHom_ext
    (f := (((chartEmbedding p h Z U).app _).hom.comp (Proj.awayToSection _ (X j)).hom).comp
      (projSpaceDehom Γ(H, U) (chartPresentation p).ambientDimension j))
    (g := ((chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
          (chartEmbedding_preimage_basicOpen p h Z U j).le).hom.comp (chartRingHom p h Z U j))
    (fun r => by
      simp only [RingHom.comp_apply, projSpaceDehom, coe_eval₂Hom, eval₂_C]
      exact chartEmbedding_app_algebraMap p h Z U j r)
    (fun k => by
      simp only [RingHom.comp_apply, projSpaceDehom, coe_eval₂Hom, eval₂_X]
      exact chartEmbedding_app_ratio p h Z U j k)
  exact congrArg (fun φ => φ P) hext

/-- The preimage of `D₊(x_j)` under the chart embedding is affine. -/
theorem chartEmbedding_preimage_isAffineOpen (j : Fin ((chartPresentation p).ambientDimension + 1)) :
    IsAffineOpen (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j)) := by
  rw [chartEmbedding_preimage_basicOpen]
  refine ((chartFamilyOpen p h Z U).ι.isAffineOpen_iff_of_isOpenImmersion).mp ?_
  have hle : chartOpen p h Z U j ≤ chartFamilyOpen p h Z U := inf_le_left
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr hle]
  exact chartOpen_isAffineOpen p h Z U j

/-- Over `D₊(x_j)`, the chart embedding is onto on sections. -/
theorem chartEmbedding_appLE_surjective (j : Fin ((chartPresentation p).ambientDimension + 1)) :
    Function.Surjective ((chartEmbedding p h Z U).appLE (Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
      (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
      le_rfl).hom := by
  intro y
  obtain ⟨x, rfl⟩ := (chartEmbedding_restrict_bijective p h Z U j).2 y
  obtain ⟨P, rfl⟩ := chartRingHom_surjective p h Z U j x
  refine ⟨(Proj.awayToSection _ (X j)).hom
    (projSpaceDehom Γ(H, U) (chartPresentation p).ambientDimension j P), ?_⟩
  rw [Scheme.Hom.appLE_eq_app]
  exact chartEmbedding_app_dehom p h Z U j P

set_option maxHeartbeats 400000 in
/-- The restriction of the chart embedding over `D₊(x_j)` is onto on global sections. -/
theorem chartEmbedding_restrict_appTop_surjective
    (j : Fin ((chartPresentation p).ambientDimension + 1)) :
    Function.Surjective (chartEmbedding p h Z U ∣_ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
        (X j)).appTop.hom := by
  have htop := topIso_appTop_topIso (chartEmbedding p h Z U) _ _ _
    (morphismRestrict_ι (chartEmbedding p h Z U) (Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j)))
    le_rfl
  intro y
  obtain ⟨x, hx⟩ := chartEmbedding_appLE_surjective p h Z U j
    ((chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
        (X j)).topIso.hom.hom y)
  refine ⟨(Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
        (X j)).topIso.inv.hom x, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
        (X j)).topIso.hom).1
  have hxe := congrArg (fun φ => φ.hom x) htop
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hxe
  exact hxe.trans hx

/-- The chart embedding is a closed immersion: over each `D₊(x_j)` its source is the affine chart
`W j` and its map on sections is onto, since `chartRingHom j` is.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ex. II.3.11(b) and §II.5, Cor. 5.10
(closed immersions into affine schemes are surjections on sections; closedness is local on the
target) (citation not checked against the text). -/
theorem chartEmbedding_isClosedImmersion : IsClosedImmersion (chartEmbedding p h Z U) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun j => Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) (X j))
    (Proj.iSup_basicOpen_eq_top _ _
      (ProjSpace.irrelevant_le_span_X Γ(H, U) (chartPresentation p).ambientDimension))
    fun j => ?_
  haveI : IsAffine (chartEmbedding p h Z U ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
        (X j)).toScheme := chartEmbedding_preimage_isAffineOpen p h Z U j
  haveI : IsAffine (Proj.basicOpen
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
        (X j)).toScheme :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one _ _ j) one_pos
  exact IsClosedImmersion.of_surjective_of_isAffine _
    (chartEmbedding_restrict_appTop_surjective p h Z U j)

instance : IsClosedImmersion (chartEmbedding p h Z U) :=
  chartEmbedding_isClosedImmersion p h Z U

/-- The chart test of a degree-`d` form along the chart embedding is its chart restriction. -/
theorem chartEmbedding_testAt (d : ℕ) (j : Fin ((chartPresentation p).ambientDimension + 1))
    (m : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) d) :
    testAt (chartEmbedding p h Z U) d j m =
      ((chartFamilyOpen p h Z U).ι.appLE (chartOpen p h Z U j) _
          (chartEmbedding_preimage_basicOpen p h Z U j).le).hom
        (chartRingHom p h Z U j m.1) := by
  refine Eq.trans ?_ (chartEmbedding_app_dehom p h Z U j m.1)
  rw [projSpaceDehom_of_mem _ _ j d m.1
    (by simpa only [smul_eq_mul, mul_one] using m.2)]
  rfl

/-- The saturated ideal of the chart embedding is `chartIdeal`. Source: Hartshorne, Algebraic
Geometry, GTM 52 (1977), §II.5, Cor. 5.16 and Ex. 5.10 (the saturated homogeneous ideal of a closed
subscheme of `ℙⁿ_A`) (citation not checked against the text). -/
theorem chartEmbedding_J :
    J (chartEmbedding p h Z U) = (chartIdeal p h Z U).restrictScalars Γ(H, U) := by
  apply le_antisymm
  · refine iSup_le fun d => ?_
    rintro _ ⟨m, hm, rfl⟩
    show (m : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) ∈
      chartIdeal p h Z U
    refine Ideal.subset_span ⟨⟨d, m.2⟩, fun i => ?_⟩
    have hmi : testAt (chartEmbedding p h Z U) d i m = 0 := hm i
    rw [chartEmbedding_testAt] at hmi
    exact (chartEmbedding_restrict_bijective p h Z U i).1 (hmi.trans (map_zero _).symm)
  · intro x hx
    have key : ∀ y : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U),
        y ∈ chartIdeal p h Z U → y ∈ J (chartEmbedding p h Z U) := by
      intro y hy
      classical
      rw [← DirectSum.sum_support_decompose
        (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) y]
      refine Submodule.sum_mem _ fun d _ => ?_
      refine (GradedTwistSectionsProofs.mem_J_iff (chartEmbedding p h Z U) d
        (DirectSum.decompose _ y d)).mpr fun i => ?_
      rw [chartEmbedding_testAt, chartRingHom_of_mem_chartIdeal p h Z U i _
        ((chartIdeal_isHomogeneous p h Z U) d hy), map_zero]
    exact key x hx

/-- The U9 projectivity body from flat twist sections on `Z_U`: G1 supplies the closed immersion
`chartEmbedding` and `J = chartIdeal` for `chartIdeal_highTwist_projective_of_chartEmbedding`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ex. II.5.9, Thm. III.5.2 and Thm. III.9.9
(citation not checked against the text); Mumford, Lectures on Curves on an Algebraic Surface, Annals
of Math. Studies 59 (1966), Lecture 7 (citation not checked against the text). -/
theorem chartIdeal_highTwist_projective_of_flatSections [IsLocallyNoetherian H]
    (hflat : ∀ d (V : (chartFamilyOpen p h Z U).toScheme.Opens), IsAffineOpen V →
      Module.Flat Γ(H, U) (Scheme.Modules.sectionModuleOverBase
        (chartEmbedding p h Z U ≫ ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension)
        (QuotientTwistComparison.restrictedTwist (chartEmbedding p h Z U) d) V)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Module.Projective Γ(H, U)
        (twistQuotient Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)) :=
  chartIdeal_highTwist_projective_of_chartEmbedding p h Z U (chartEmbedding p h Z U)
    (chartEmbedding_J p h Z U) hflat

/-- The base map `Z_U → Spec Γ(H, U)` is the restriction of `Z → H` over `U` followed by
`U ≅ Spec Γ(H, U)`. -/
theorem chartBaseMap_eq :
    chartBaseMap p h Z U = (Z.subschemeι ≫ pullback.snd p h) ∣_ U.1 ≫ U.1.toSpecΓ :=
  Scheme.Opens.toSpecΓ_naturality _ _

/-- For a flat family `Z → H`, the base map `Z_U → Spec Γ(H, U)` is flat. -/
theorem chartBaseMap_flat (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) :
    Flat (chartBaseMap p h Z U) := by
  rw [chartBaseMap_eq]
  haveI : Flat ((Z.subschemeι ≫ pullback.snd p h) ∣_ U.1) := by
    haveI := hflat
    infer_instance
  haveI : IsIso U.1.toSpecΓ := by
    rw [← IsAffineOpen.isoSpec_hom U.2]
    infer_instance
  infer_instance

/-- For a flat family `Z → H`, the twists `O(d)` pulled back along the chart embedding have
`Γ(H, U)`-flat sections on every affine open of `Z_U`. Source: Hartshorne, Algebraic Geometry, GTM
52 (1977), II.5.7 and II.6 (citation not checked against the text), through
`invertibleTwist_flatSections`. -/
theorem chartEmbedding_flatSections (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) (d : ℕ)
    (V : (chartFamilyOpen p h Z U).toScheme.Opens) (hV : IsAffineOpen V) :
    Module.Flat Γ(H, U) (Scheme.Modules.sectionModuleOverBase
      (chartEmbedding p h Z U ≫ ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension)
      (QuotientTwistComparison.restrictedTwist (chartEmbedding p h Z U) d) V) := by
  haveI : Flat (chartEmbedding p h Z U ≫
      ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension) := by
    rw [chartEmbedding_π]
    exact chartBaseMap_flat p h Z U hflat
  have hi : Flat (𝟙 (chartFamilyOpen p h Z U).toScheme ≫ (chartEmbedding p h Z U ≫
      ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension)) := by
    rw [Category.id_comp]
    infer_instance
  exact (invertibleTwist_flatSections
    (chartEmbedding p h Z U ≫ ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension)
    (chartEmbedding p h Z U)
    (ProjSpace.isInvertible_twistingSheaf Γ(H, U) (chartPresentation p).ambientDimension) d
    (𝟙 _) hi).1.2.2 V hV

/-- The U9 projectivity body for a flat family: `(Γ(H, U)[x]/chartIdeal)_m` is projective over
`Γ(H, U)` from some twist on. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ex. II.5.9,
Thm. III.5.2 and Thm. III.12.11(b) (citation not checked against the text); Mumford, Abelian
Varieties, 2nd ed. (1974), §5, Cor. 2 (citation not checked against the text). -/
theorem chartIdeal_highTwist_projective_of_flat [IsLocallyNoetherian H]
    (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Module.Projective Γ(H, U)
        (twistQuotient Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)) :=
  chartIdeal_highTwist_projective_of_flatSections p h Z U
    (chartEmbedding_flatSections p h Z U hflat)

end Embedding

#print axioms projSpace_awayToSection_fromZero
#print axioms projSpaceDehom_of_mem
#print axioms chartEmbedding_preimage_basicOpen
#print axioms chartEmbedding_restrict_bijective
#print axioms chartEmbedding_app_algebraMap
#print axioms chartEmbedding_app_ratio
#print axioms chartEmbedding_app_dehom
#print axioms chartEmbedding_preimage_isAffineOpen
#print axioms chartEmbedding_appLE_surjective
#print axioms chartEmbedding_restrict_appTop_surjective
#print axioms chartEmbedding_isClosedImmersion
#print axioms chartEmbedding_testAt
#print axioms chartEmbedding_J
#print axioms chartIdeal_highTwist_projective_of_flatSections
#print axioms chartBaseMap_flat
#print axioms chartEmbedding_flatSections
#print axioms chartIdeal_highTwist_projective_of_flat

end HodgeLean.Foundations.Library.Hilbert
