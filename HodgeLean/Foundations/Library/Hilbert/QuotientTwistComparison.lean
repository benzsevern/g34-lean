module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparisonProofs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
public import HodgeLean.Foundations.Library.BaseChange.PushforwardSections
public import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechShiftedFractions
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.FrameSectionEquivalence
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible

/-! # Quotient twist comparison on projective space

The implication from the chart and ordered Čech comparison targets identifies the
degree-d shifted quotient Čech H⁰ with global sections of the pulled-back tensor
power of the twisting sheaf. The degree parameter ranges over the nonnegative
tensor powers. The eventual comparison with the unlocalized degree component and
uniformity of its threshold are further steps.
 -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (Dι moduleΓ quotSecEquiv quotSecEquiv_face)

namespace HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}

local notation "P" => Proj (homogeneousSubmodule (Fin (n + 1)) R)
local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) R

/-- The actual quotient section is independent of the inverted coordinate
used to express it in a local frame.
Source: Stacks Project, Lemma 31.32.1, local trivializations of the twist
(checked against source). -/
theorem chartEquivAt_independent
    {ι : Z ⟶ P} [IsClosedImmersion ι] (d : ℕ)
    {s : Finset (Fin (n + 1))} {j k : Fin (n + 1)} (hj : j ∈ s) (hk : k ∈ s)
    (z : ProjSpaceCech.GradedModule.sec ((Dι ι).shift (d : ℤ)) s) :
    chartEquivAt ι d hj z = chartEquivAt ι d hk z :=
  chartEquivAt_independent_aux d hj hk z

example {ι : Z ⟶ P} [IsClosedImmersion ι]
    {s : Finset (Fin (n + 1))} {j k : Fin (n + 1)} (hj : j ∈ s) (hk : k ∈ s)
    (z : ProjSpaceCech.GradedModule.sec ((Dι ι).shift (1 : ℤ)) s) :
    chartEquivAt ι 1 hj z = chartEquivAt ι 1 hk z :=
  chartEquivAt_independent 1 hj hk z

/-- When the same coordinate is inverted on both opens, the quotient
fraction map agrees with sheaf restriction.
Source: Stacks Project, Lemma 31.32.1 and Section 30.2 (checked against source). -/
theorem chartEquivAt_face (ι : Z ⟶ P) [IsClosedImmersion ι] (d : ℕ)
    {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) {j : Fin (n + 1)} (hj : j ∈ s)
    (z : ProjSpaceCech.GradedModule.sec ((Dι ι).shift (d : ℤ)) s) :
    chartEquivAt ι d (hst hj) (ProjSpaceCech.GradedModule.secIncl _ hst z) =
      sectionRestrictionOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d)
        (chart_le ι hst) (chartEquivAt ι d hj z) :=
  chartEquivAt_face_aux ι d hst hj z

example (ι : Z ⟶ P) [IsClosedImmersion ι]
    {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) {j : Fin (n + 1)} (hj : j ∈ s) :
    chartEquivAt ι 1 (hst hj) (ProjSpaceCech.GradedModule.secIncl _ hst 0) =
      sectionRestrictionOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι 1)
        (chart_le ι hst) (chartEquivAt ι 1 hj 0) :=
  chartEquivAt_face ι 1 hst hj 0

/-- Localized quotient sections identify with actual twisted sections, with all face maps.
Source: Stacks Project, Lemma 27.13.7, Lemma 31.32.1 and Section 30.2
(checked against source). -/
theorem chartComparison
    {ι : Z ⟶ P} [IsClosedImmersion ι] (d : ℕ) :
    Nonempty (ChartComparison ι d) :=
  chartComparison_aux d

example : Nonempty (ChartComparison (𝟙 (Proj (homogeneousSubmodule (Fin 2) ℤ))) 1) :=
  chartComparison 1

/-- A face-compatible chart comparison induces the ordered degree-zero comparison.
Source: Stacks Project, Section 30.2, the Čech complex on standard opens
(checked against source). -/
theorem orderedH0
    {ι : Z ⟶ P} [IsClosedImmersion ι] {d : ℕ} (e : ChartComparison ι d) :
    Nonempty (ProjSpaceCech.GradedModule.H ((Dι ι).shift (d : ℤ)) 0 ≃ₗ[R]
      (toOModulePresheaf (ι ≫ ProjSpace.π R n) (restrictedTwist ι d)).H0 (ProjSpace.stdCoverPullback ι)) :=
  orderedH0_aux e

example {ι : Z ⟶ P} [IsClosedImmersion ι] (e : ChartComparison ι 1) :
    Nonempty (ProjSpaceCech.GradedModule.H ((Dι ι).shift (1 : ℤ)) 0 ≃ₗ[R]
      (toOModulePresheaf (ι ≫ ProjSpace.π R n) (restrictedTwist ι 1)).H0 (ProjSpace.stdCoverPullback ι)) :=
  orderedH0 e

/-- Global sections of the restricted twist are the shifted quotient's Čech H⁰.
Source: Stacks Project, Lemma 27.13.7 and Section 30.2, with sheaf gluing in degree zero
(checked against source). -/
theorem globalSections {ι : Z ⟶ P} [IsClosedImmersion ι] (d : ℕ) :
    Nonempty (ProjSpaceCech.GradedModule.H ((Dι ι).shift (d : ℤ)) 0 ≃ₗ[R]
      sectionModuleOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d) ⊤) :=
  (chartComparison (ι := ι) d).elim fun e => (orderedH0 e).map fun h =>
    h.trans (globalSectionsEquivOrderedH0 _ _ _).symm

example {ι : Z ⟶ P} [IsClosedImmersion ι] :
    Nonempty (ProjSpaceCech.GradedModule.H ((Dι ι).shift (2 : ℤ)) 0 ≃ₗ[R]
      sectionModuleOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι 2) ⊤) :=
  globalSections 2

example {m : ℕ} (J : (degreeProjectiveSpace m).left.IdealSheafData) (d : ℕ) :
    Nonempty (ProjSpaceCech.GradedModule.H ((Dι J.subschemeι).shift (d : ℤ)) 0 ≃ₗ[ℂ]
      sectionModuleOverBase (J.subschemeι ≫ (degreeProjectiveSpace m).hom)
        ((Scheme.Modules.pullback J.subschemeι).obj (projectiveDegreeTwist m d)) ⊤) :=
  globalSections (ι := J.subschemeι) d

private theorem finrank_overSpec (M : (Spec (.of R)).Modules) :
    Module.finrank R (sectionModuleOverBase (𝟙 (Spec (.of R))) M ⊤) =
      Module.finrank Γ(Spec (.of R), ⊤) Γ(M, ⊤) := by
  let e := Scheme.ΓSpecIso (.of R)
  let j : sectionModuleOverBase (𝟙 (Spec (.of R))) M ⊤ ≃+ Γ(M, ⊤) :=
    AddEquiv.refl _
  have h : ∀ (r : Γ(Spec (.of R), ⊤)) (x : Γ(M, ⊤)),
      j.symm (r • x) = e.hom r • j.symm x := by
    intro r x
    change r • x = ((𝟙 (Spec (.of R)) : Spec (.of R) ⟶ Spec (.of R)).constToPresheaf.app
      (op ⊤)).hom (e.hom r) • x
    have hconst : (𝟙 (Spec (.of R)) : Spec (.of R) ⟶ Spec (.of R)).constToPresheaf.app
        (op ⊤) = e.inv := by
      simp [Scheme.Hom.constToPresheaf, Scheme.Hom.appLE, e]
    rw [hconst]
    exact congrArg (· • x) (ConcreteCategory.congr_hom e.hom_inv_id r).symm
  exact (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv _ j.symm
    e.commRingCatIsoToRingEquiv.bijective h)).symm

private def pushforwardTopEquiv {X Y : Scheme.{u}} (g : X ⟶ Y)
    (f : Y ⟶ Spec (.of R)) (M : X.Modules) :
    sectionModuleOverBase f ((pushforward g).obj M) ⊤ ≃ₗ[R]
      sectionModuleOverBase (g ≫ f) M ⊤ :=
  (pushforwardSectionsEquiv g f M ⊤).trans
    ((toOModulePresheaf (g ≫ f) M).resEq (Scheme.Hom.preimage_top g))

/-- The shifted quotient's Čech H⁰ has the rank of the twice-pushed-forward
restricted twist, with scalars in the section ring of the base.
Source: Stacks Project, Lemma 27.13.7 and Section 30.2 (checked against source). -/
theorem finrank_pushforward {m : ℕ} (J : (degreeProjectiveSpace m).left.IdealSheafData)
    (d : ℕ) :
    let p := (degreeProjectiveSpace m).hom
    let M := (Scheme.Modules.pullback J.subschemeι).obj (projectiveDegreeTwist m d)
    Module.finrank ℂ (ProjSpaceCech.GradedModule.H ((Dι J.subschemeι).shift (d : ℤ)) 0) =
      Module.finrank Γ(Spec ↧ℂ, ⊤) Γ((pushforward p).obj ((pushforward J.subschemeι).obj M), ⊤) := by
  dsimp only
  let p := (degreeProjectiveSpace m).hom
  let M := restrictedTwist J.subschemeι d
  obtain ⟨h⟩ := globalSections (ι := J.subschemeι) d
  let N := (pushforward p).obj ((pushforward J.subschemeι).obj M)
  let ep := pushforwardTopEquiv p (𝟙 (Spec (.of ℂ))) ((pushforward J.subschemeι).obj M)
  have hp : p ≫ 𝟙 (Spec (.of ℂ)) = p := Category.comp_id p
  rw [hp] at ep
  let ei := pushforwardTopEquiv J.subschemeι p M
  exact ((ep.trans ei).trans h.symm).finrank_eq.symm.trans (finrank_overSpec N)

example :
    Module.finrank ℂ (ProjSpaceCech.GradedModule.H
      ((Dι (⊥ : (degreeProjectiveSpace 1).left.IdealSheafData).subschemeι).shift (1 : ℤ)) 0) = 2 := by
  let J : (degreeProjectiveSpace 1).left.IdealSheafData := ⊥
  let p := (degreeProjectiveSpace 1).hom
  let N := projectiveDegreeTwist 1 1
  letI : IsIso J.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot J).mpr rfl
  haveI : IsIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app N) :=
    CechSchemeIsoTransport.isIso_pullbackUnit_of_iso (asIso J.subschemeι) N
  let e := (SheafOfModules.evaluation (Spec ↧ℂ).ringCatSheaf (op ⊤)).mapIso
    ((pushforward p).mapIso (asIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app N)))
  exact (finrank_pushforward J 1).trans
    (e.toLinearEquiv.finrank_eq.symm.trans (finrank_pushforwardProjectiveTwistSections ℂ 1 1))

example {ι : Z ⟶ P} [IsClosedImmersion ι] : Nonempty (ChartComparison ι 0) :=
  chartComparison 0

#check quotSecEquiv
#check quotSecEquiv_face

#print axioms chartEquivAt_independent
#print axioms chartEquivAt_face
#print axioms chartComparison
#print axioms orderedH0
#print axioms globalSections
#print axioms finrank_pushforward

end HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison
