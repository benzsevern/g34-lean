module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RR
public import HodgeLean.Ported.FLT.Definitions.Def_SheafOfModules_MonoidalV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_id_eq_finrank_sections
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_orderedAffineCover_card_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_locIsoOnBase_iff_nonempty_iso_of_field
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap
import all HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Polarisation_exists_comp_endKerIncl_eq_iff_isInStabilizer_tensor_pullback_of_rosatiCompatible_of_smooth

@[expose] public section

/-! # U2 (W2-A2), Riemann-Roch step: the Weil Riemann-Roch identity from the degree of a preimage

Reduction, with every body built, of the Weil Riemann-Roch identity
`WeilModuli.weilStructure_geomFibreH0Finrank_sq_eq_of_isAlgClosed` (`WeilModuliU2.lean`, the step (C1) of the h⁰
bound) to the degree of a preimage under an endomorphism `WeilModuli.finrank_preimage_eq_endDegree_mul`
(`WeilModuliU2RR.lean`), taken as the hypothesis `hpre` of `geomFibreH0Finrank_sq_eq_of_finrank_preimage`; with that
statement's built body, `geomFibreH0Finrank_sq_eq_of_isAlgClosed` is the identity itself (statement text of (C1)).

On a polarised abelian variety `X` over an algebraically closed field `k` with a Weil structure `w`, write
`𝓜 = 𝓛 ⊗ act(b)^*𝓛` and `α = act(1 + star b · b)`. The argument is FLT's proof of
`QMStructure.geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed`, with the kernel of `φ_𝓛` in place of
FLT's `2n`-torsion:
- `h⁰ = χ` for `𝓛` and `𝓜` (both are invertible and very ample; FLT's vanishing on abelian varieties), so
  `χ(𝓛) = d` and both Euler characteristics are positive;
- `K(𝓛)` and `K(𝓜)` are finite closed subschemes (FLT, from `χ ≠ 0`), and Riemann-Roch gives `χ² = rank K`
  for both (FLT's `eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0`);
- `K(𝓜) = α⁻¹(K(𝓛))` on points (`isInStabilizer_tensor_pullback_act_iff`: FLT's Mumford-bundle computation from
  Rosati compatibility, with `n = 1` and the polarisation itself in place of FLT's canonical bundle);
- the degree of a preimage: `rank α⁻¹(K(𝓛)) = deg α · rank K(𝓛)`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2RRSteps

/-- A projective presentation of `M` pulls back along an endomorphism over the base to one of `p^*M`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed.lean`,
lemma `DegFibre.exists_projPresentation_pullback_of_comp_eq` (checked against source). -/
theorem exists_projPresentation_pullback_of_comp_eq {R : Type} [CommRing R] {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of R)} (p : X ⟶ X) (hp : p ≫ f = f) {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) :
    Nonempty (((Scheme.Modules.pullback p).obj M).ProjPresentation f N) := by
  obtain ⟨𝔓', -, -⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      p 𝔓
  exact ⟨hp ▸ 𝔓'⟩

/-- `𝓛 ⊗ act(b)^*𝓛` is very ample (a closed immersion by global sections).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed.lean`,
the step `hCI` of `solution` (checked against source), for `WeilStructure`. -/
theorem closedImmersionBySections_tensor_pullback_act {O : Type} [CommRing O] {star : O → O} {sig : ℕ}
    {g d n : ℕ} {S : Type} [CommRing S] (X : PolarisedAbelianScheme g d n S) (w : WeilStructure O star sig X)
    (b : O) :
    Scheme.Modules.ClosedImmersionBySections (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) X.f := by
  obtain ⟨N, 𝔓, -⟩ := X.pol_veryAmple
  obtain ⟨𝔓b⟩ := exists_projPresentation_pullback_of_comp_eq (w.act b) (w.act_over b) 𝔓
  exact Scheme.Modules.ClosedImmersionBySections.tensor_of_projPresentation_monoidalV2 X.pol_veryAmple 𝔓b

/-- `h⁰ = χ` for an invertible very ample sheaf on a polarised abelian variety over an algebraically closed field.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed.lean`,
the steps `hvan` and `h0chi` of `solution` (checked against source); Mumford, Abelian Varieties, 2nd ed. (1974), §16,
the vanishing theorem (citation not checked against the text). -/
theorem geomFibreH0Finrank_eq_eulerChar {g d n : ℕ} {k : Type} [Field k] [IsAlgClosed k]
    (X : PolarisedAbelianScheme g d n k) (M : X.A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hCI : Scheme.Modules.ClosedImmersionBySections M X.f) (𝒰 : X.A.OrderedAffineCover) :
    ((Scheme.Modules.geomFibreH0Finrank X.f M k (RingHom.id k) : ℕ) : ℤ) =
      (OModulePresheaf.ofModules X.f M).eulerChar 𝒰 := by
  have hA : AbelianSchemePropertyBundle k X.f := X.bundle
  have : IsProper X.f := hA.proper
  have hvan : ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules X.f M).HSucc 𝒰 i) := fun i =>
    Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed k X.f X.L hA M hM hCI 𝒰 i
  rw [Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k X.f M hM]
  exact OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc X.f M M (Iso.refl _) 𝒰
    hvan

/-- An invertible very ample sheaf on a polarised abelian variety over an algebraically closed field has a nonzero
global section.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections`
(`Theorems/Thm_AlgebraicGeometry_Polarisation_kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections.lean`,
ported; statement checked against source). -/
theorem geomFibreH0Finrank_pos {g d n : ℕ} {k : Type} [Field k] [IsAlgClosed k]
    (X : PolarisedAbelianScheme g d n k) (M : X.A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hCI : Scheme.Modules.ClosedImmersionBySections M X.f) :
    0 < Scheme.Modules.geomFibreH0Finrank X.f M k (RingHom.id k) := by
  obtain ⟨N, 𝔓, h𝔓⟩ := hCI
  have hfs : Scheme.Modules.FiniteBySections M X.f := ⟨N, 𝔓, inferInstance⟩
  exact (Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections k X.f X.L X.comm X.bundle g
    X.dim_fibre M hM hfs).2 k (RingHom.id k)

/-- On points, `act(1 + star b · b)` is `x ↦ x + act(star b)(act(b) x)`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.pushPt_act_eq_nsmul_mul_pushPt_act_star_pushPt_act_of_eq_smul_one_add_star_mul`
(`Theorems/Thm_CerednikDrinfeld_QM_pushPt_act_eq_nsmul_mul_pushPt_act_star_pushPt_act_of_eq_smul_one_add_star_mul.lean`;
statement checked against source), without the factor `6`. -/
theorem pushPt_act_one_add_star_mul {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S} (w : WeilStructure O star sig X) (b : O)
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t X.f) :
    pushPt (w.act (1 + star b * b)) (w.act_over (1 + star b * b)) x =
      X.L.mul t x (pushPt (w.act (star b)) (w.act_over (star b)) (pushPt (w.act b) (w.act_over b) x)) := by
  rw [w.act_add 1 (star b * b) t x]
  have h1 : pushPt (w.act 1) (w.act_over 1) x = x := by
    apply Subtype.ext
    show x.1 ≫ w.act 1 = x.1
    rw [w.act_one, Category.comp_id]
  have h2 : pushPt (w.act (star b * b)) (w.act_over (star b * b)) x =
      pushPt (w.act (star b)) (w.act_over (star b)) (pushPt (w.act b) (w.act_over b) x) := by
    apply Subtype.ext
    show x.1 ≫ w.act (star b * b) = (x.1 ≫ w.act b) ≫ w.act (star b)
    rw [w.act_mul, Category.assoc]
  rw [h1, h2]

/-- `K(𝓛 ⊗ act(b)^*𝓛) = act(1 + star b · b)⁻¹(K(𝓛))` on points: a point `x` stabilises `𝓛 ⊗ act(b)^*𝓛` exactly when
`act(1 + star b · b) x` stabilises `𝓛`. By Rosati compatibility, the Mumford bundle of `𝓛 ⊗ act(b)^*𝓛` restricted
to the slice at `x` is that of `𝓛` at `x + act(star b)(act(b) x)`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the proof of Thm.
`AlgebraicGeometry.Polarisation.exists_comp_endKerIncl_eq_iff_isInStabilizer_tensor_pullback_of_rosatiCompatible_of_smooth`
(`P2M/Sol/S_AlgebraicGeometry_Polarisation_exists_comp_endKerIncl_eq_iff_isInStabilizer_tensor_pullback_of_rosatiCompatible_of_smooth.lean`,
lemma `RosatiPhiSquareT29.nonempty_pullback_fstSlice_mumfordBundle_tensor_pullback_iso` and the rewriting chain of
`solution`; checked against source), at `n = 1` with the polarisation in place of FLT's canonical bundle;
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, Lemma 2.4.5 (d) and Cor. 2.4.6 (b)
(`φ` of a pullback and of a tensor product; checked against source). -/
theorem isInStabilizer_tensor_pullback_act_iff {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {k : Type} [Field k] [IsAlgClosed k] (X : PolarisedAbelianScheme g d n k) (w : WeilStructure O star sig X)
    (b : O) (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t X.f) :
    X.L.IsInStabilizer (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) t x ↔
      X.L.IsInStabilizer X.pol t (pushPt (w.act (1 + star b * b)) (w.act_over (1 + star b * b)) x) := by
  have hc : X.L.IsCommutative := X.comm
  have hA : AbelianSchemePropertyBundle k X.f := X.bundle
  obtain ⟨eRos⟩ := (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field (pullback.fst X.f X.f ≫ X.f) _ _).1
    (w.rosati b)
  obtain ⟨h₁, h₂⟩ := Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap k X.f X.L hc X.pol
    X.pol_isInvertible
  obtain ⟨eM⟩ := RosatiPhiSquareT29.nonempty_pullback_fstSlice_mumfordBundle_tensor_pullback_iso X.f X.L t hc hA g
    X.dim_fibre X.pol X.pol X.pol_isInvertible X.pol_isInvertible 1 (Scheme.Modules.tensorPowOneIso X.pol).symm
    w.act w.act_over w.act_hom star b eRos h₁ h₂ x
  obtain ⟨eX⟩ :=
    P2MW.S_AlgebraicGeometry_Polarisation_exists_comp_endKerIncl_eq_iff_isInStabilizer_tensor_pullback_of_rosatiCompatible_of_smooth.RosatiPhiComp10.nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fstSlice
      X.f X.L t hc (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) x
  obtain ⟨eY⟩ :=
    P2MW.S_AlgebraicGeometry_Polarisation_exists_comp_endKerIncl_eq_iff_isInStabilizer_tensor_pullback_of_rosatiCompatible_of_smooth.RosatiPhiComp10.nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fstSlice
      X.f X.L t hc X.pol
      (X.L.nsmul t 1 (X.L.mul t x (pushPt (w.act (star b)) (w.act_over (star b)) (pushPt (w.act b) (w.act_over b) x))))
  have hM : Scheme.Modules.IsInvertible (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) :=
    Scheme.Modules.IsInvertible.tensor_monoidalV2 X.pol_isInvertible (X.pol_isInvertible.pullback (w.act b))
  rw [Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit k X.f X.L _ hM R t x,
    P2MW.S_AlgebraicGeometry_Polarisation_exists_comp_endKerIncl_eq_iff_isInStabilizer_tensor_pullback_of_rosatiCompatible_of_smooth.RosatiPhiComp10.locIsoOnBase_congr_left
      (pullback.snd X.f t) (eX ≪≫ eM ≪≫ eY.symm),
    ← Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit k X.f X.L X.pol
      X.pol_isInvertible R t, RelativeGroupLaw.nsmul_one_apply, pushPt_act_one_add_star_mul w b x]

/-- The Weil Riemann-Roch identity `h⁰(𝓛 ⊗ act(b)^*𝓛)² = d² · deg act(1 + star b · b)` from the degree of a preimage
`hpre` (the statement of `WeilModuli.finrank_preimage_eq_endDegree_mul` at the field `k`).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the proof of Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed`
(`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed.lean`,
`solution`; checked against source), with `K(𝓛)` in place of the `2n`-torsion; Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), Grundlehren 302, Cor. 3.6.2 (`χ(𝓛)² = deg φ_𝓛`) and Thm. 3.5.5 (vanishing), checked
against source. -/
theorem geomFibreH0Finrank_sq_eq_of_finrank_preimage (O : Type) [CommRing O] (star : O → O)
    (sig : ℕ) {g d n : ℕ} (k : Type) [Field k] [IsAlgClosed k] (X : PolarisedAbelianScheme g d n k)
    (w : WeilStructure O star sig X) (b : O)
    (hpre : ∀ {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f),
      L.IsCommutative → AbelianSchemePropertyBundle k f → ∀ (α : A ⟶ A) (hα : α ≫ f = f),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
        pushPt α hα (L.mul t P Q) = L.mul t (pushPt α hα P) (pushPt α hα Q)) →
      ∀ {Z Z' : Scheme.{0}} (κ : Z ⟶ A), IsClosedImmersion κ → IsFinite (κ ≫ f) →
      ∀ κ' : Z' ⟶ A, IsClosedImmersion κ' → IsFinite (κ' ≫ f) →
      (∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
          (x : SchemeHomOver t f),
        (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
          ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1) →
      (κ' ≫ f).finrank (IsLocalRing.closedPoint k) =
        L.endDegree ⟨α, hα⟩ * (κ ≫ f).finrank (IsLocalRing.closedPoint k)) :
    Scheme.Modules.geomFibreH0Finrank X.f (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) k
        (RingHom.id k) ^ 2 =
      d ^ 2 * X.L.endDegree ⟨w.act (1 + star b * b), w.act_over (1 + star b * b)⟩ := by
  classical
  have hc : X.L.IsCommutative := X.comm
  have hA : AbelianSchemePropertyBundle k X.f := X.bundle
  have : Smooth X.f := hA.smooth
  have : SmoothOfRelativeDimension g X.f :=
    GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq X.L g
      X.dim_fibre
  obtain ⟨𝒰, -⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq k X.f hA g
  have hM : Scheme.Modules.IsInvertible (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) :=
    Scheme.Modules.IsInvertible.tensor_monoidalV2 X.pol_isInvertible (X.pol_isInvertible.pullback (w.act b))
  have hCI := closedImmersionBySections_tensor_pullback_act X w b
  have hχM := geomFibreH0Finrank_eq_eulerChar X _ hM hCI 𝒰
  have hχL := geomFibreH0Finrank_eq_eulerChar X X.pol X.pol_isInvertible X.pol_veryAmple 𝒰
  rw [X.pol_finrank k (RingHom.id k)] at hχL
  have hposM := geomFibreH0Finrank_pos X _ hM hCI
  have hposL := geomFibreH0Finrank_pos X X.pol X.pol_isInvertible X.pol_veryAmple
  rw [X.pol_finrank k (RingHom.id k)] at hposL
  obtain ⟨KL, ιL, hιL, hfinL, hrepL⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
      k X.L hA X.pol X.pol_isInvertible 𝒰 (by rw [← hχL]; exact_mod_cast hposL.ne')
  obtain ⟨KM, ιM, hιM, hfinM, hrepM⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
      k X.L hA _ hM 𝒰 (by rw [← hχM]; exact_mod_cast hposM.ne')
  have hRRL :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0 k X.f
      X.L hc hA g 𝒰 X.pol X.pol_isInvertible ιL hιL hfinL (fun R _ t x => hrepL t x)
  have hRRM :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0 k X.f
      X.L hc hA g 𝒰 _ hM ιM hιM hfinM (fun R _ t x => hrepM t x)
  have hdeg := hpre X.f X.L hc hA (w.act (1 + star b * b)) (w.act_over (1 + star b * b))
    (w.act_hom (1 + star b * b)) ιL hιL hfinL ιM hιM hfinM (fun R _ t x => by
      rw [hrepM t x, hrepL t]
      exact isInStabilizer_tensor_pullback_act_iff X w b R t x)
  rw [← hχM, hdeg] at hRRM
  rw [← hχL] at hRRL
  push_cast at hRRM
  have key : ((Scheme.Modules.geomFibreH0Finrank X.f (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) k
      (RingHom.id k) : ℕ) : ℤ) ^ 2 =
      ((d : ℕ) : ℤ) ^ 2 * ((X.L.endDegree ⟨w.act (1 + star b * b), w.act_over (1 + star b * b)⟩ : ℕ) : ℤ) := by
    rw [hRRM, hRRL]
    ring
  exact_mod_cast key

/-- The Weil Riemann-Roch identity `h⁰(𝓛 ⊗ act(b)^*𝓛)² = d² · deg act(1 + star b · b)` (statement text of
`WeilModuli.weilStructure_geomFibreH0Finrank_sq_eq_of_isAlgClosed`): `geomFibreH0Finrank_sq_eq_of_finrank_preimage`
applied to `WeilModuli.finrank_preimage_eq_endDegree_mul`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the proof of Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.geomFibreH0Finrank_tensor_pullback_act_eq_natAbs_of_isAlgClosed`
(statement and `solution` checked against source), with `K(𝓛)` in place of the `2n`-torsion; Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, Cor. 3.6.2 (checked against source). -/
theorem geomFibreH0Finrank_sq_eq_of_isAlgClosed (O : Type) [CommRing O] (star : O → O)
    (sig : ℕ) {g d n : ℕ} (k : Type) [Field k] [IsAlgClosed k] (X : PolarisedAbelianScheme g d n k)
    (w : WeilStructure O star sig X) (b : O) :
    Scheme.Modules.geomFibreH0Finrank X.f (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) k
        (RingHom.id k) ^ 2 =
      d ^ 2 * X.L.endDegree ⟨w.act (1 + star b * b), w.act_over (1 + star b * b)⟩ :=
  geomFibreH0Finrank_sq_eq_of_finrank_preimage O star sig k X w b
    (fun {_} f L _ hA α hα hαhom {_ _} κ hκ hκf κ' hκ' hκ'f hrep =>
      HodgeLean.Foundations.Library.Families.WeilModuli.finrank_preimage_eq_endDegree_mul k f L hA α hα hαhom κ hκ
        hκf κ' hκ' hκ'f hrep)

end HodgeLean.Foundations.Library.Families.WeilModuliU2RRSteps

end
