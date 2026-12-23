module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricGroup
public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricProofs
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinian
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq_of_isPullback_of_iso

/-! # Symmetric polarized small lifts with the specified comparison
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric

/-- The ordered level lifts to the chosen group lift, retaining torsion, independence,
spanning and comparison of the named sections.
Source: Lan (2021 revision), Cor. 2.2.2.8 and Lem. 2.1.1.6 (checked against source),
*Arithmetic compactifications of PEL-type Shimura varieties*. -/
theorem exists_smallLift_level_of_groupPullback
    {g d n : ℕ} (hn : 3 ≤ n)
    {T' T : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T)
    {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of T')} {c : X.A ⟶ Y}
    (L : RelativeGroupLaw T' fY) (hcomm : L.IsCommutative)
    (hbundle : AbelianSchemePropertyBundle T' fY)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of T')), topologicalKrullDim ↥(fY.base ⁻¹' {s}) = g)
    (hgroup : WeilModuli.IsGroupPullback (π : T' →+* T) L X.L c) :
    ∃ P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) fY,
      (∀ i, (X.P i).1 ≫ c = Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ (P i).1) ∧
      (∀ i, L.nsmul (𝟙 (Spec (CommRingCat.of T'))) n (P i) = L.one (𝟙 (Spec (CommRingCat.of T')))) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : T' →+* k) (a b : Fin (2 * g) → Fin n),
        L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) =
          L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (b i : ℕ)) → a = b) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : T' →+* k)
        (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) fY),
        L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
          ∃ a : Fin (2 * g) → Fin n,
            L.finComb (Spec.map (CommRingCat.ofHom sk))
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) = Q :=
  exists_smallLift_level_of_groupPullback_aux hn π hπ hsmall X L hcomm hbundle hdim hgroup

/-- An invertible lift of the symmetric presenting line can be corrected on the chosen group
lift while preserving its specified reduction.
Source: Lan (2021 revision), §2.2.2, Cor. 2.2.2.6 (checked against source),
*Arithmetic compactifications of PEL-type Shimura varieties*, with the square-zero Picard correction
using divisibility by two. -/
theorem exists_smallLift_symmetric_line_of_groupPullback
    {g d n : ℕ} {T' T : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T) (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of T')} {c : X.A ⟶ Y}
    (L : RelativeGroupLaw T' fY) (hgroup : WeilModuli.IsGroupPullback (π : T' →+* T) L X.L c)
    (LY : Y.Modules) (hLY : Scheme.Modules.IsInvertible LY)
    (hline : Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol)) :
    ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧ Polarisation.IsSymmetric fY L M ∧
      Nonempty ((Scheme.Modules.pullback c).obj M ≅ X.pol) :=
  exists_smallLift_symmetric_line_of_groupPullback_aux π hπ hsmall X hsym L hgroup LY hLY hline

open ThetaModuliSmooth

/-- Adapt the quotient-based S1-C4b statement to a small surjection `π` using the
equivalence `T ≃+* T' ⧸ RingHom.ker π`. Used by the S1-D2p assembly for
`ThetaModuliSmooth.polarisedAbelianScheme_lift_of_abelian_lift_aux`. -/
theorem veryAmple_of_smallLift
    (hC4b : closedImmersionBySections_of_small_lift_target) {g d n : ℕ}
    {T' T : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T)
    {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of T')} {c : X.A ⟶ Y}
    (hpb : IsPullback c X.f fY (Spec.map (CommRingCat.ofHom π)))
    (hsmooth : Smooth fY) (hproper : IsProper fY) (M : Y.Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (hline : Nonempty ((Scheme.Modules.pullback c).obj M ≅ X.pol)) :
    Scheme.Modules.ClosedImmersionBySections M fY := by
  let I := RingHom.ker π
  let r := π.quotientKerEquivOfSurjective hπ
  obtain ⟨Xq, cq, hpq, _, _, hpolq⟩ := X.exists_isPullback r.symm.toRingHom
  have hring : r.symm.toRingHom.comp π = Ideal.Quotient.mk I := by
    ext x
    change r.symm (π x) = Ideal.Quotient.mk I x
    apply r.injective
    rw [r.apply_symm_apply]
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk hπ x).symm
  have hbase : Spec.map (CommRingCat.ofHom r.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom π) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [← Spec.map_comp]
    exact congrArg (fun f : T' →+* T' ⧸ I => Spec.map (CommRingCat.ofHom f)) hring
  let Z : SmallLift I Xq.f :=
    ⟨Y, fY, cq ≫ c, hbase ▸ hpq.paste_horiz hpb, hsmooth⟩
  have hqline : Nonempty ((Scheme.Modules.pullback Z.gY).obj M ≅ Xq.pol) :=
    ⟨((Scheme.Modules.pullbackComp cq c).app M).symm ≪≫
      (Scheme.Modules.pullback cq).mapIso hline.some ≪≫ hpolq.some⟩
  have : Nontrivial (T' ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top π)
  letI : IsLocalRing (T' ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  letI : IsArtinianRing (T' ⧸ I) := Ideal.Quotient.mk_surjective.isArtinianRing
  refine hC4b I (ker_sq_of_small π hsmall) Xq Z hproper M hM hqline ?_
  exact polarisation_HSucc_subsingleton_artinian _ Xq
    (fun Xk _ 𝒰 j => polarisation_HSucc_subsingleton_field _ Xk 𝒰 j)

/-- The geometric fibre section rank of the presenting line is preserved on a small lift.
Used by the S1-D2p assembly for `ThetaModuliSmooth.polarisedAbelianScheme_lift_of_abelian_lift_aux`. -/
theorem degree_of_smallLift {g d n : ℕ}
    {T' T : Type} [CommRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : (RingHom.ker π) ^ 2 = ⊥) (X : PolarisedAbelianScheme g d n T)
    {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of T')} {c : X.A ⟶ Y}
    (hpb : IsPullback c X.f fY (Spec.map (CommRingCat.ofHom π)))
    (M : Y.Modules) (hline : Nonempty ((Scheme.Modules.pullback c).obj M ≅ X.pol))
    (k : Type) [Field k] [IsAlgClosed k] (sk : T' →+* k) :
    Scheme.Modules.geomFibreH0Finrank fY M k sk = d := by
  have hkerle : RingHom.ker π ≤ RingHom.ker sk := by
    intro x hx
    have hxx := Ideal.mul_mem_mul hx hx
    rw [← pow_two, hker] at hxx
    have hz : x * x = 0 := Ideal.mem_bot.mp hxx
    apply RingHom.mem_ker.mpr
    apply mul_self_eq_zero.mp
    rw [← map_mul, hz, map_zero]
  let sk₀ := π.liftOfSurjective hπ ⟨sk, hkerle⟩
  have hsk : sk₀.comp π = sk := π.liftOfSurjective_comp hπ _
  rw [← hsk]
  exact (Scheme.Modules.geomFibreH0Finrank_comp_eq_of_isPullback_of_iso π fY X.f c hpb M
    X.pol hline k sk₀).trans (X.pol_finrank k sk₀)

/-- Assembly on the specified scheme from the group lift, the ordered level lift, the
symmetric line correction and the explicit S1-C4b input.
Source: Lan (2021 revision), Prop. 2.2.2.3 and Cor. 2.2.2.10 (checked against source),
*Arithmetic compactifications of PEL-type Shimura varieties*. -/
theorem exists_symmetric_polarisedAbelianScheme_of_smallLift_of_veryAmple
    (hC4b : closedImmersionBySections_of_small_lift_target)
    {g d n : ℕ} (hn : 3 ≤ n)
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y)
    (hpb : IsPullback c X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))))
    (hsmooth : Smooth fY) (hproper : IsProper fY)
    (LY : Y.Modules) (hLY : Scheme.Modules.IsInvertible LY)
    (hline : Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol)) :
    ∃ (X' : PolarisedAbelianScheme g d n T') (e : Y ≅ X'.A),
      e.hom ≫ X'.f = fY ∧ Polarisation.IsSymmetric X'.f X'.L X'.pol ∧
      SatisfyingUniversalFamily.IsLocalPullbackHom
        (Spec.map (CommRingCat.ofHom (π : T' →+* T))) X' X (c ≫ e.hom) := by
  obtain ⟨L, hcomm, hbundle, hdim, hmul⟩ :=
    exists_groupLaw_of_smallLift (π : T' →+* T) hπ hsmall X hpb hsmooth hproper
  have hgroup : WeilModuli.IsGroupPullback (π : T' →+* T) L X.L c := ⟨hpb, hmul⟩
  obtain ⟨P, hPc, hPtors, hPindep, hPspan⟩ :=
    exists_smallLift_level_of_groupPullback hn π hπ hsmall X L hcomm hbundle hdim hgroup
  obtain ⟨M, hM, hMsym, hMc⟩ :=
    exists_smallLift_symmetric_line_of_groupPullback π hπ hsmall X hsym L hgroup LY hLY hline
  let X' : PolarisedAbelianScheme g d n T' :=
    { A := Y
      f := fY
      L := L
      comm := hcomm
      bundle := hbundle
      dim_fibre := hdim
      P := P
      P_torsion := hPtors
      P_indep := hPindep
      P_span := hPspan
      pol := M
      pol_isInvertible := hM
      pol_veryAmple := veryAmple_of_smallLift hC4b (π : T' →+* T) hπ hsmall X hpb
        hsmooth hproper M hM hMc
      pol_finrank := degree_of_smallLift (π : T' →+* T) hπ (ker_sq_of_small _ hsmall) X hpb M hMc }
  refine ⟨X', Iso.refl Y, Category.id_comp _, hMsym, ?_⟩
  change SatisfyingUniversalFamily.IsLocalPullbackHom _ X' X (c ≫ 𝟙 Y)
  rw [Category.comp_id]
  exact ⟨hpb, hmul, hPc, SatisfyingUniversalFamily.locIsoOnBase_of_iso X.f hMc.some⟩

#print axioms exists_smallLift_level_of_groupPullback
#print axioms exists_smallLift_symmetric_line_of_groupPullback
#print axioms exists_symmetric_polarisedAbelianScheme_of_smallLift_of_veryAmple
#print axioms veryAmple_of_smallLift
#print axioms degree_of_smallLift

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric
