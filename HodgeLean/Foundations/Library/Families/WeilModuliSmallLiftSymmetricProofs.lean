module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLine
public import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicard
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLevel

/-! # Deformation inputs for level and symmetry on a chosen Weil small lift
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric

theorem exists_smallLift_level_of_groupPullback_aux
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
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) = Q := by
  have hn' : IsUnit (n : T') := by
    have h : IsUnit (n : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    simpa only [map_natCast] using h.map (algebraMap ℂ T')
  have hker : (RingHom.ker (π : T' →+* T)) ^ 2 = ⊥ :=
    ker_sq_of_small (π : T' →+* T) hsmall
  have hlevel := WeilModuliSmallLiftSymmetricLevel.exists_level_of_squareZero_groupPullback
    (g := g) (d := d) (n := n) (R := T') (S := T) (Y := Y) (fY := fY) (c := c)
    hn' (π : T' →+* T) hπ hker X L hcomm hbundle hgroup
  obtain ⟨P, hred, htor, hindep, hspan⟩ := hlevel
  exact ⟨P, hred, htor, hindep, hspan⟩

theorem exists_smallLift_symmetric_line_of_groupPullback_aux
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
      Nonempty ((Scheme.Modules.pullback c).obj M ≅ X.pol) := by
  letI : IsLocalRing T := IsLocalRing.of_surjective' (π : T' →+* T) hπ
  have hpb := hgroup.choose
  have ⟨hc, hk⟩ := WeilModuliSmallLiftSymmetricLine.closedImmersion_and_square_zero_ker
    (π : T' →+* T) hπ (ker_sq_of_small (π : T' →+* T) hsmall) hpb
  letI := hc
  let f := fY ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T'))
  refine WeilModuliSmallLiftSymmetricLine.exists_symmetric_lift_of_tensor_square_roots
    (π : T' →+* T) X hsym L hgroup LY hLY hline ?_ ?_
  · exact WeilModuliSquareZeroPicard.exists_tensor_square_root_with_prescribed_lift
      f c hk LY hLY X.pol hline
  · exact WeilModuliSquareZeroPicard.iso_of_tensor_square_iso_of_square_zero f c hk
      (WeilModuliSmallLiftSymmetricLine.globalUnits_surjective_of_base_pullback
        (π : T' →+* T) hπ X.bundle hpb)

#print axioms exists_smallLift_level_of_groupPullback_aux
#print axioms exists_smallLift_symmetric_line_of_groupPullback_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric
