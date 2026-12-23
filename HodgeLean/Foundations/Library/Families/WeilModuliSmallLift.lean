module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftProofs

/-! # Small Artinian lifts of Weil pairs

The assembly gives a Weil pair over the source of the small extension from the
polarized deformation with generator, the symmetric level refinement, rigidity
of the action, and transport of the theta type.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.WeilModuli

open ThetaModuliSmooth

/-- An imaginary quadratic Weil action gives a small deformation of the underlying
proper smooth scheme carrying both a lift of the presenting line and a lift of the order generator.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (revision 2021),
Cor. 2.2.4.8, Prop. 2.2.4.9 and Rem. 1.4.3.9 (checked against source).
Recovering the presenting line from the lifted polarization uses its symmetry in characteristic zero. -/
theorem exists_polarised_smallLift_with_order_generator
    (a b : ℤ) (hdisc : b ^ 2 + 4 * a < 0) {sig d n : ℕ}
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme (2 * sig) d n T)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig X) :
    let σ := Spec.map (CommRingCat.ofHom (π : T' →+* T))
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y),
      CategoryTheory.IsPullback c X.f fY σ ∧ Smooth fY ∧ IsProper fY ∧
      ∃ (LY : Y.Modules) (jY : Y ⟶ Y),
        Scheme.Modules.IsInvertible LY ∧
        Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol) ∧
        jY ≫ fY = fY ∧ w.act ⟨0, 1⟩ ≫ c = c ≫ jY :=
  exists_polarised_smallLift_with_order_generator_aux a b hdisc T' T π hπ hres hsmall X w

/-- A proper smooth small lift carrying a lift of the symmetric line supports the polarized
abelian scheme structure and the lifted level on the chosen underlying scheme.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (revision 2021),
Prop. 2.2.2.3 and Cor. 2.2.2.10 (checked against source). The line is made symmetric
using divisibility by two in the infinitesimal Picard kernel. -/
theorem exists_symmetric_polarisedAbelianScheme_of_smallLift
    {g d n : ℕ} (hn : 3 ≤ n)
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y)
    (hpb : CategoryTheory.IsPullback c X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))))
    (hsmooth : Smooth fY) (hproper : IsProper fY)
    (LY : Y.Modules) (hLY : Scheme.Modules.IsInvertible LY)
    (hline : Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol)) :
    ∃ (X' : PolarisedAbelianScheme g d n T') (e : Y ≅ X'.A),
      e.hom ≫ X'.f = fY ∧ Polarisation.IsSymmetric X'.f X'.L X'.pol ∧
      SatisfyingUniversalFamily.IsLocalPullbackHom
        (Spec.map (CommRingCat.ofHom (π : T' →+* T))) X' X (c ≫ e.hom) :=
  exists_symmetric_polarisedAbelianScheme_of_smallLift_aux hn T' T π hπ hsmall X hsym Y fY c hpb hsmooth hproper LY hLY hline

/-- A lift of the order generator on the symmetric polarized lift gives the compatible Weil
action, with pullback along the specified comparison morphism.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (revision 2021),
Prop. 2.2.2.9 and the proof of Cor. 2.2.4.8 (checked against source). -/
theorem exists_weilStructure_of_order_generator_smallLift
    (a b : ℤ) {sig d n : ℕ}
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X' : PolarisedAbelianScheme (2 * sig) d n T')
    (X : PolarisedAbelianScheme (2 * sig) d n T)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig X)
    (c : X.A ⟶ X'.A)
    (hpb : SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (π : T' →+* T))) X' X c)
    (hsym : Polarisation.IsSymmetric X'.f X'.L X'.pol)
    (j' : X'.A ⟶ X'.A) (hjover : j' ≫ X'.f = X'.f)
    (hj : w.act ⟨0, 1⟩ ≫ c = c ≫ j') :
    ∃ w' : WeilStructure (QuadraticAlgebra ℤ a b) star sig X',
      ∀ x, w.act x ≫ c = c ≫ w'.act x :=
  exists_weilStructure_of_order_generator_smallLift_aux a b T' T π hπ hsmall X' X w c hpb hsym j' hjover hj

/-- The locally adapted theta type persists on a polarized lift over a small Artinian extension.
Source: Mumford, *On the equations defining abelian varieties I* (1966), §1 (citation not checked
against the text). This fills the existing theta-type transport target. -/
theorem thetaTypeLocally_smallLift_holds : thetaTypeLocally_of_small_lift_target :=
  thetaTypeLocally_smallLift_holds_aux

/-- A Weil pair of imaginary quadratic type with symmetric theta-type line and full level
at least three lifts over a small Artinian surjection of complex algebras.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (revision 2021),
Thm. 2.2.4.13 (checked against source), with the comparison steps above. -/
theorem weilPair_smallLift_of_negative_discriminant
    (a b : ℤ) (hdisc : b ^ 2 + 4 * a < 0) {sig N n : ℕ} (hn : 3 ≤ n)
    (δ : Fin (2 * sig) → ℕ) [∀ i, NeZero (δ i)]
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (u : WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) T) :
    ∃ u' : WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) T',
      WeilStructure.IsPullback (π : T' →+* T) u'.2 u.2 := by
  obtain ⟨Y, fY, c, hpb, hsmooth, hproper, LY, jY, hLY, hline, hjover, hj⟩ :=
    exists_polarised_smallLift_with_order_generator a b hdisc T' T π hπ hres hsmall u.1.val u.2
  obtain ⟨X', e, he, hsym, hcompare⟩ :=
    exists_symmetric_polarisedAbelianScheme_of_smallLift hn T' T π hπ hsmall u.1.val
      u.2.symmetric Y fY c hpb hsmooth hproper LY hLY hline
  have htransport_over : (e.inv ≫ jY ≫ e.hom) ≫ X'.f = X'.f := by
    calc
      _ = e.inv ≫ fY := by simp only [Category.assoc, he, hjover]
      _ = _ := by rw [← he, Iso.inv_hom_id_assoc]
  have htransport : u.2.act ⟨0, 1⟩ ≫ (c ≫ e.hom) = (c ≫ e.hom) ≫ (e.inv ≫ jY ≫ e.hom) := by
    rw [← Category.assoc, hj]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨w', hw'⟩ :=
    exists_weilStructure_of_order_generator_smallLift a b T' T π hπ hsmall X' u.1.val u.2
      (c ≫ e.hom) hcompare hsym (e.inv ≫ jY ≫ e.hom) htransport_over htransport
  have htheta := thetaTypeLocally_smallLift_holds δ T' T π hπ hsmall X' u.1.val
    (c ≫ e.hom) hcompare u.1.prop
  exact ⟨⟨⟨X', htheta⟩, w'⟩, c ≫ e.hom, hcompare, hw'⟩

#print axioms exists_polarised_smallLift_with_order_generator
#print axioms exists_symmetric_polarisedAbelianScheme_of_smallLift
#print axioms exists_weilStructure_of_order_generator_smallLift
#print axioms thetaTypeLocally_smallLift_holds
#print axioms weilPair_smallLift_of_negative_discriminant

end HodgeLean.Foundations.Library.Families.WeilModuli
