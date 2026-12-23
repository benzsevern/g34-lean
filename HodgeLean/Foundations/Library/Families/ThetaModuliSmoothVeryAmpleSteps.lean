module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothVeryAmpleStepsProofs

/-! # Very-ample lifts over a square-zero extension: two steps

The S1-C4b target `closedImmersionBySections_of_small_lift_target` asks that a lift of the
presenting line to a proper small lift still give a closed immersion by sections. These two steps
split it. The first lifts every global section of the line from the reduction once its higher
Čech cohomology vanishes. The second shows that lifted sections of a closed-immersion
presentation give a closed-immersion presentation of the lifted line. The private assembly
`exists_symmetric_polarisedAbelianScheme_of_smallLift_of_veryAmple`
(`WeilModuliSmallLiftSymmetric.lean`) takes the target as its only input. It is the route
to the body of `exists_symmetric_polarisedAbelianScheme_of_smallLift`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmoothVeryAmple

open ThetaModuliSmooth

/-- On a proper small lift over a square-zero ideal, restriction of global sections from a lift of
the line to the reduction is surjective once the reduction has vanishing higher Čech cohomology. The
kernel of the restriction is the line tensored with the ideal, whose first cohomology vanishes with
that of the reduction. Source: Hartshorne, *Algebraic Geometry* (1977), Thm. III.12.11 (citation not
checked against the text), and Mumford, *Abelian Varieties* (1970), §5, Cor. 3 (citation not checked
against the text). -/
theorem sections_restrict_surjective_of_HSucc_subsingleton
    {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f)
    (hZ : IsProper Z.fY) (polY : Z.Y.Modules) (hpolY : Scheme.Modules.IsInvertible polY)
    (e : (Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)
    (hH : ∀ (𝒰 : X.A.OrderedAffineCover) (i : ℕ),
      Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)) :
    Function.Surjective fun s : Γ(polY, ⊤) ↦
      e.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction Z.gY).unit.app polY).app ⊤ s) :=
  sections_restrict_surjective_of_HSucc_subsingleton_aux I hI X Z hZ polY hpolY e hH

/-- On a proper small lift over a square-zero ideal, global sections of a lifted line that restrict
to the sections of a closed-immersion presentation of the reduction form a closed-immersion
presentation over the lifted base. The sections generate by Nakayama on the common underlying space,
and the presented morphism is proper and a closed immersion modulo the nilpotent ideal. Source:
Grothendieck, EGA IV₃ (1966), §8.11, Prop. 8.11.5 (citation not checked against the text), and EGA
IV₄ (1967), Cor. 18.12.6 (citation not checked against the text). -/
theorem closedImmersionBySections_of_lifted_sections
    {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f)
    (hZ : IsProper Z.fY) (polY : Z.Y.Modules) (hpolY : Scheme.Modules.IsInvertible polY)
    (e : (Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)
    {N : ℕ} (𝔓 : X.pol.ProjPresentation X.f N) (h𝔓 : IsClosedImmersion 𝔓.toProj)
    (σ : Fin (N + 1) → Γ(polY, ⊤))
    (hσ : ∀ i, e.hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction Z.gY).unit.app polY).app ⊤ (σ i)) = 𝔓.σ i) :
    ∃ 𝔓' : polY.ProjPresentation Z.fY N, (∀ i, 𝔓'.σ i = σ i) ∧ IsClosedImmersion 𝔓'.toProj :=
  closedImmersionBySections_of_lifted_sections_aux I hI X Z hZ polY hpolY e 𝔓 h𝔓 σ hσ

/- The two steps give the closed immersion by sections of the lifted line from the
presentation of the reduction. -/
example {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f)
    (hZ : IsProper Z.fY) (polY : Z.Y.Modules) (hpolY : Scheme.Modules.IsInvertible polY)
    (e : (Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)
    (hH : ∀ (𝒰 : X.A.OrderedAffineCover) (i : ℕ),
      Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)) :
    Scheme.Modules.ClosedImmersionBySections polY Z.fY := by
  obtain ⟨N, 𝔓, h𝔓⟩ := X.pol_veryAmple
  choose σ hσ using fun i ↦
    sections_restrict_surjective_of_HSucc_subsingleton I hI X Z hZ polY hpolY e hH (𝔓.σ i)
  obtain ⟨𝔓', -, h𝔓'⟩ :=
    closedImmersionBySections_of_lifted_sections I hI X Z hZ polY hpolY e 𝔓 h𝔓 σ hσ
  exact ⟨N, 𝔓', h𝔓'⟩

#print axioms sections_restrict_surjective_of_HSucc_subsingleton
#print axioms closedImmersionBySections_of_lifted_sections

end HodgeLean.Foundations.Library.Families.ThetaModuliSmoothVeryAmple
