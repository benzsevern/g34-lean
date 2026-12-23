module

public import HodgeLean.Foundations.Library.BaseChange.FlatHighTwistBaseChangeProofs

/-! # Flat high-twist universal base change (H-hilb unit U1c, statement 1)

Implication from total vanishing to fibre vanishing and universal base change: for a projective
morphism `f : X ⟶ Spec R` with `R` Noetherian and a quasicoherent sheaf `M` of finite type whose
sections on every affine open are flat over `R`, vanishing of the positive Čech cohomology of `M`
on one ordered affine cover of `X` gives vanishing of the positive Čech cohomology of `M` on every
fibre `X ×_R κ(𝔭)`, on every ordered affine cover (`projective_flat_fibre_HSucc_zero_of_total`).
For a family of such sheaves indexed by the twist `d` whose total positive cohomology vanishes from
one twist on (the form Serre vanishing gives on projective space), there is one `m₀` from which on
every fibre has vanishing positive cohomology and the degree-zero sections commute with every
scalar extension `R → A` (`projective_flat_highTwist_universalBaseChange`).

Not claimed: anything without the flatness hypothesis, a bound `m₀` uniform in the family, or the
identification of the twist family with `M ⊗ 𝒪(d)` on a given projective space (that is the Serre
vanishing input, a hypothesis here).
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.BaseChange
universe u

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

/-- Positive Čech vanishing of a flat coherent sheaf on the total space of a projective family over
a Noetherian ring gives positive Čech vanishing on every fibre over a prime, on every ordered affine
cover of the fibre. Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm.
12.11 and Prop. 12.2 (Grothendieck complex: a bounded complex of finite projective modules computing
`H^i(X_A, M_A)` for every `A`), citation not checked against the text; Mumford, Abelian Varieties,
2nd ed. 1974, §5, Corollary 2 (exactness of the Grothendieck complex in positive degrees is
preserved by base change), citation not checked against the text. -/
theorem projective_flat_fibre_HSucc_zero_of_total
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hvan : ∃ L : X.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf f M).HSucc L q)) :
    ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q) :=
  FlatHighTwistBaseChangeProofs.projective_flat_fibre_HSucc_zero_of_total_aux f M hflat hvan

/-- The fibre statement read in degree one: total vanishing kills `H¹` of every fibre. -/
example {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (L : X.OrderedAffineCover) (hL : ∀ q : ℕ, Subsingleton ((toOModulePresheaf f M).HSucc L q))
    (𝔭 : PrimeSpectrum R)
    (K : (Limits.pullback f
      (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover) :
    Subsingleton ((toOModulePresheaf
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
      ((Scheme.Modules.pullback (Limits.pullback.fst f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K 0) :=
  projective_flat_fibre_HSucc_zero_of_total f M hflat ⟨L, hL⟩ 𝔭 K 0

/-- Statement 1 of H-hilb unit U1c. For twists `M d` of a flat coherent sheaf on a projective family
over a Noetherian ring, with total positive Čech cohomology vanishing from some twist on, there is
`m₀` such that for every `d ≥ m₀` the degree-zero sections of `M d` commute with every scalar
extension `R → A`, and every fibre has vanishing positive cohomology. Source: Hartshorne, Algebraic
Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11 and Prop. 12.2, and Thm. 5.2(b) (Serre
vanishing, the source of the hypothesis), citation not checked against the text; Nitsure,
Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3, step (C)
(flat strata, base change in high twist), checked against source. -/
theorem projective_flat_highTwist_universalBaseChange
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : ℕ → X.Modules)
    [∀ d, (M d).IsQuasicoherent] [∀ d, (M d).IsFiniteType]
    (hflat : ∀ d (U : X.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f (M d) U))
    (hserre : ∃ D : ℕ, ∀ d ≥ D, ∃ L : X.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf f (M d)).HSucc L q)) :
    ∃ m₀ : ℕ, ∀ d ≥ m₀,
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (geometricSectionComparison f
          (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))
          Limits.pullback.condition (M d) ⊤)) ∧
      ∀ (𝔭 : PrimeSpectrum R)
        (K : (Limits.pullback f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
        (q : ℕ), Subsingleton ((toOModulePresheaf
          (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj (M d))).HSucc
              K q) :=
  FlatHighTwistBaseChangeProofs.projective_flat_highTwist_universalBaseChange_aux f M hflat hserre

/-- Statement 1 read at the trivial extension `A = R`, from the produced bound on. -/
example {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : ℕ → X.Modules)
    [∀ d, (M d).IsQuasicoherent] [∀ d, (M d).IsFiniteType]
    (hflat : ∀ d (U : X.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f (M d) U))
    (hserre : ∃ D : ℕ, ∀ d ≥ D, ∃ L : X.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf f (M d)).HSucc L q)) :
    ∃ m₀ : ℕ, ∀ d ≥ m₀,
      Function.Bijective (geometricSectionComparison f
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R R))
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R R))
        Limits.pullback.condition (M d) ⊤) := by
  obtain ⟨m₀, h⟩ := projective_flat_highTwist_universalBaseChange f M hflat hserre
  exact ⟨m₀, fun d hd => (h d hd).1 R⟩

end HodgeLean.Foundations.Library.BaseChange
