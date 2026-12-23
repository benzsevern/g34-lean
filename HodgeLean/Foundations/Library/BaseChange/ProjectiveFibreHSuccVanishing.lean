module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishingProofs

/-! # Positive-degree vanishing from fibres for a projective flat family

Implication from fibre vanishing to total vanishing: for a projective morphism
`f : X ⟶ Spec R` with `R` Noetherian and a quasicoherent sheaf `M` of finite type whose
sections on every affine open are flat over `R`, vanishing of positive Čech cohomology of
`M` on every fibre `X ×_R κ(𝔭)`, at every prime `𝔭` and on every ordered affine cover of the
fibre, implies vanishing of positive Čech cohomology of `M` on `X`, on every ordered affine
cover (`projective_flat_HSucc_zero_of_fibres`), and of every base change `X ×_R A` of `M`
(`projective_flat_HSucc_baseChange_zero_of_fibres`). The third statement
(`cech_HSucc_subsingleton_of_pullback_iso`) transports positive Čech vanishing across an
isomorphism of schemes and of modules; it carries the consumer's fibres over `Spec κ(y)` to
the fibres over `Spec κ(𝔭)` used here, and `X` to `X ×_R R`. The fourth statement
(`projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton`) is the non-vacuity witness: `H¹` of
`𝒪(-2)` on `ℙ¹_ℚ` on the standard cover is nonzero, so positive Čech cohomology of a sheaf on
a scheme is not always trivial and the three implications are not empty.

Its consumer is step 2 of `uniformHilbertTwistKernelDegree`; the compiled application at that
statement is `HodgeLean.Foundations.Library.Hilbert.hilbertTwistCech_vanishing_from_fibres`
(`Hilbert/HilbertTwistCechVanishing.lean`).

Not claimed: degree `0`, any semicontinuity, local freeness of higher direct images, or any
statement without the flatness hypothesis or with the fibre hypothesis at only some primes. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- Positive Čech vanishing is invariant under an isomorphism of schemes `e : Y' ≅ Y`
together with an isomorphism `e^* N ≅ N'`: vanishing for `N'` on the pulled-back cover
`K.affinePullback e.hom` gives vanishing for `N` on `K`, whatever the coefficient rings.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III §4 (the Čech complex
is built from the groups of sections on the finite intersections of the cover, with the
alternating restriction differential, so an isomorphism of ringed spaces and sheaves induces
an isomorphism of Čech complexes). -/
theorem cech_HSucc_subsingleton_of_pullback_iso
    {A B : Type u} [CommRing A] [CommRing B] {Y Y' : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (g' : Y' ⟶ Spec (.of B)) (e : Y' ≅ Y)
    (N : Y.Modules) (N' : Y'.Modules) (φ : (pullback e.hom).obj N ≅ N')
    (K : Y.OrderedAffineCover) (q : ℕ)
    (h : Subsingleton ((toOModulePresheaf g' N').HSucc (K.affinePullback e.hom) q)) :
    Subsingleton ((toOModulePresheaf g N).HSucc K q) :=
  cech_HSucc_subsingleton_of_pullback_iso_aux g g' e N N' φ K q h

/-- The identity instance: with `e = 𝟙`, the statement reads vanishing for `N` off vanishing
for its pullback along the identity on the same cover. -/
example {A : Type u} [CommRing A] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of A)) (N : Y.Modules)
    (K : Y.OrderedAffineCover) (q : ℕ)
    (h : Subsingleton ((toOModulePresheaf g ((pullback (Iso.refl Y).hom).obj N)).HSucc
      (K.affinePullback (Iso.refl Y).hom) q)) :
    Subsingleton ((toOModulePresheaf g N).HSucc K q) :=
  cech_HSucc_subsingleton_of_pullback_iso g g (Iso.refl Y) N _ (Iso.refl _) K q h

/-- The coefficient rings are free: the same scheme and sheaf seen over two different
coefficient maps. -/
example {A B : Type u} [CommRing A] [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of A))
    (g' : Y ⟶ Spec (.of B)) (N : Y.Modules) (K : Y.OrderedAffineCover) (q : ℕ)
    (h : Subsingleton ((toOModulePresheaf g' ((pullback (Iso.refl Y).hom).obj N)).HSucc
      (K.affinePullback (Iso.refl Y).hom) q)) :
    Subsingleton ((toOModulePresheaf g N).HSucc K q) :=
  cech_HSucc_subsingleton_of_pullback_iso g g' (Iso.refl Y) N _ (Iso.refl _) K q h

/-- Positive Čech cohomology of every base change `X ×_R A` of a flat coherent sheaf on a
projective family over a Noetherian ring vanishes, on every ordered affine cover, when the
positive Čech cohomology of every fibre `X ×_R κ(𝔭)` vanishes on every cover.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11 (cohomology
and base change) with Prop. 12.2 (the finite complex of finitely generated free modules
computing the cohomology of every base change); Stacks Project, Tag 01XD (Lemma 30.2.6: on a
cover whose finite intersections are affine, Čech cohomology of a quasi-coherent sheaf is its
cohomology; the cover-independence step on the possibly non-Noetherian `X ×_R A`); Mumford,
Abelian Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press, 2nd ed. 1974, §5,
Corollary 3. -/
theorem projective_flat_HSucc_baseChange_zero_of_fibres
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hfib : ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q)) :
    ∀ (A : Type u) [CommRing A] [Algebra R A]
      [((pullback (Limits.pullback.fst f
        (Scheme.TwoAffineOpenCover.specMap R A))).obj M).IsQuasicoherent]
      (L : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).HSucc L q) :=
  projective_flat_HSucc_baseChange_zero_of_fibres_aux f M hflat hfib

/-- Read at a residue field, the base-change statement returns its own fibre hypothesis
(consistency of the two quantifiers). -/
example {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hfib : ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q))
    (𝔭 : PrimeSpectrum R)
    [((pullback (Limits.pullback.fst f
      (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M).IsQuasicoherent]
    (L : (Limits.pullback f
      (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover) :
    Subsingleton ((toOModulePresheaf
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
      ((pullback (Limits.pullback.fst f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc L 0) :=
  projective_flat_HSucc_baseChange_zero_of_fibres f M hflat hfib _ L 0

/-- Positive Čech cohomology of a flat coherent sheaf on a projective family over a
Noetherian ring vanishes on every ordered affine cover of the total space when the positive
Čech cohomology of every fibre `X ×_R κ(𝔭)` vanishes on every cover.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a) and (b)
(descending induction from the top degree: fibre `H^i = 0` at every point gives
`R^i f_* M ⊗ k(y) = 0`, so `R^i f_* M = 0` by Nakayama) with Prop. 12.2 and Prop. 8.5
(`R^i f_* M` over an affine base is the sheaf of `H^i(X, M)`); Mumford, Abelian Varieties,
Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press, 2nd ed. 1974, §5, Corollary 3. -/
theorem projective_flat_HSucc_zero_of_fibres
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hfib : ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q)) :
    ∀ (L : X.OrderedAffineCover) (q : ℕ),
      Subsingleton ((toOModulePresheaf f M).HSucc L q) :=
  projective_flat_HSucc_zero_of_fibres_aux f M hflat hfib

/-- The statement read at one cover in Čech degree `2` (index `q = 1`); main's
`projective_flat_H1_baseChange_aux` treats degree `0` only. -/
example {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hfib : ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q))
    (L : X.OrderedAffineCover) :
    Subsingleton ((toOModulePresheaf f M).HSucc L 1) :=
  projective_flat_HSucc_zero_of_fibres f M hflat hfib L 1

section Witness

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Positive Čech cohomology of a sheaf on a scheme can be nonzero: `H¹` of `𝒪(-2)` on the
projective line over `ℚ`, on its standard two-chart cover, is not trivial. `𝒪(-2)` is glued from the
reversed square of main's `𝒪(1)` cocycle `ProjSpace.twistingCocycle`. Source: Hartshorne, Algebraic
Geometry, GTM 52, Springer 1977, Ch. III Thm. 5.1(c) at `n = 1` (`H¹(ℙ¹_A, 𝒪(-2))` is free of rank
one over `A`, generated by the class of `(x₀ x₁)⁻¹`; the proof computes it with the Čech complex of
the standard cover), citation not checked against the text. -/
theorem projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton :
    ¬ Subsingleton ((toOModulePresheaf (ProjSpace.π ℚ 1)
      (glueOfCocycle ((ProjSpace.twistingCocycle ℚ 1).mul
        (ProjSpace.twistingCocycle ℚ 1)).reversed)).HSucc (ProjSpace.stdCover ℚ 1) 0) :=
  projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton_aux

/-- The witness read elementwise: two classes in `H¹(ℙ¹_ℚ, 𝒪(-2))` differ. -/
example : ¬ ∀ x y : (toOModulePresheaf (ProjSpace.π ℚ 1)
      (glueOfCocycle ((ProjSpace.twistingCocycle ℚ 1).mul
        (ProjSpace.twistingCocycle ℚ 1)).reversed)).HSucc (ProjSpace.stdCover ℚ 1) 0, x = y :=
  fun h => projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton ⟨h⟩

end Witness

end AlgebraicGeometry.Scheme.Modules
