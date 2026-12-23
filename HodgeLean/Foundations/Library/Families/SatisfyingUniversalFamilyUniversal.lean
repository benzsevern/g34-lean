module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyUniversalProofs

@[expose] public section

/-! # The two universal-property steps of H-mod unit A2u-2P (round 2)

Public statements of step U-loc (`isPullback_of_forall_openImmersion`) and step U-glue
(`exists_classifyingHom`); their bodies are the proofs of
`SatisfyingUniversalFamilyUniversalProofs`. Together with the affine-factor case
(`SatisfyingUniversalFamilyLocal`) they give the universal property of the glued scheme
(`nonempty_pullback_toBase_iso`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- **Step U-loc: a square over `Spec S` is a pullback square if it is one over an affine open
cover.** The square `c, f, q, p` with `c ≫ q = f ≫ p` is a pullback square once every point of
`Spec S` lies in an affine open `Spec φ : Spec R ⟶ Spec S` over which the restricted square is one.
Source: Hartshorne, *Algebraic Geometry* (1977), Thm. II.3.3, Steps 3 and 7 (fibre products are
local on the base and glued from affine pieces; citation not checked against the text); Mathlib
`AlgebraicGeometry.IsZariskiLocalAtTarget` (isomorphisms are local at the target; citation not
checked against the text). -/
theorem isPullback_of_forall_openImmersion {S : Type} [CommRing S] {A G M : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} {c : A ⟶ G} {q : G ⟶ M} {p : Spec (CommRingCat.of S) ⟶ M}
    (w : c ≫ q = f ≫ p)
    (H : ∀ x : Spec (CommRingCat.of S), ∃ (R : Type) (_ : CommRing R) (φ : S →+* R),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
      ∃ (A' : Scheme.{0}) (f' : A' ⟶ Spec (CommRingCat.of R)) (c' : A' ⟶ A),
        IsPullback c' f' f (Spec.map (CommRingCat.ofHom φ)) ∧
        IsPullback (c' ≫ c) f' q (Spec.map (CommRingCat.ofHom φ) ≫ p)) :
    IsPullback c f q p :=
  isPullback_of_forall_openImmersion_aux w H

/-- **Step U-glue: the classifying morphism into the glued scheme.** For an object `X` over `S`
there is a morphism `c : X.A ⟶ glued` over the classifying point of `X` which restricts, over every
affine piece of the base, to the base-change morphism into the piece over an affine open `U` of `M`
followed by its inclusion into the glued scheme. Source: Mathlib
`AlgebraicGeometry.Scheme.Cover.glueMorphisms` (checked against Mathlib source); FLT port of
anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (rigidity, checked
against source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not
checked against the text). -/
theorem exists_classifyingHom {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    ∃ c : X.val.A ⟶ (gluingData hn hQ hn' hM).glued,
      c ≫ (gluingData hn hQ hn' hM).toBase = X.val.f ≫ (pt S s X).1 ∧
      ∀ (R : Type) [CommRing R] (φ : S →+* R) (U : M.affineOpens) (ψ : Γ(M, U.1) →+* R),
        Spec.map (CommRingCat.ofHom φ) ≫ (pt S s X).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec →
        ∀ (X' : PolarisedAbelianScheme g d n R) (c' : X'.A ⟶ X.val.A)
          (e : X'.A ⟶ (piece hM U).val.A),
          IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) X.val X' c' →
          IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ψ)) (piece hM U).val X' e →
          c' ≫ c = e ≫ colimit.ι (gluingData hn hQ hn' hM).functor U :=
  exists_classifyingHom_aux hn hQ hn' hM S s X

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
