module

public import HodgeLean.Foundations.Library.Families.ComponentOpens
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Families.ForgetFrameCoverSmoothComp
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit

/-! # A2-W, S1 and S2: the small-lift conditions and the target statements (definitions)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ smooth).

- `SatisfyingHasSmallLifts` (S1-G): objects satisfying `Q` lift along small surjections of Artinian local
  `ℂ`-algebras with residue field `ℂ`.
- `AbelianSmallLifts` (S1-Z1): the C-chain output at `O = ℤ`, a smooth proper lift with a lift of the line bundle.
- Nine target statements as `Prop`s, each filled by an statement in `ThetaModuliSmooth.lean`: the Artinian criterion
  (S1-L2), theta type of a small lift (S1-D1), the polarised abelian scheme from an abelian lift (S1-D2p), uniqueness
  of fine moduli (S1-F), smooth algebra lifts (S1-C1a, S1-C1b), abelian scheme and line bundle lifts (S1-A1, S1-A2)
  and vanishing of the polarization's higher Čech cohomology (S1-C4a).
- The C-chain inside S1-A1, S1-A2 and S1-D2p, over an abstract coefficient presheaf: the data `SmallLift`,
  `SmallLift.IsTwist`, `DerivationCoefficient`, `IdealCoefficient`, `LineBundleObstructionData`, and fifteen more
  target statements (S1-C1c to S1-C1g, S1-C2a to S1-C2c, S1-C3a to S1-C3d, S1-C4b), each also filled by an statement in
  `ThetaModuliSmooth.lean`. The forget-frame map is treated in `ForgetFrameEtale*.lean`. These are generic library
  definitions; the W4 line reuses them.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- S1-L2 target (= W4-L2 target): small Artinian lifting at a closed point gives a formally smooth stalk map.
`[Nontrivial T]` added to the small-lift binders ([Lan]'s category `C_Λ`: `T` local Artinian), since at `T = 0` the
hypotheses hold vacuously. Source: Sernesi, *Deformations of Algebraic Schemes* (2006), Prop. 2.2.5(i) and Thm. C.4
(checked against source); Mathlib `AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff`. -/
def formallySmooth_stalkMap_of_forall_small_lift_target : Prop :=
  ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFinitePresentation f] (x : X),
    IsClosed ({x} : Set X) →
    (∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
      [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
      Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
      RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
      ∀ y : Spec (CommRingCat.of T) ⟶ X,
        y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) → (∀ p, y p = x) →
        ∃ z : Spec (CommRingCat.of T') ⟶ X,
          z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) ∧
            Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ z = y) →
    (f.stalkMap x).hom.FormallySmooth

/-- S1-G Defs: objects satisfying `Q` lift along small surjections of Artinian local `ℂ`-algebras with residue field
`ℂ`. `[Nontrivial T]` added to the small-lift binders ([Lan]'s category `C_Λ`: `T` local Artinian), since at `T = 0`
the hypotheses hold vacuously. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021),
§2.2.4, Prop. 2.2.4.4 (small surjections in `C`, checked against source); FLT port at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsPullback`. -/
def SatisfyingHasSmallLifts (g d n : ℕ)
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop) : Prop :=
  ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
    RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ u : PolarisedAbelianScheme.Satisfying g d n Q T, ∃ u' : PolarisedAbelianScheme.Satisfying g d n Q T',
      PolarisedAbelianScheme.Satisfying.IsPullback (π : T' →+* T) u' u

/-- S1-C output (geometric input, Lan Prop. 2.2.4.9 with the proof of Prop. 2.2.4.4 at `O = ℤ`, the C-chain of the
W4 route note §4.2): the underlying abelian scheme over `T` has a smooth proper lift to `T'` to which the line bundle
lifts.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.1, Prop. 2.2.4.4 and
Cor. 2.2.4.5 (checked against source). -/
def AbelianSmallLifts (g d n : ℕ) : Prop :=
  ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
    RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n T),
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (gY : X.A ⟶ Y),
      CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) ∧
        Smooth fY ∧ IsProper fY ∧
        ∃ polY : Y.Modules, Scheme.Modules.IsInvertible polY ∧
          Nonempty ((Scheme.Modules.pullback gY).obj polY ≅ X.pol)

/-- S1-D1 target (= W4-D1 target, O-free): the theta-type condition passes to a small Artinian lift.
`[Nontrivial T]` added to the small-lift binders ([Lan]'s category `C_Λ`: `T` local Artinian), since at `T = 0` the
hypotheses hold vacuously. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Remark
1.3.2.17 and Cor. 1.3.1.12 (citation not checked against the text); Mumford, "On the equations defining abelian
varieties I", Invent. Math. 1 (1966), §1 (citation not checked against the text). -/
def thetaTypeLocally_of_small_lift_target : Prop :=
  ∀ {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ (X' : PolarisedAbelianScheme g (N + 1) n T') (X : PolarisedAbelianScheme g (N + 1) n T)
      (c : X.A ⟶ X'.A),
    SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom (π : T' →+* T))) X' X c →
    PolarisedAbelianScheme.ThetaTypeLocally δ T X →
    PolarisedAbelianScheme.ThetaTypeLocally δ T' X'

/-- S1-D2p target (the polarised-abelian-scheme half of W4-D2r, shared: W4-D2r is this plus the lift of the
`O`-action): from a smooth proper lift with a lift of the line bundle, a polarised abelian scheme over `T'` of
which `X` is the pullback. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Lemma
2.2.2.1, Cor. 2.2.2.2 and Prop. 2.2.2.5 (citation not checked against the text); Sernesi, *Deformations of
Algebraic Schemes* (2006), Thm. 4.2.5 (citation not checked against the text). `[Nontrivial T]` added; at `T = 0`
the hypotheses hold over the empty scheme while no polarised abelian scheme of level 0 exists (falsifier F-D2p-0,
`ThetaModuliSmoothChecks`). -/
def polarisedAbelianScheme_lift_of_abelian_lift_target : Prop :=
  ∀ {g d n : ℕ} (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n T) (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T'))
      (gY : X.A ⟶ Y),
    CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) →
    Smooth fY → IsProper fY →
    ∀ (polY : Y.Modules), Scheme.Modules.IsInvertible polY →
    Nonempty ((Scheme.Modules.pullback gY).obj polY ≅ X.pol) →
    ∃ X' : PolarisedAbelianScheme g d n T', PolarisedAbelianScheme.IsPullback (π : T' →+* T) X' X

/-- S1-F target (Yoneda on affine schemes): two fine moduli schemes over `ℂ` of the same functor are
isomorphic over `ℂ`. The hypothesis that `Q` is stable under `PolarisedAbelianScheme.IsPullback` is added, in the
binder shape of `PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso` (the pullback of a point must again
satisfy `Q` for the two functors of points to be compared along ring maps); `Q` stays general. Source:
Eisenbud–Harris, *The Geometry of Schemes*, GTM 197 (2000), §VI.1 (a scheme is determined by its functor of points
on affine schemes; citation not checked against the text); FLT port at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli`. -/
def satisfying_isFineModuli_unique_target : Prop :=
  ∀ {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop},
    (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u') →
    ∀ {M M₀ : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)} {πM₀ : M₀ ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    {pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM₀},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt →
    PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M₀ πM₀ pt₀ →
    ∃ e : M ≅ M₀, e.hom ≫ πM₀ = πM

/-- S1-C1a target (= W4-C1a text, W4 route note Appendix A.1): a smooth algebra over `T' ⧸ I` (`I² = 0`) lifts to a
smooth `T'`-algebra. Source: Grothendieck, SGA 1 (1971), Exp. III, §6 (smooth affine schemes lift over a nilpotent
thickening; citation not checked against the text) -/
def exists_smooth_lift_of_smooth_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀],
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B), Algebra.Smooth T' B ∧
      Nonempty ((T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] B₀)

/-- S1-C1b target (= W4-C1b text): two smooth lifts of one algebra over `T' ⧸ I` (`I² = 0`) are isomorphic over
`T'`, compatibly with the identification of their reductions.
Source: Sernesi, *Deformations of Algebraic Schemes* (2006), Thm. 1.2.4 (smooth algebras are rigid; checked against
source); Grothendieck, SGA 1 (1971), Exp. III, §6 (citation not checked against the text) -/
def smoothLift_nonempty_algEquiv_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ {B B' : Type} [CommRing B] [CommRing B'] [Algebra T' B] [Algebra T' B']
      [Algebra.Smooth T' B] [Algebra.Smooth T' B']
      (e : (T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] (T' ⧸ I) ⊗[T'] B'),
    ∃ f : B ≃ₐ[T'] B', ∀ x : B, e (1 ⊗ₜ x) = 1 ⊗ₜ f x

/-- S1-A1 target ([Lan] Prop. 2.2.4.1, abelian schemes lift; sub-steps W4-C1c…C1g, C2a…C2c of the W4 route
note §4.2): the underlying abelian scheme has a smooth proper lift along a small Artinian surjection.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.1 (checked against
source), rows W4-C1c to W4-C2c. -/
def abelianScheme_smallLift_target (g d n : ℕ) : Prop :=
  ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
    RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n T),
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (gY : X.A ⟶ Y),
      CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) ∧
        Smooth fY ∧ IsProper fY

/-- S1-A2 target ([Lan] Prop. 2.2.4.4 and Cor. 2.2.4.5, the polarization lifts on a modified lift; sub-steps
W4-C3a…C3e): if the abelian scheme lifts, some lift carries a lift of the line bundle.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.4 and Cor. 2.2.4.5
(checked against source), rows W4-C3a to W4-C3e. -/
def lineBundle_smallLift_target (g d n : ℕ) : Prop :=
  ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
    RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n T),
    (∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (gY : X.A ⟶ Y),
      CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) ∧
        Smooth fY ∧ IsProper fY) →
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (gY : X.A ⟶ Y),
      CategoryTheory.IsPullback gY X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))) ∧
        Smooth fY ∧ IsProper fY ∧
        ∃ polY : Y.Modules, Scheme.Modules.IsInvertible polY ∧
          Nonempty ((Scheme.Modules.pullback gY).obj polY ≅ X.pol)

/-- S1-C4a target (Mumford, *Abelian Varieties* (1970), §16 vanishing theorem, citation not checked against the
text; input of S1-D2p): the higher Čech cohomology of the polarization of a polarised abelian variety over `ℂ`
vanishes. Source: Mumford, *Abelian Varieties* (1970), §16, vanishing theorem (citation not checked against the
text); FLT port at 6e837e75,
`AlgebraicGeometry.Polarisation.H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit` (the `Pic⁰` case). -/
def polarisation_HSucc_subsingleton_target : Prop :=
  ∀ {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (𝒰 : X.A.OrderedAffineCover) (i : ℕ),
    Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)

/-- A smooth lift of `X₀` (over `T' ⧸ I`) to `T'`, with its pullback square. Source: Lan, *Arithmetic
compactifications of PEL-type Shimura varieties* (2021), §2.1.2, Prop. 2.1.2.2 (citation not checked against the
text). -/
structure SmallLift {T' : Type} [CommRing T'] (I : Ideal T') {X₀ : Scheme.{0}}
    (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))) : Type 1 where
  Y : Scheme.{0}
  fY : Y ⟶ Spec (CommRingCat.of T')
  gY : X₀ ⟶ Y
  isPullback : CategoryTheory.IsPullback gY f₀ fY (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  smooth : Smooth fY

/-- C Defs: `Z'` is `Z` with its identification precomposed by `a : X₀ ⟶ X₀`; with `a = 𝟙` this is isomorphism of
lifts. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), §2.1.2, Prop. 2.1.2.2
(citation not checked against the text). -/
def SmallLift.IsTwist {T' : Type} [CommRing T'] {I : Ideal T'} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))} (a : X₀ ⟶ X₀) (Z Z' : SmallLift I f₀) : Prop :=
  ∃ e : Z.Y ≅ Z'.Y, e.hom ≫ Z'.fY = Z.fY ∧ a ≫ Z.gY ≫ e.hom = Z'.gY

/-- S1-C1c (= W4-C1c; Defs + Prop, proof): the sections of `D` over an affine open `U` are
`Der_{T' ⧸ I}(Γ(U), Γ(U) ⊗ I)`, compatibly with restriction.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.2.2 -/
structure DerivationCoefficient {T' : Type} [CommRing T'] (I : Ideal T') {X₀ : Scheme.{0}}
    (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))) (D : OModulePresheaf f₀) where
  φ : ∀ U : X₀.affineOpens, letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U.1
    D.obj U.1 ≃ₗ[T' ⧸ I] Derivation (T' ⧸ I) Γ(X₀, U.1) (Γ(X₀, U.1) ⊗[T' ⧸ I] I.Cotangent)
  φ_res : ∀ (U U' : X₀.affineOpens) (h : U.1 ≤ U'.1) (x : D.obj U'.1) (a : Γ(X₀, U'.1)),
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U.1
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U'.1
    φ U (D.res h x) (Scheme.TwoAffineOpenCover.restrictAlgHom f₀ h a) =
      TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom f₀ h).toLinearMap LinearMap.id (φ U' x a)

/-- S1-C1c target (W4-C1c `derivationPresheaf`, `derivationPresheaf_isQuasicoherent`): a quasi-coherent coefficient
presheaf exists (the sheaf `Hom(Ω_{X₀/T}, O ⊗ I)`). Source: Hartshorne, *Algebraic Geometry* (1977), §II.8 (the
sheaf of relative differentials is quasi-coherent; citation not checked against the text) -/
def derivationCoefficient_exists_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T') {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I)))
    [LocallyOfFinitePresentation f₀],
    ∃ D : OModulePresheaf f₀, Nonempty (DerivationCoefficient I f₀ D) ∧ D.IsQuasicoherent

/-- S1-C1d target (W4-C1d, [Lan] Prop. 2.1.2.2, obstruction half): the obstruction to a smooth lift of a smooth
separated `X₀` lies in the ordered-Čech `Ȟ²` of `D` (`HSucc 𝒰 1`); if that group is zero, a lift exists.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.2.2, obstruction half -/
def smallLift_nonempty_of_HSucc_one_subsingleton_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))) [Smooth f₀] [IsSeparated f₀]
      (𝒰 : X₀.OrderedAffineCover) (D : OModulePresheaf f₀), DerivationCoefficient I f₀ D →
    Subsingleton (D.HSucc 𝒰 1) → Nonempty (SmallLift I f₀)

/-- S1-C1e target (W4-C1e `smallLift_isProper`): a lift of a proper `X₀` is proper (nilpotent thickening).
Source: Grothendieck, EGA II (1961), §5.4 (proper morphisms; a nilpotent thickening does not change the underlying
space; citation not checked against the text) -/
def smallLift_isProper_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))), IsProper f₀ →
    ∀ Z : SmallLift I f₀, IsProper Z.fY

/-- S1-C1f target (W4-C1f `smallLift_torsor`, [Lan] Prop. 2.1.2.2, torsor half): when a lift exists, the isomorphism
classes of lifts form a torsor under the ordered-Čech `Ȟ¹` of `D` (`HSucc 𝒰 0`).
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.2.2, torsor half -/
def smallLift_torsor_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))) [Smooth f₀] [IsSeparated f₀]
      (𝒰 : X₀.OrderedAffineCover) (D : OModulePresheaf f₀), DerivationCoefficient I f₀ D →
    Nonempty (SmallLift I f₀) →
    ∃ (P : Type 1) (_ : AddTorsor (D.HSucc 𝒰 0) P) (cls : SmallLift I f₀ → P),
      Function.Surjective cls ∧ ∀ Z Z' : SmallLift I f₀, cls Z = cls Z' ↔ SmallLift.IsTwist (𝟙 X₀) Z Z'

/-- S1-C1g target, first statement (W4-C1g, product half): lifts of `X₀` and `X₁` give a lift of `X₀ ×_T X₁`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), §2.1.2 (citation not checked
against the text). -/
def smallLift_prod_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T') {X₀ X₁ : Scheme.{0}}
    (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))) (f₁ : X₁ ⟶ Spec (CommRingCat.of (T' ⧸ I))),
    SmallLift I f₀ → SmallLift I f₁ → Nonempty (SmallLift I (pullback.fst f₀ f₁ ≫ f₀))

/-- S1-C1g target, second statement (W4-C1g, twist half): an automorphism of `X₀` over `T` twists every lift.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), §2.1.2 (citation not checked
against the text). -/
def smallLift_twist_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T') {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I)))
    (a : X₀ ⟶ X₀), IsIso a → a ≫ f₀ = f₀ → ∀ Z : SmallLift I f₀, ∃ Z' : SmallLift I f₀, SmallLift.IsTwist a Z Z'

/-- S1-C2a target (W4-C2a, [Lan] Lemma 2.1.5.11): on an abelian scheme over a local `T' ⧸ I`, `D` is
`(O ⊗ I)^g` (`Der ≅ O ⊗ Lie`), compatibly with restriction.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Lemma 2.1.5.11 -/
def derivationCoefficient_abelian_trivial_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] (I : Ideal T') [IsLocalRing (T' ⧸ I)]
    (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (D : OModulePresheaf X.f), DerivationCoefficient I X.f D →
    ∃ ψ : ∀ U : X.A.affineOpens, letI := Scheme.TwoAffineOpenCover.algebraOfHom X.f U.1
      D.obj U.1 ≃ₗ[T' ⧸ I] (Fin g → Γ(X.A, U.1) ⊗[T' ⧸ I] I.Cotangent),
      ∀ (U U' : X.A.affineOpens) (h : U.1 ≤ U'.1) (x : D.obj U'.1),
        letI := Scheme.TwoAffineOpenCover.algebraOfHom X.f U.1
        letI := Scheme.TwoAffineOpenCover.algebraOfHom X.f U'.1
        ψ U (D.res h x) = fun i ↦
          TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.f h).toLinearMap LinearMap.id (ψ U' x i)

/-- S1-C2b target (Mumford, GIT (1965) Ch. 6 §1, rigidity, citation not checked against the text; used in D2p): a
proper lift of an abelian scheme over a local Artinian `T'` carries a commutative relative group law. Source:
Mumford, *Geometric Invariant Theory* (1965), Ch. 6 §1 (rigidity; citation not checked against the text) -/
def smallLift_relativeGroupLaw_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f), IsProper Z.fY →
    ∃ L' : RelativeGroupLaw T' Z.fY, L'.IsCommutative

/-- S1-C2c target (W4-C2c, [Lan] Prop. 2.2.4.1, l.8133-8150: `o(A) = 0`): the underlying scheme of an abelian scheme
over `T' ⧸ I` lifts along a small extension (`I · 𝔪 = 0`, residue field `ℂ`). S1-A1 is this along `T ≅ T' ⧸ ker π`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.1 (checked against
source) -/
def abelianScheme_smallLift_nonempty_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [Algebra ℂ T'] (I : Ideal T'),
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
    I * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ X : PolarisedAbelianScheme g d n (T' ⧸ I), Nonempty (SmallLift I X.f)

/-- Definitions: the sections of `E` over an affine open `U` are `Γ(U) ⊗ I`, compatibly with restriction
(`E = O ⊗ I`). Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.5.3
(citation not checked against the text). -/
structure IdealCoefficient {T' : Type} [CommRing T'] (I : Ideal T') {X₀ : Scheme.{0}}
    (f₀ : X₀ ⟶ Spec (CommRingCat.of (T' ⧸ I))) (E : OModulePresheaf f₀) where
  φ : ∀ U : X₀.affineOpens, letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U.1
    E.obj U.1 ≃ₗ[T' ⧸ I] Γ(X₀, U.1) ⊗[T' ⧸ I] I.Cotangent
  φ_res : ∀ (U U' : X₀.affineOpens) (h : U.1 ≤ U'.1) (x : E.obj U'.1),
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U.1
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U'.1
    φ U (E.res h x) =
      TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom f₀ h).toLinearMap LinearMap.id (φ U' x)

/-- S1-C3a target (W4-C3a, [Lan] Prop. 2.1.5.3): the obstruction to lifting the line bundle `X.pol` to a lift `Z`
lies in `Ȟ²(O ⊗ I)`; if that group is zero, it lifts.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.5.3 -/
def lineBundle_lift_of_HSucc_one_subsingleton_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n (T' ⧸ I)) [IsSeparated X.f] (𝒰 : X.A.OrderedAffineCover)
      (E : OModulePresheaf X.f), IdealCoefficient I X.f E → ∀ Z : SmallLift I X.f,
    Subsingleton (E.HSucc 𝒰 1) →
    ∃ polY : Z.Y.Modules, Scheme.Modules.IsInvertible polY ∧
      Nonempty ((Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)

/-- Definitions (Lan Prop. 2.1.5.3 with the torsor of C1f): the classes of lifts as a torsor under `Ȟ¹(D)`, the
line-bundle obstruction on classes, and its change under the action (`o(L; m + Ã) = o(L; Ã) + d_L(m)`). Source: Lan,
*Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.5.3 (citation not checked against the
text). -/
structure LineBundleObstructionData {g d n : ℕ} {T' : Type} [CommRing T'] (I : Ideal T')
    (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (𝒰 : X.A.OrderedAffineCover) (D E : OModulePresheaf X.f) where
  P : Type 1
  torsor : AddTorsor (D.HSucc 𝒰 0) P
  cls : SmallLift I X.f → P
  cls_surjective : Function.Surjective cls
  cls_eq_iff : ∀ Z Z' : SmallLift I X.f, cls Z = cls Z' ↔ SmallLift.IsTwist (𝟙 X.A) Z Z'
  ob : P → E.HSucc 𝒰 1
  dL : D.HSucc 𝒰 0 →ₗ[T' ⧸ I] E.HSucc 𝒰 1
  ob_vadd : ∀ (m : D.HSucc 𝒰 0) (p : P), ob (letI := torsor; m +ᵥ p) = ob p + dL m
  ob_eq_zero_iff : ∀ Z : SmallLift I X.f, ob (cls Z) = 0 ↔
    ∃ polY : Z.Y.Modules, Scheme.Modules.IsInvertible polY ∧
      Nonempty ((Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)

/-- S1-C3b target (W4-C3b `lineBundleObstruction_twist`): the data exist once a lift exists.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.1.5.3 -/
def lineBundleObstruction_twist_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n (T' ⧸ I)) [Smooth X.f] [IsSeparated X.f] (𝒰 : X.A.OrderedAffineCover)
      (D E : OModulePresheaf X.f), DerivationCoefficient I X.f D → IdealCoefficient I X.f E →
    Nonempty (SmallLift I X.f) → Nonempty (LineBundleObstructionData I X 𝒰 D E)

/-- S1-C3c target, first statement (W4-C3c, [Lan] Prop. 2.1.5.14; Mumford, *Abelian Varieties* (1970) §13, citation
not checked against the text): `dim Ȟ¹(A, O) = g` over `ℂ`. Source: Lan, *Arithmetic compactifications of PEL-type
Shimura varieties* (2021), Prop. 2.1.5.14; Mumford, *Abelian Varieties* (1970), §13 (citation not checked against the
text) -/
def finrank_HSucc_zero_unit_target : Prop :=
  ∀ {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (𝒰 : X.A.OrderedAffineCover),
    Module.finrank ℂ ((OModulePresheaf.unit X.f).HSucc 𝒰 0) = g

/-- S1-C3c target, second statement (W4-C3c): `Ȟ²(A, O) ≅ ∧² Ȟ¹(A, O)` over `ℂ`.
Source: Mumford, *Abelian Varieties* (1970), §13 (citation not checked against the text) -/
def HSucc_one_unit_exterior_target : Prop :=
  ∀ {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (𝒰 : X.A.OrderedAffineCover),
    Nonempty ((OModulePresheaf.unit X.f).HSucc 𝒰 1 ≃ₗ[ℂ] ⋀[ℂ]^2 ((OModulePresheaf.unit X.f).HSucc 𝒰 0))

/-- `dL_surjective` ([Lan] Cor. 2.1.5.15, Prop. 2.1.5.13): in characteristic `0` (`dλ` an isomorphism), the data can be
taken with `d_L` onto. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Cor. 2.1.5.15
and Prop. 2.1.5.13 (citation not checked against the text). `[Nontrivial (T' ⧸ I)]` is needed: at `I = ⊤` both the
empty scheme and `Spec ℂ` are small lifts (falsifier in `ThetaModuliSmoothChecks`). -/
def lineBundleObstruction_dL_surjective_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [Algebra ℂ T'] (I : Ideal T')
    [Nontrivial (T' ⧸ I)],
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
    I * IsLocalRing.maximalIdeal T' = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n (T' ⧸ I)) [Smooth X.f] [IsSeparated X.f] (𝒰 : X.A.OrderedAffineCover)
      (D E : OModulePresheaf X.f), DerivationCoefficient I X.f D → IdealCoefficient I X.f E →
    Nonempty (SmallLift I X.f) →
    ∃ O : LineBundleObstructionData I X 𝒰 D E, Function.Surjective O.dL

/-- S1-C4b target (W4-C4b, EGA IV 8.11.5, citation not checked against the text; inside S1-D2p): on a proper lift
with a lift of the line bundle, the lifted bundle still gives a closed immersion by sections once the higher Čech
cohomology of `X.pol` vanishes. Source: Grothendieck, EGA IV₃ (1966), §8.11, 8.11.5 (citation not checked against
the text) -/
def closedImmersionBySections_of_small_lift_target : Prop :=
  ∀ {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f), IsProper Z.fY →
    ∀ polY : Z.Y.Modules, Scheme.Modules.IsInvertible polY →
    Nonempty ((Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol) →
    (∀ (𝒰 : X.A.OrderedAffineCover) (i : ℕ), Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)) →
    Scheme.Modules.ClosedImmersionBySections polY Z.fY

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
