module

public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreGenerationProofs
public import HodgeLean.Foundations.Library.BaseChange.LineCoherence

/-! # Relative generation from residue fibres

Implication from fibrewise generation and vanishing fibre `H¹` to relative generation: for an
affine scheme `S` with Noetherian ring of global sections, a morphism `g : X ⟶ S` projective
over `Spec Γ(S, ⊤)`, and a quasicoherent sheaf `M` of finite type with `Γ(S, ⊤)`-flat sections
on every affine open, three one-step statements give surjectivity of the counit
`g^* g_* M → M` from its surjectivity on every residue fibre.

* `pushforwardBaseChangeMap_residue_isIso_of_fibre_H1`: vanishing of the first Čech cohomology
  of the fibre module at every point makes the base-change map
  `(S.fromSpecResidueField y)^* g_* M → (gf y)_* (af y)^* M` an isomorphism at every point.
* `pullback_counit_epi_of_baseChange_epi`: for any commuting square, if the base-change map
  and the counit of the lower morphism at the pulled-back module are epimorphisms, then the
  counit of the upper morphism, pulled back along the top arrow, is one.
* `epi_of_residueFibre_pullback_epi`: a morphism of quasicoherent sheaves into a sheaf of
  finite type is an epimorphism when its pullback to every residue fibre is one (Nakayama).

The fibres are given by any family of cartesian squares over the maps `Spec κ(y) ⟶ S`, as in
unit 5 (`ResidueFibreSections`), so that a consumer's own fibres can be used without transport. Its
consumer is step 4 of `uniformHilbertTwistKernelDegree`; the
compiled application at that statement is
`HodgeLean.Foundations.Library.Hilbert.hilbertTwistKernel_counit_epi_from_fibres`
(`Hilbert/HilbertTwistKernelGeneration.lean`).

Not claimed: base change in positive degrees, local freeness of `g_* M`, any statement on a
non-affine base, the converse implications, or any statement with the fibre hypotheses at only
some points, without flatness, or into a sheaf not of finite type. -/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- Degree-zero cohomology and base change at a residue point, as an isomorphism of sheaves.
Let `S` be affine with `Γ(S, ⊤)` Noetherian, `g : X ⟶ S` projective over `Spec Γ(S, ⊤)`, and
`M` quasicoherent of finite type with `Γ(S, ⊤)`-flat sections on every affine open. For every
point `y` let `Xf y` be a fibre of `g` over `Spec κ(y)` (a cartesian square `sq y`) and `Mf y`
a module isomorphic to the pullback of `M`. If the first Čech cohomology of `Mf y` over `κ(y)`
vanishes on every ordered affine cover of `Xf y`, at every point `y`, then at every point the
base-change map `(S.fromSpecResidueField y)^* g_* M ⟶ (gf y)_* (af y)^* M` is an isomorphism.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a)-(b)
(with `i = 1`, then `i = 0`: fibre `H¹ = 0` everywhere makes `φ⁰(y) : R⁰g_* M ⊗ k(y) →
H⁰(X_y, M_y)` an isomorphism; the order of the argument checked against source in Hartshorne,
Deformation Theory, GTM 257, Springer 2010, proof of Prop. 25.3) and Prop. 8.5; Stacks
Project, Tag 02KE (the base-change map), citation not checked against the text. -/
theorem pushforwardBaseChangeMap_residue_isIso_of_fibre_H1
    {S X : Scheme.{0}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (Xf : S → Scheme.{0}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (Mf : ∀ y, (Xf y).Modules) (φ : ∀ y, Nonempty ((pullback (af y)).obj M ≅ Mf y))
    (hfib : ∀ (y : S) (K : (Xf y).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y) (gf y) (Mf y)).HSucc K 0))
    (y : S) :
    IsIso (pushforwardBaseChangeMap g (gf y) (af y) (S.fromSpecResidueField y) (sq y).w.symm M) :=
  pushforwardBaseChangeMap_residue_isIso_of_fibre_H1_aux g M hflat Xf gf af sq Mf φ hfib y

/-- The family of fibres can always be taken to be the canonical one: the fibre products
`pullback g (S.fromSpecResidueField y)` with their projections and the pulled-back module meet
the binders `sq` and `φ`, so the statement applies with only `hfib` to check. -/
example {S X : Scheme.{0}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (hfib : ∀ (y : S) (K : (Limits.pullback g (S.fromSpecResidueField y)).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y)
        (Limits.pullback.snd g (S.fromSpecResidueField y))
        ((pullback (Limits.pullback.fst g (S.fromSpecResidueField y))).obj M)).HSucc K 0))
    (y : S) :
    IsIso (pushforwardBaseChangeMap g (Limits.pullback.snd g (S.fromSpecResidueField y))
      (Limits.pullback.fst g (S.fromSpecResidueField y)) (S.fromSpecResidueField y)
      (IsPullback.of_hasPullback g (S.fromSpecResidueField y)).w.symm M) :=
  pushforwardBaseChangeMap_residue_isIso_of_fibre_H1 g M hflat
    (fun y => Limits.pullback g (S.fromSpecResidueField y))
    (fun y => Limits.pullback.snd g (S.fromSpecResidueField y))
    (fun y => Limits.pullback.fst g (S.fromSpecResidueField y))
    (fun y => IsPullback.of_hasPullback g (S.fromSpecResidueField y))
    (fun y => (pullback (Limits.pullback.fst g (S.fromSpecResidueField y))).obj M)
    (fun _ => ⟨Iso.refl _⟩) hfib y

/-- The counit square of a commuting square `p' ≫ b = a ≫ p`: the pullback along `a` of the counit `p^* p_* M ⟶ M` is an
epimorphism when the base-change map `b^* p_* M ⟶ p'_* a^* M` and the counit `p'^* p'_* (a^* M) ⟶ a^* M` are
epimorphisms. Source: Stacks Project, Cohomology of Sheaves, Remark 20.28.3 (Tag 08HY: the base-change map as the
adjoint transpose of the pulled-back counit), checked against source; Mac Lane, Categories for the Working
Mathematician, GTM 5, 2nd ed., Springer 1998, Ch. IV §1, Theorem 1 (a morphism and its adjoint transpose determine each
other through the counit), citation not checked against the text. -/
theorem pullback_counit_epi_of_baseChange_epi {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules)
    (hβ : Epi (pushforwardBaseChangeMap p p' a b w M))
    (hε : Epi ((pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M))) :
    Epi ((pullback a).map ((pullbackPushforwardAdjunction p).counit.app M)) :=
  pullback_counit_epi_of_baseChange_epi_aux p p' a b w M hβ hε

/-- An isomorphism of base change, such as the one given by
`pushforwardBaseChangeMap_residue_isIso_of_fibre_H1`, supplies the hypothesis `hβ`. -/
example {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules)
    [IsIso (pushforwardBaseChangeMap p p' a b w M)]
    [Epi ((pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M))] :
    Epi ((pullback a).map ((pullbackPushforwardAdjunction p).counit.app M)) :=
  pullback_counit_epi_of_baseChange_epi p p' a b w M inferInstance inferInstance

/-- Fibrewise Nakayama for epimorphisms. Let `g : X ⟶ S` be a morphism of schemes and, for every
point `y` of `S`, let `af y : Xf y ⟶ X` be the top arrow of a cartesian square over
`S.fromSpecResidueField y`. A morphism `φ : M ⟶ N` of quasicoherent sheaves of modules with `N` of
finite type is an epimorphism if its pullback along every `af y` is one. Source: Atiyah-Macdonald,
Introduction to Commutative Algebra, Addison-Wesley 1969, Prop. 2.6 and Cor. 2.7 (Nakayama),
citation not checked against the text; Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II
Exercise 5.6(a) (the support of a sheaf of finite type) and Ch. III proof of Thm. 12.11 (Nakayama on
the fibres), citation not checked against the text. -/
theorem epi_of_residueFibre_pullback_epi {S X : Scheme.{u}} (g : X ⟶ S)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType] (φ : M ⟶ N)
    (Xf : S → Scheme.{u}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (h : ∀ y, Epi ((pullback (af y)).map φ)) : Epi φ :=
  epi_of_residueFibre_pullback_epi_aux g φ Xf gf af sq h

/-- The hypotheses are met: for the identity of `N` and the canonical fibre products, every
pullback of `φ` is an identity. -/
example {S X : Scheme.{u}} (g : X ⟶ S) (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType] :
    Epi (𝟙 N) :=
  epi_of_residueFibre_pullback_epi g (𝟙 N)
    (fun y => Limits.pullback g (S.fromSpecResidueField y))
    (fun y => Limits.pullback.snd g (S.fromSpecResidueField y))
    (fun y => Limits.pullback.fst g (S.fromSpecResidueField y))
    (fun y => IsPullback.of_hasPullback g (S.fromSpecResidueField y))
    (fun y => by simp only [CategoryTheory.Functor.map_id]; infer_instance)

/-- The conclusion is not automatic for maps into a quasicoherent sheaf of finite type: on
`Spec ℂ`, the structure sheaf is quasicoherent and of finite type, and the zero endomorphism of
it is not an epimorphism (an epimorphic zero map would make `𝟙 = 0`, so `1 = 0` in
`Γ(Spec ℂ, ⊤)`). -/
example :
    (HodgeLean.Foundations.Curves.Picard.LineBundles.unit
        (Spec (CommRingCat.of ℂ))).IsQuasicoherent ∧
      (HodgeLean.Foundations.Curves.Picard.LineBundles.unit
        (Spec (CommRingCat.of ℂ))).IsFiniteType ∧
      ¬ Epi (0 : HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (CommRingCat.of ℂ)) ⟶
        HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (CommRingCat.of ℂ))) := by
  refine ⟨HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent _,
    HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isFiniteType _, ?_⟩
  have key : ∀ (M : (Spec (CommRingCat.of ℂ)).Modules) (x : Γ(M, ⊤)), Epi (0 : M ⟶ M) →
      x = 0 := by
    intro M x hE
    have h1 : 𝟙 M = 0 :=
      (cancel_epi (0 : M ⟶ M)).1 (Limits.zero_comp.trans Limits.zero_comp.symm)
    have h2 : (𝟙 M :).app ⊤ = (0 : M ⟶ M).app ⊤ := by rw [h1]
    rw [Hom.id_app, Hom.zero_app] at h2
    exact congrArg (fun f : Γ(M, ⊤) ⟶ Γ(M, ⊤) => f.hom x) h2
  intro hE
  haveI : Nonempty (⊤ : (Spec (CommRingCat.of ℂ)).Opens) :=
    ⟨⟨IsLocalRing.closedPoint ℂ, trivial⟩⟩
  exact one_ne_zero (α := Γ(Spec (CommRingCat.of ℂ), ⊤))
    (key _ (show Γ(HodgeLean.Foundations.Curves.Picard.LineBundles.unit
      (Spec (CommRingCat.of ℂ)), ⊤) from (1 : Γ(Spec (CommRingCat.of ℂ), ⊤))) hE)

#print axioms pushforwardBaseChangeMap_residue_isIso_of_fibre_H1
#print axioms pullback_counit_epi_of_baseChange_epi
#print axioms epi_of_residueFibre_pullback_epi

end AlgebraicGeometry.Scheme.Modules
