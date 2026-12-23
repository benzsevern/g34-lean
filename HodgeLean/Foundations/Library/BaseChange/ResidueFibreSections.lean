module

public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSectionsProofs

/-! # The residue fibre of a pushforward in degree zero

Implication from flatness and vanishing fibre `H¹` to the dimension of the residue fibre of
the pushforward: for an affine scheme `S` with Noetherian ring of global sections, a morphism
`g : X ⟶ S` that is projective over `Spec Γ(S, ⊤)`, and a quasicoherent sheaf `M` of finite
type whose sections on every affine open are flat over `Γ(S, ⊤)`, vanishing of the first Čech
cohomology of the fibre module on every ordered affine cover of every residue fibre implies,
at every point `y`, that `κ(y) ⊗_{Γ(S, ⊤)} Γ(S, g_* M)` and the global sections of the fibre
module on the fibre over `Spec κ(y)` have the same dimension over `κ(y)`
(`residueFibre_sections_finrank_of_fibre_H1`). The fibres are given by any family of
cartesian squares over the maps `Spec κ(y) ⟶ S`, together with fibre modules isomorphic to the
pullback of `M`, so that a consumer's own fibres can be used without transport. The second
statement (`pushforward_isQuasicoherent_of_qcqs`) is quasicoherence of the pushforward along a
quasi-compact quasi-separated morphism; with main's
`pushforwardBaseChangeMap_affineChartTensor` it identifies the residue fibre
`Γ(Spec κ(y), (S.fromSpecResidueField y)^* (g_* M))` with the tensor product above.

Its consumer is step 3 of `uniformHilbertTwistKernelDegree`; the compiled application at that
statement is
`HodgeLean.Foundations.Library.Hilbert.hilbertTwistRestriction_residue_finrank_from_fibres`
(`Hilbert/HilbertTwistResidueFinrank.lean`).

Not claimed: base change in positive degrees, local freeness of `g_* M`, any statement on a
non-affine base, or any statement with the fibre hypothesis at only some points or without
flatness. -/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- The pushforward of a quasicoherent sheaf along a quasi-compact quasi-separated morphism of
schemes is quasicoherent.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II Prop. 5.8(c) (stated
there for `X` Noetherian or `f` quasi-compact and separated; the proof uses only a finite
affine cover of `f⁻¹ V` whose pairwise intersections are quasi-compact); Stacks Project,
Tag 01XJ (Schemes, Lemma 26.24.1: the pushforward of a quasi-coherent module along a
quasi-compact quasi-separated morphism is quasi-coherent). -/
theorem pushforward_isQuasicoherent_of_qcqs {X Y : Scheme.{u}} (g : X ⟶ Y)
    [QuasiCompact g] [QuasiSeparated g] (M : X.Modules) [M.IsQuasicoherent] :
    ((pushforward g).obj M).IsQuasicoherent :=
  pushforward_isQuasicoherent_of_qcqs_aux g M

/-- The identity morphism is quasi-compact and quasi-separated, so the pushforward of a
quasicoherent sheaf along it is quasicoherent. -/
example {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] :
    ((pushforward (𝟙 X)).obj M).IsQuasicoherent :=
  pushforward_isQuasicoherent_of_qcqs (𝟙 X) M

/-- Degree-zero cohomology and base change at a residue point. Let `S` be affine with `Γ(S, ⊤)`
Noetherian, `g : X ⟶ S` projective over `Spec Γ(S, ⊤)`, and `M` quasicoherent of finite type with
`Γ(S, ⊤)`-flat sections on every affine open. For every point `y` let `Xf y` be a fibre of `g` over
`Spec κ(y)` (a cartesian square `sq y`) and `Mf y` a module isomorphic to the pullback of `M`. If
the first Čech cohomology of `Mf y` over `κ(y)` vanishes on every ordered affine cover of `Xf y`, at
every point `y`, then `dim κ(y) ⊗_{Γ(S, ⊤)} Γ(S, g_* M) = dim Γ(Xf y, Mf y)` over
`Γ(Spec κ(y), ⊤) = κ(y)`. Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III
Thm. 12.11(a)-(b) (with `i = 1`: `H¹(X_y, M_y) = 0` makes `φ¹(y)` surjective, hence an isomorphism
near `y`, so `R¹g_* M = 0` near `y`, which is locally free, so `φ⁰(y)` is surjective and then, by
(a), an isomorphism `g_* M ⊗ k(y) ≅ H⁰(X_y, M_y)`; the argument as applied in Hartshorne,
Deformation Theory, GTM 257, Springer 2010, proof of Prop. 25.3, checked against source) and Prop.
8.5 (`R⁰g_* M` over an affine base is the sheaf associated to `Γ(X, M)`); Mumford, Abelian
Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ. Press, 2nd ed. 1974, §5, Corollary 3
with `p = 1` (vanishing of `H¹` on every fibre gives `g_* M ⊗ k(y) ≅ H⁰(X_y, M_y)`; citation not
checked against the text). Mumford's Corollary 2 (constant fibre dimension on a reduced base gives
local freeness and base change) is not used: the base here need not be reduced. -/
theorem residueFibre_sections_finrank_of_fibre_H1
    {S X : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (Xf : S → Scheme.{u}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (Mf : ∀ y, (Xf y).Modules) (φ : ∀ y, Nonempty ((pullback (af y)).obj M ≅ Mf y))
    (hfib : ∀ (y : S) (K : (Xf y).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y) (gf y) (Mf y)).HSucc K 0))
    (y : S) :
    letI : Algebra Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤) :=
      ((S.fromSpecResidueField y).appLE ⊤ ⊤ le_top).hom.toAlgebra
    Module.finrank Γ(Spec (S.residueField y), ⊤)
        (Γ(Spec (S.residueField y), ⊤) ⊗[Γ(S, ⊤)] Γ((pushforward g).obj M, ⊤)) =
      Module.finrank Γ(Spec (S.residueField y), ⊤) Γ((pushforward (gf y)).obj (Mf y), ⊤) :=
  residueFibre_sections_finrank_of_fibre_H1_aux g M hflat Xf gf af sq Mf φ hfib y

/-- The family of fibres can always be taken to be the canonical one: the fibre products
`pullback g (S.fromSpecResidueField y)` with their projections and the pulled-back module
meet the binders `sq` and `φ`, so the statement applies with only `hfib` to check. -/
example {S X : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (hfib : ∀ (y : S) (K : (Limits.pullback g (S.fromSpecResidueField y)).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y)
        (Limits.pullback.snd g (S.fromSpecResidueField y))
        ((pullback (Limits.pullback.fst g (S.fromSpecResidueField y))).obj M)).HSucc K 0))
    (y : S) :
    letI : Algebra Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤) :=
      ((S.fromSpecResidueField y).appLE ⊤ ⊤ le_top).hom.toAlgebra
    Module.finrank Γ(Spec (S.residueField y), ⊤)
        (Γ(Spec (S.residueField y), ⊤) ⊗[Γ(S, ⊤)] Γ((pushforward g).obj M, ⊤)) =
      Module.finrank Γ(Spec (S.residueField y), ⊤)
        Γ((pushforward (Limits.pullback.snd g (S.fromSpecResidueField y))).obj
          ((pullback (Limits.pullback.fst g (S.fromSpecResidueField y))).obj M), ⊤) :=
  residueFibre_sections_finrank_of_fibre_H1 g M hflat
    (fun y => Limits.pullback g (S.fromSpecResidueField y))
    (fun y => Limits.pullback.snd g (S.fromSpecResidueField y))
    (fun y => Limits.pullback.fst g (S.fromSpecResidueField y))
    (fun y => IsPullback.of_hasPullback g (S.fromSpecResidueField y))
    (fun y => (pullback (Limits.pullback.fst g (S.fromSpecResidueField y))).obj M)
    (fun _ => ⟨Iso.refl _⟩) hfib y

#print axioms pushforward_isQuasicoherent_of_qcqs
#print axioms residueFibre_sections_finrank_of_fibre_H1

end AlgebraicGeometry.Scheme.Modules
