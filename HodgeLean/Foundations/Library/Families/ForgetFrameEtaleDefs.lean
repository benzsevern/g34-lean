module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # A2-W unit U5 (S2): the targets behind the étaleness of the forget-frame map

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ is a smooth quasi-projective variety with a universal abelian
scheme), lem:locus l.354-360.

Prop-valued targets, each (except the last, generic one) over the binders of the base's open `forgetFrame_etale_aux`
(`ForgetFrameCoverSmoothProofs.lean`): FLT's framed fine moduli `H`, the theta-adapted closed subscheme `ι : Hθ ⟶ H`,
the theta-type fine moduli `M` and the forget-frame map `c : Over.mk (ι ≫ πH) ⟶ Over.mk πM`.
- `forgetFrame_flatLocalEtale_target`: after a surjective flat quasi-compact base change of
  `M`, the forget-frame map becomes étale.
- `forgetFrame_isTorsor_target` (U5a, first step): there are a type `Γ` and maps `a γ : Hθ ⟶ Hθ` over `M` such that
  `(γ, y) ↦ (a γ y, y)` identifies `∐_Γ Hθ` with `Hθ ×_M Hθ` (the forget-frame map is a `Γ`-torsor).
- `forgetFrame_flatLocalSection_target` (U5a, second step): the forget-frame map has a section after a surjective flat
  quasi-compact base change of `M` (fppf-local theta-adapted frames).
- `forgetFrame_affineLocalSection_target` (affine-local form of the second step): every `Spec R ⟶ M` lifts to `Hθ`
  after a faithfully flat extension of `R`.
- `forgetFrame_pointAction_target` (torsor step, first half): maps `a γ : Hθ ⟶ Hθ` over `M`, free on points over
  nonzero rings and Zariski-locally transitive on pairs of points with the same image in `M`.
- `isIso_sigmaDesc_of_free_of_locallyTransitive_target` (torsor step, second half, generic): such maps give the
  isomorphism `∐_Γ X ≅ X ×_Y X` of the torsor step.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

universe u

/-- U5a target: after a surjective flat quasi-compact base change of `M`, the forget-frame map becomes étale. Source:
G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against source); Mathlib étale descent instance
`DescendsAlong @Etale (@Surjective ⊓ @Flat ⊓ @QuasiCompact)` (`LocalFlatDescent.lean`). -/
def forgetFrame_flatLocalEtale_target : Prop :=
  ∀ {g N n : ℕ}, 3 ≤ n → ∀ (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    ∃ (W : Scheme.{0}) (u : W ⟶ M), Surjective u ∧ Flat u ∧ QuasiCompact u ∧ Etale (pullback.snd c.left u)

/-- U5a, first step (the torsor): there are a type `Γ` and maps `a γ : Hθ ⟶ Hθ` over `M` such that the map
`∐_Γ Hθ ⟶ Hθ ×_M Hθ` that is `(a γ, 𝟙)` on the `γ`-th copy is an isomorphism. FLT's finite group `Γ` acts on framed
objects keeping the underlying polarised object and theta-adaptedness; the action is free on theta-adapted objects over
nonzero rings and locally transitive on theta-adapted frames of isomorphic polarised objects.
Source: FLT port at 6e837e75 (2026),
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq`
(conclusion, the free and locally transitive clauses; checked against source). -/
def forgetFrame_isTorsor_target : Prop :=
  ∀ {g N n : ℕ}, 3 ≤ n → ∀ (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    ∃ (Γ : Type) (a : Γ → (Hθ ⟶ Hθ)) (ha : ∀ γ, a γ ≫ c.left = 𝟙 Hθ ≫ c.left),
      IsIso (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 Hθ) (ha γ))

/-- U5a, second step (fppf-local frames): after a surjective flat quasi-compact base change `u : W ⟶ M`, the
forget-frame map has a section `s : W ⟶ Hθ` with `s ≫ c.left = u`. Every theta-type object acquires a theta-adapted
frame for the fixed `e` after a faithfully flat extension of its base ring. Source: FLT port at 6e837e75 (2026),
`AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally`
(conclusion; checked against source); the faithfully flat cover of each affine open of `M`. -/
def forgetFrame_flatLocalSection_target : Prop :=
  ∀ {g N n : ℕ}, 3 ≤ n → ∀ (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    ∃ (W : Scheme.{0}) (u : W ⟶ M) (s : W ⟶ Hθ), Surjective u ∧ Flat u ∧ QuasiCompact u ∧ s ≫ c.left = u

/-- U5, affine-local frames: every map `m : Spec R ⟶ M` lifts to `Hθ` after a faithfully flat extension `R → R'`:
there is `y : Spec R' ⟶ Hθ` with `y ≫ c.left = Spec.map (R → R') ≫ m`. Every theta-type object over `R` acquires a
theta-adapted frame for the fixed `e` after a faithfully flat extension of `R`. Source: FLT port at 6e837e75 (2026),
`AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally`
(conclusion; checked against source) and `AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback`;
the faithfully flat cover of each affine open of `M`. -/
def forgetFrame_affineLocalSection_target : Prop :=
  ∀ {g N n : ℕ}, 3 ≤ n → ∀ (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    ∀ (R : Type) [CommRing R] (m : Spec (CommRingCat.of R) ⟶ M),
      ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R'), Module.FaithfullyFlat R R' ∧
        ∃ y : Spec (CommRingCat.of R') ⟶ Hθ, y ≫ c.left = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ m


/-- U5, torsor step, first half (FLT's action on points): there are a type `Γ` and maps `a γ : Hθ ⟶ Hθ` over `M` that
act freely on points over nonzero rings and transitively, Zariski-locally on the ring, on pairs of points with the
same image in `M`. The maps come from FLT's action on framed objects, which keeps the polarised object and
theta-adaptedness, through the fine moduli property of `H`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against
source); FLT port at 6e837e75 (2026),
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq`
(free and locally transitive clauses; checked against source) and
`AlgebraicGeometry.Scheme.existsUnique_hom_over_of_forall_schemeHomOver`. -/
def forgetFrame_pointAction_target : Prop :=
  ∀ {g N n : ℕ}, 3 ≤ n → ∀ (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    ∃ (Γ : Type) (a : Γ → (Hθ ⟶ Hθ)), (∀ γ, a γ ≫ c.left = 𝟙 Hθ ≫ c.left) ∧
      (∀ (T : Type) [CommRing T] [Nontrivial T] (x : Spec (CommRingCat.of T) ⟶ Hθ) (γ γ' : Γ),
        x ≫ a γ = x ≫ a γ' → γ = γ') ∧
      ∀ (T : Type) [CommRing T] (x₁ x₂ : Spec (CommRingCat.of T) ⟶ Hθ), x₁ ≫ c.left = x₂ ≫ c.left →
        ∃ (m : ℕ) (r : Fin m → T), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ γ : Γ,
          Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x₂ ≫ a γ =
            Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x₁

/-- Generic target (torsor criterion on affine points): let `f : X ⟶ Y` and `a γ : X ⟶ X` over `Y` (`γ : Γ`). If the
`a γ` act freely on points over nonzero rings and, Zariski-locally on the ring, transitively on pairs of points with
the same image in `Y`, then the map `∐_Γ X ⟶ X ×_Y X` that is `(a γ, 𝟙)` on the `γ`-th copy is an isomorphism: it is a
monomorphism (each copy is a section of the second projection, and two copies meet only at points where `a γ` and
`a γ'` agree), Zariski-locally surjective on affine points, and morphisms from affine schemes glue.
Source: Görtz–Wedhorn, *Algebraic Geometry I* (2010), §4.1 (schemes as functors: a scheme is a Zariski sheaf on
affine schemes; citation not checked against the text); Mathlib `AlgebraicGeometry.Scheme.Cover.glueMorphisms`. -/
def isIso_sigmaDesc_of_free_of_locallyTransitive_target : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {Γ : Type u} (a : Γ → (X ⟶ X)) (ha : ∀ γ, a γ ≫ f = 𝟙 X ≫ f),
    (∀ (T : Type u) [CommRing T] [Nontrivial T] (x : Spec (CommRingCat.of T) ⟶ X) (γ γ' : Γ),
      x ≫ a γ = x ≫ a γ' → γ = γ') →
    (∀ (T : Type u) [CommRing T] (x₁ x₂ : Spec (CommRingCat.of T) ⟶ X), x₁ ≫ f = x₂ ≫ f →
      ∃ (m : ℕ) (r : Fin m → T), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ γ : Γ,
        Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x₂ ≫ a γ =
          Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x₁) →
    IsIso (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 X) (ha γ))

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
