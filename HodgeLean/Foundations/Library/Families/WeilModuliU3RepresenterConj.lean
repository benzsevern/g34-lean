module

public import HodgeLean.Foundations.Library.Families.WeilModuliQuadraticLocusConj
public import HodgeLean.Foundations.Library.Families.WeilModuliU3RepresenterSteps

/-! # Representability from a closed Weil locus, and its conjugation corollary over a Noetherian base

- `weilStructure_exists_represents_of_isClosedImmersion_iff_weilConditions`: the assembly (FLT's last two QM
  steps, built in `WeilModuliU3RepresenterSteps`) from any closed Weil locus. The statement
  `WeilModuli.weilStructure_exists_represents_of_representsWeilActions` (`WeilModuliU3Representer.lean`) is this lemma
  with the Weil locus at `ℤ[√-3]`.
- `weilStructure_exists_represents_of_representsWeilActions_conj`: the same lemma with the Noetherian conjugation
  locus `weilAction_exists_isClosedImmersion_iff_weilConditions_quadraticAlgebra_conj` at `(a, b) = (-3, 0)`; no open
  input.

Scope: representability with separated, quasi-compact, locally finitely presented `ζ`; finiteness of `ζ` is W2.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U3 from a closed Weil locus: given the U1 representer `E` of `O`-actions with its pieces and a closed Weil locus
`hZ` inside it (closed immersion, locally of finite presentation), Weil structures on base changes of `X` are
represented by a separated, quasi-compact, locally finitely presented `ζ`. The one general lemma behind the U3 statement
`WeilModuli.weilStructure_exists_represents_of_representsWeilActions` (locus from U2 (A) at `ℤ[√-3]`) and its
conjugation corollary `weilStructure_exists_represents_of_representsWeilActions_conj` (locus from the Noetherian
conjugation locus). Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_represents_of_representsLatticeActions_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_represents_of_representsLatticeActions_of_isUnit_two.lean`
l.39; checked against source), its last two steps, adapted from QM structures to Weil structures. -/
theorem weilStructure_exists_represents_of_isClosedImmersion_iff_weilConditions (O : Type) [CommRing O]
    (star : O → O) (sig : ℕ) {r : ℕ} (β : Fin r → O) (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    {g d n : ℕ} (hn : 3 ≤ n) (R : Type) [CommRing R] (hn' : IsUnit ((n : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) (hEsep : IsSeparated πE)
    (hElfp : LocallyOfFinitePresentation πE)
    (hEpieces : ∀ e : Fin r → ℕ, ∃ U : E.Opens, IsClosed (U : Set E) ∧ QuasiCompact (U.ι ≫ πE) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
          (X' : WeilAction O f' L'),
          (Set.range (cl R' φ L' g' hg X').1.base ⊆ (U : Set E) ↔
            ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
              Scheme.Modules.geomFibreH0Finrank f'
                ((Scheme.Modules.pullback g').obj X.pol ⊗
                  (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g').obj X.pol)) k sk =
                e j))
    (hZ : ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : O) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : O) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)))) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
      (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
        PolarisedAbelianScheme.IsPullback φ X X' →
          WeilStructure O star sig X' →
            SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
      IsSeparated ζ ∧ QuasiCompact ζ ∧ LocallyOfFinitePresentation ζ ∧
        WeilStructure.Represents O star sig X ζ ptZ := by
  obtain ⟨Z, ι, hι, hιlfp, hZ⟩ := hZ
  have hqc := WeilModuliU3RepresenterSteps.quasiCompact_comp_of_isClosedImmersion_iff_weilConditions
    O star sig β hβ hn R X E πE cl hE hEpieces Z ι hι hZ
  obtain ⟨ptZ, hrep⟩ := WeilModuliU3RepresenterSteps.exists_ptZ_of_isClosedImmersion_iff_weilConditions
    O star sig hn R hn' X E πE cl hE Z ι hι hZ
  have := hι
  have := hιlfp
  have := hEsep
  have := hElfp
  exact ⟨Z, ι ≫ πE, ptZ, inferInstance, hqc, inferInstance, hrep⟩

/-- U3 at the conjugation over a Noetherian base: from the U1 representer `E` of `ℤ[√-3]`-actions with its pieces, over
a Noetherian `R` with `πE` locally of finite presentation, Weil structures with `star` the conjugation are represented
by a separated, quasi-compact, locally finitely presented `ζ`. No open input: the closed Weil locus is
`weilAction_exists_isClosedImmersion_iff_weilConditions_quadraticAlgebra_conj` at `(a, b) = (-3, 0)` (discriminant
`-12`, a unit by `h2` and `h3`). Consumer:
`G34RelativeOrderLocusInputsProofs.exists_finite_affine_weil_representer_aux`. Source: FLT,
anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_represents_of_representsLatticeActions_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_represents_of_representsLatticeActions_of_isUnit_two.lean`
l.39; checked against source), adapted from QM structures to Weil structures of `ℤ[√-3]`. -/
theorem weilStructure_exists_represents_of_representsWeilActions_conj
    (sig : ℕ) {r : ℕ} (β : Fin r → QuadraticAlgebra ℤ (-3) 0)
    (hβ : ∀ x : QuadraticAlgebra ℤ (-3) 0, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    {g d n : ℕ} (hgsig : g = 2 * sig) (hn : 3 ≤ n) (R : Type) [CommRing R] [IsNoetherianRing R]
    (hn' : IsUnit ((n : ℕ) : R)) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-3) 0) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-3) 0) X.L E πE cl) (hEsep : IsSeparated πE)
    (hElfp : LocallyOfFinitePresentation πE)
    (hEpieces : ∀ e : Fin r → ℕ, ∃ U : E.Opens, IsClosed (U : Set E) ∧ QuasiCompact (U.ι ≫ πE) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
          (X' : WeilAction (QuadraticAlgebra ℤ (-3) 0) f' L'),
          (Set.range (cl R' φ L' g' hg X').1.base ⊆ (U : Set E) ↔
            ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
              Scheme.Modules.geomFibreH0Finrank f'
                ((Scheme.Modules.pullback g').obj X.pol ⊗
                  (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g').obj X.pol)) k sk =
                e j)) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
      (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
        PolarisedAbelianScheme.IsPullback φ X X' →
          WeilStructure (QuadraticAlgebra ℤ (-3) 0) star sig X' →
            SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
      IsSeparated ζ ∧ QuasiCompact ζ ∧ LocallyOfFinitePresentation ζ ∧
        WeilStructure.Represents (QuadraticAlgebra ℤ (-3) 0) star sig X ζ ptZ :=
  weilStructure_exists_represents_of_isClosedImmersion_iff_weilConditions _ star sig β hβ hn R hn' X E πE cl hE
    hEsep hElfp hEpieces
    (weilAction_exists_isClosedImmersion_iff_weilConditions_quadraticAlgebra_conj (-3) 0 sig hgsig R
      (by convert ((h2.mul h2).mul h3).neg using 1; norm_num) hsig X E πE hElfp cl hE)

end HodgeLean.Foundations.Library.Families.WeilModuli

end
