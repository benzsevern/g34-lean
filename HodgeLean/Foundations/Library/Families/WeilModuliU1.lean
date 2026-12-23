module

public import HodgeLean.Foundations.Library.Families.WeilModuliU1Proofs

/-! # U1 (W2-A1): `O`-actions on group pullbacks are represented, with closed quasi-compact pieces

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

`weilAction_exists_represents_pieces`: for a commutative ring `O` with a finite `ℤ`-basis `β : Fin r → O`, and an
abelian scheme `(f, L)` over `Spec R` (commutative group law, FLT's `AbelianSchemePropertyBundle`, fibres of dimension
`gA`) with an invertible sheaf `𝓛` that embeds `A` by its sections, the actions of `O` (`WeilAction`) on group pullbacks
of `(f, L)` are represented (`RepresentsWeilActions`) by a scheme `E` over `Spec R` that is separated, locally of
finite type and locally of finite presentation, and for every `e : Fin r → ℕ` the actions with
`h⁰(𝓛 ⊗ act(β j)^*𝓛) = e j` on every geometric fibre for all `j` are exactly those classified into one closed open
`U` of `E` that is quasi-compact over `Spec R`. Its consumer is the U3 assembly `weilStructure_exists_represents`.

Scope. Claimed: the representing scheme, its finiteness properties and its pieces. Not claimed: anything about the
Weil conditions (trace, Rosati, symmetric polarisation; unit U2) or the boundedness of `e` over Weil structures (U2),
which cut the Weil structures out of `E` in U3.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U1 / W2a.1: `O`-actions on group pullbacks are represented, with closed quasi-compact pieces.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `CerednikDrinfeld.QM.exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim.lean`;
statement checked against source), adapted from `LatticeAction Λ` (a lattice in a quaternion algebra, basis of size
`2 * 2`) to `WeilAction O` (basis of size `r`), with the QM nodes `exists_representsLatticeActions_of_represents_homScheme`,
`LatticeAction.table_and_existsUnique_of_table` and the generic `exists_tableScheme_of_represents_homScheme`
(`Fin (2 * 2)` → `Fin r`) adapted in `WeilModuliU1Table` and `WeilModuliU1Proofs`. -/
theorem weilAction_exists_represents_pieces (O : Type) [CommRing O] {r : ℕ} (β : Fin r → O)
    (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    (R : Type) [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (gA : ℕ) (hdim : ∀ x : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {x}) = gA)
    (𝓛 : A.Modules) (h𝓛₁ : Scheme.Modules.IsInvertible 𝓛)
    (h𝓛₂ : Scheme.Modules.ClosedImmersionBySections 𝓛 f) :
    ∃ (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
      (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g : A' ⟶ A), IsGroupPullback φ L L' g →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE),
      RepresentsWeilActions O L E πE cl ∧ IsSeparated πE ∧ LocallyOfFiniteType πE ∧
      LocallyOfFinitePresentation πE ∧
      (∀ e : Fin r → ℕ, ∃ U : E.Opens, IsClosed (U : Set E) ∧ QuasiCompact (U.ι ≫ πE) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g : A' ⟶ A) (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L'),
          (Set.range (cl R' φ L' g hg X').1.base ⊆ (U : Set E) ↔
            ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
              Scheme.Modules.geomFibreH0Finrank f'
                ((Scheme.Modules.pullback g).obj 𝓛 ⊗
                  (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g).obj 𝓛)) k sk =
                e j)) :=
    HodgeLean.Foundations.Library.Families.WeilModuliU1Proofs.weilAction_exists_represents_pieces_aux O β hβ R f L hc hA gA
      hdim 𝓛 h𝓛₁ h𝓛₂

end HodgeLean.Foundations.Library.Families.WeilModuli
