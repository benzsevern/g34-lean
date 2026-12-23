module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyProofs

@[expose] public section

/-!
# First sheaf cohomology of a local system is group cohomology of its monodromy (unit C9)

Unit C9 of the Leray chain C: `sheafH1_localSystem_equiv_groupCohomology`. For a
rational local system `L` on a path-connected, locally path-connected space `B` that has a
covering map from a contractible space (a contractible universal cover), the first cohomology of
the sheaf of flat sections of `L` (unit C1, read as an abelian sheaf, `d1_LocalSystem.toAbSheaf`)
is isomorphic, as an abelian group, to the first group cohomology of `π₁(B, x₀)` with
coefficients in the monodromy representation on the fibre `L_{x₀}` (`d1_LocalSystem.monodromy`).
This is the degree-one case of Dettweiler–Wewers, arXiv:math/0310139v2, §1.3, Prop. 1.1 (i).
Both sides are `ℚ`-vector spaces, so an additive isomorphism is automatically `ℚ`-linear.

Scope: general topology and homological algebra; no G34 term. Used in `parabolic_iff_mem_range` (DW1 Lemma 1.2)
and `sheafH1_pushforward_equiv_pcVpar`, which read parabolic cohomology inside `H¹(π₁(U), V)` through this
comparison (lem:gm, through DW1 Lemma 2.2). The statement carries naturality along any family of continuous maps
`f i : B' i → B`, through `sheafH1Comap` and `monodromyH1Comap` of `GroupCohomologyDefs`. Not claimed: the other
degrees of DW1 Prop. 1.1 (i) (`H⁰ = V^{π₁}`, `Hⁿ = 0` for `n > 1` on a curve), part (ii) of DW1 Prop. 1.1, or
naturality in `L`.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- For a rational local system `L` on a path-connected, locally path-connected space `B` with a
covering map `p : E → B` from a contractible space `E`, the first sheaf cohomology of the sheaf
of flat sections of `L` is isomorphic to the first group cohomology of `π₁(B, x₀)` with
coefficients in the monodromy representation on `L_{x₀}`; the isomorphisms are natural: for every
family of continuous maps `f i : B' i → B` from spaces of the same kind and paths `γ i` from `x₀`
to `f i (x' i)`, the comparisons `e` (on `B`) and `e' i` (on `B' i`) intertwine the sheaf
pullback `sheafH1Comap` with the group-cohomology map `monodromyH1Comap`. With `ι` empty this is
the bare isomorphism.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, Prop. 1.1 (i), p. 4
(*Variation of local systems and parabolic cohomology*; the sheaf cohomology `Hⁿ(U, 𝒱)` agrees
canonically with the group cohomology `Hⁿ(π₁(U, x₀), V)`, here `n = 1`; the proof there cites the Hochschild–Serre
spectral sequence and the contractible universal cover; checked against source, DW1 v2 p. 4, label `locals2prop`).
PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is
[DW1, Lemma 2.2 and Theorem 2.5]"): DW1 Lemma 2.2 reads parabolic cohomology inside
`H¹(π₁(U), V)` through this proposition. -/
theorem sheafH1_localSystem_equiv_groupCohomology (L : d1_LocalSystem B)
    [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [ContractibleSpace E] (p : E → B) (hp : IsCoveringMap p)
    (x₀ : B) {ι : Type} (B' : ι → Type) [∀ i, TopologicalSpace (B' i)]
    [∀ i, PathConnectedSpace (B' i)] [∀ i, LocallyPathConnectedSpace (B' i)]
    (E' : ι → Type) [∀ i, TopologicalSpace (E' i)] [∀ i, ContractibleSpace (E' i)]
    (p' : ∀ i, E' i → B' i) (hp' : ∀ i, IsCoveringMap (p' i))
    (f : ∀ i, C(B' i, B)) (x' : ∀ i, B' i) (γ : ∀ i, Path x₀ (f i (x' i))) :
    ∃ (e : Sheaf.H.{0} L.toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of (L.monodromy x₀)))
      (e' : ∀ i, Sheaf.H.{0} (L.pullback (f i)).toAbSheaf 1 ≃+
        groupCohomology.H1 (Rep.of ((L.pullback (f i)).monodromy (x' i)))),
      ∀ i c, e' i (L.sheafH1Comap (f i) c) = L.monodromyH1Comap (f i) (x' i) (γ i) (e c) :=
  sheafH1_localSystem_equiv_groupCohomology_aux L p hp x₀ B' E' p' hp' f x' γ

example (L : d1_LocalSystem B) [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [ContractibleSpace E] (p : E → B) (hp : IsCoveringMap p)
    (x₀ : B) [Subsingleton (groupCohomology.H1 (Rep.of (L.monodromy x₀)))] :
    Subsingleton (Sheaf.H.{0} L.toAbSheaf 1) := by
  obtain ⟨e, -, -⟩ := L.sheafH1_localSystem_equiv_groupCohomology p hp x₀ (ι := Empty)
    (fun _ ↦ B) (fun _ ↦ E) (fun _ ↦ p) (fun _ ↦ hp) (fun _ ↦ ContinuousMap.id B)
    (fun _ ↦ x₀) (fun _ ↦ Path.refl x₀)
  exact e.toEquiv.subsingleton

end d1_LocalSystem

end HodgeLean.Foundations.Program
