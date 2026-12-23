module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

@[expose] public section

/-!
# Parabolic 1-cocycles of a group representation: definitions (unit C10)

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473, read through DW1 §1.3, Lemma 1.2; §6, l.400 (parabolic
cocycles of a tuple along standard loops).

`groupParabolicCocycles A α` (cocycles with `x(α_i) ∈ Im(ρ(α_i) − 1)`) and `groupParabolicH1 A α` (their classes).
Module family with no proof in its closure (`GroupParabolic{Defs,Proofs,,Checks}`): group cohomology only, no sheaf
input, so the finished statements and their checks do not depend on the proof of units C9/C10.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- The parabolic 1-cocycles of a representation `A` of `G` relative to a family `α : ι → G` (the
standard loops): those whose value at every `α i` lies in the image of `ρ(α i) − 1`. Source:
Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, Lemma 1.2 and the paragraph before it, p. 5
(checked against source); weil-qsqrt3-v1.5.tex §6, before Lemma `lem:cocycle` (l.400: "its value on
`ℓ_i` is `c_i = (1 − T_i) a_i`"). -/
def groupParabolicCocycles {K G : Type} [CommRing K] [Group G] (A : Rep K G) {ι : Type}
    (α : ι → G) : Submodule K (groupCohomology.cocycles₁ A) where
  carrier := {x | ∀ i, x (α i) ∈ LinearMap.range (A.ρ (α i) - 1)}
  add_mem' {x y} hx hy i := Submodule.add_mem _ (hx i) (hy i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' t _ hx i := Submodule.smul_mem _ t (hx i)

/-- The parabolic part of `H¹(G, A)` relative to `α`: the classes of parabolic cocycles.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, Lemma 1.2, p. 5 (`H¹_p(U, 𝒱) ≅ W_g`;
checked against source). -/
def groupParabolicH1 {K G : Type} [CommRing K] [Group G] (A : Rep K G) {ι : Type}
    (α : ι → G) : Submodule K (groupCohomology.H1 A) :=
  (groupParabolicCocycles A α).map (groupCohomology.H1π A).hom

end HodgeLean.Foundations.Library.SheafLocalSystem
