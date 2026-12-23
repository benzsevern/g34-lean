module

public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRProofs

/-! # U2 (W2-A2), Riemann-Roch step: the degree of a preimage under an endomorphism

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

- `finrank_preimage_eq_endDegree_mul` (body built): on an abelian variety `A` over an algebraically closed field
  `k`, let `α` be an endomorphism of the group law and `κ : Z ⟶ A` a closed immersion with `Z` finite over `k`. A
  closed immersion `κ' : Z' ⟶ A` with `Z'` finite over `k` whose points are those of `α⁻¹(Z)` has rank
  `deg α · rank Z` over `k`, where `deg α` is FLT's `endDegree` (the rank of `ker α` when finite, else `0`).

It is the input of the Weil Riemann-Roch identity `weilStructure_geomFibreH0Finrank_sq_eq_of_isAlgClosed`
(`WeilModuliU2.lean`), whose body is assembled from it in `WeilModuliU2RRSteps.lean` (`α = act(1 + star b · b)`,
`Z = K(𝓛)`, `Z' = K(𝓛 ⊗ act(b)^*𝓛)`). Its own body (`WeilModuliU2RRProofs.lean`) is assembled in
`WeilModuliU2RRPreimageSteps.lean` from two built cases: an isogeny is flat
(`WeilModuliU2RRIsogenySteps.flat_of_isFinite_endKerStr`), and for a non-isogeny `Z'` is empty
(`WeilModuliU2RRKernelSteps.isEmpty_of_not_isFinite_endKerStr_of_section`).

Why it is true: if `α` is an isogeny it is finite and flat of degree `deg α`, so the base change `α⁻¹(Z) ⟶ Z` is finite
locally free of rank `deg α`, and `Z'` is `α⁻¹(Z)` (both are finite over `k`, hence affine, and represent the same
points). If `α` is not an isogeny, `deg α = 0` and `ker α` has positive dimension; a `k`-point `z` of `Z'` would give
the infinitely many `k`-points `z + ker α` of the finite `Z'`, so `Z'` is empty and both sides are `0`.

Scope. Claimed: the rank identity above. Not claimed: anything over a base other than an algebraically closed field.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U2 / W2a.3b, Riemann-Roch step (input of `weilStructure_geomFibreH0Finrank_sq_eq_of_isAlgClosed`): on an
abelian variety over an algebraically closed field, for an endomorphism `α` of the group law and a finite closed
subscheme `κ : Z ⟶ A`, a finite closed subscheme `κ' : Z' ⟶ A` whose points are those of `α⁻¹(Z)` (`hrep`) has rank
`deg α · rank Z`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §1.2 (the degree of a
homomorphism is the order of its kernel when finite and `0` otherwise, and `deg (f' ∘ f) = deg f · deg f'` for
surjective `f`; checked against source); Mumford, Abelian Varieties, 2nd ed. (1974), §4 (an isogeny is finite and
flat, of degree the rank of its kernel; citation not checked against the text). -/
theorem finrank_preimage_eq_endDegree_mul
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (α : A ⟶ A) (hα : α ≫ f = f)
    (hαhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      pushPt α hα (L.mul t P Q) = L.mul t (pushPt α hα P) (pushPt α hα Q))
    {Z Z' : Scheme.{0}} (κ : Z ⟶ A) (hκ : IsClosedImmersion κ) (hκf : IsFinite (κ ≫ f))
    (κ' : Z' ⟶ A) (hκ' : IsClosedImmersion κ') (hκ'f : IsFinite (κ' ≫ f))
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1) :
    (κ' ≫ f).finrank (IsLocalRing.closedPoint k) =
      L.endDegree ⟨α, hα⟩ * (κ ≫ f).finrank (IsLocalRing.closedPoint k) :=
  HodgeLean.Foundations.Library.Families.WeilModuliU2RRProofs.finrank_preimage_eq_endDegree_mul_aux k f L hA α hα
    hαhom κ hκ hκf κ' hκ' hκ'f hrep

end HodgeLean.Foundations.Library.Families.WeilModuli

end
