module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.LemGm.SheafIsoProofs

/-! Unit C8 of the Leray chain C: `lem:gm` (i) of weil-qsqrt3 v1.5 (TeX l. 468, proof l. 472) in
sheaf form, at the actual printed family `printedCommonWindowFamily actualCover actualMonodromy`
with `a : 𝒞 → B`, `p = (a, sphere) : 𝒞 → B × ℙ¹`, `π̄ : B × ℙ¹ → B`, `B = boundary_punctured 17`,
and `j : 𝒰 ↪ B × ℙ¹` the complement of the `20` printed branch positions (TeX l. 465).

The `K[G]`-module structure of `R¹a_*K` is read through a `K[G]`-module structure `𝓜` on `p_*K`
(`SheafModuleStructure`): the `K[G]`-sheaf is `R¹π̄_*𝓜`, the right derived functor of the
pushforward of sheaves of `K[G]`-modules. Two statements:

* `gm_underlying_iso` (steps S3, "the finite map `p` has no higher
  direct images; the Leray spectral sequence gives `R¹a_*K = R¹π̄_*(p_*K)`"): the underlying
  abelian sheaf of `R^qπ̄_*𝓜` is `R^q a_* K`, for any ring `R` and any `R`-module structure on
  `p_* K`.
* `gm_sheaf_iso` (steps S2, S5: TeX l. 472, "`p_*K = j_*p°_*K`" and "taking the σ-multiplicity is
  exact"; the conclusion of `lem:gm` (i), l. 468): for a finite group `G` of order invertible in
  the field `K` and a finitely generated `K[G]`-module `V` (`V_σ` in the paper),
  `Hom_{K[G]}(V, R^qπ̄_*𝓜) ≅ R^qπ̄_*(j_*L')` for every abelian sheaf `L'` on `𝒰` given with an
  isomorphism `j^* Hom_{K[G]}(V, 𝓜) ≅ L'` (in the paper `L' = Hom_{K[G]}(V_σ, p°_*K)` and
  `p°_*K = j^* p_*K`).

Both are stated in every degree `q` (the paper reads `q = 1`), as `Nonempty` of an isomorphism of
abelian sheaves on `B` (the form of unit C7's `isotypicHom_higherDirectImage`, which they rest
on). Coefficients are abelian groups, the coefficients of the ported Stacks layer F1; the
`K`-linear structure of `Hom_{K[G]}(V, –)` is not carried.

Not claimed: that `𝓜` is the deck-transformation structure, anything about local
systems (units C11, C17), the monodromy statements `lem:gm` (ii), (iii) (units C12–C16). -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

/-- **`R^q a_* K = R^q π̄_*(p_* K)` with its module structure (lem:gm, steps S3–S4).** For the
actual printed family, a ring `R` and an `R`-module structure `𝓜` on `p_* M` (`M` an abelian
group, `K` in the paper), the underlying abelian sheaf `Hom_R(R, –)` of `R^q π̄_* 𝓜` is
`R^q a_* M`, in every degree `q`: `p` has no higher direct images (unit C5), so Leray for
`a = p ≫ π̄` degenerates (unit C6), and the underlying abelian sheaf commutes with `R^q π̄_*`
(unit C7 at the free module `R`).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm`, proof, TeX l. 472
("the finite map `p` has no higher direct images; the Leray spectral sequence gives
`R¹a_*K = R¹π̄_*(p_*K)`"; checked against source); The Stacks Project (2026 online edition),
Tag 015M (Grothendieck spectral sequence, degenerate case; citation not checked against the text).
PAPER: lem:gm proof l.472 (steps S3, S4), feeding lem:gm (i) l.468. -/
theorem gm_underlying_iso (R : Type) [Ring R] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure R ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
        M)))
    (q : ℕ) :
    Nonempty ((isotypicHomSheaf R R (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) actualBaseProjHom).rightDerived q).obj
          𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).rightDerived q).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M)) :=
  gm_underlying_iso_aux R M 𝓜 q

/-- **`Hom_{K[G]}(V_σ, R^q π̄_* 𝓜) ≅ R^q π̄_*(j_* L')` (lem:gm (i), sheaf form; unit C8).** For the
actual printed family, a finite group `G` whose order is invertible in the field `K`, a finitely
generated `K[G]`-module `V`, a `K[G]`-module structure `𝓜` on `p_* M`, and an abelian sheaf `L'` on
the branch-free open `𝒰` with `j^* Hom_{K[G]}(V, 𝓜) ≅ L'`, the σ-multiplicity of `R^q π̄_* 𝓜` is
`R^q π̄_*(j_* L')`, in every degree `q`: `p_* M ≅ j_* j^* p_* M` (unit C4 at the actual family,
`actual_pushforward_iso_extension`), and `Hom_{K[G]}(V, –)` is exact and commutes with `j_*` and
`R^q π̄_*` (unit C7, with Maschke supplying projectivity of `V`). With `gm_underlying_iso` the left
side is the σ-multiplicity of `R^q a_* M` with the module structure read off `𝓜`. Source:
weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i), TeX l. 468 ("the local
system `Hom_{K[G]}(V_σ, R¹a_*K)` on `B` is `R¹π̄_*(j_*L')`"), and its proof, TeX l. 472
("`p_*K = j_*p°_*K`", "taking the σ-multiplicity is exact"; checked against source); J.-P. Serre,
Linear Representations of Finite Groups, GTM 42 (1977), §1.3, Theorem 1 (Maschke; citation not
checked against the text). PAPER: lem:gm (i) l.468, proof l.472 (steps S2, S5). -/
theorem gm_sheaf_iso {K G : Type} [Field K] [Group G] [Finite G] [NeZero (Nat.card G : K)]
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    [Module.Finite (MonoidAlgebra K G) V] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure (MonoidAlgebra K G)
      ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M)))
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0} actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra K G) V _).obj 𝓜.sheaf) ≅ L')
    (q : ℕ) :
    Nonempty ((isotypicHomSheaf (MonoidAlgebra K G) V (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K G)) actualBaseProjHom).rightDerived
          q).obj 𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).obj
        ((Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').obj L')) :=
  ⟨gmSheafIso V M 𝓜 L' eL q⟩

/-- The degree the paper reads, `q = 1`, with `L' = j^* Hom_{K[G]}(V, 𝓜)` itself. -/
example {K G : Type} [Field K] [Group G] [Finite G] [NeZero (Nat.card G : K)]
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    [Module.Finite (MonoidAlgebra K G) V] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure (MonoidAlgebra K G)
      ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M))) :
    Nonempty ((isotypicHomSheaf (MonoidAlgebra K G) V (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K G)) actualBaseProjHom).rightDerived
          1).obj 𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').obj
          ((TopCat.Sheaf.pullback AddCommGrpCat.{0} actualBranchFree.inclusion').obj
            ((isotypicHomSheaf (MonoidAlgebra K G) V _).obj 𝓜.sheaf)))) :=
  gm_sheaf_iso V M 𝓜 _ (Iso.refl _) 1

/-- The degree the paper reads, `q = 1`, for `gm_underlying_iso`. -/
example (R : Type) [Ring R] (M : AddCommGrpCat.{0})
    (𝓜 : SheafModuleStructure R ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
        M))) :
    Nonempty ((isotypicHomSheaf R R (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) actualBaseProjHom).rightDerived 1).obj
          𝓜.sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).rightDerived 1).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          M)) :=
  gm_underlying_iso R M 𝓜 1

end HodgeLean.Foundations.Program.G34Native.LemGm
