module

public import HodgeLean.Foundations.Library.ProjectiveBundle.EpiFreeProofs

/-!
# Projective bundles of quotients and free sheaves

An epimorphism of quasi-coherent modules gives a closed immersion of projective
bundles over the base. For a free module with `n + 1` generators the bundle is
isomorphic over the base to `ProjectiveSpace (Fin (n + 1)) X`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- An epimorphism of quasi-coherent modules induces a closed immersion from
the projective bundle of the target into that of the source over the base.
Source: Stacks Project (2026), Lemma 27.18.3 (Tag 07ZI). -/
theorem exists_isClosedImmersion_projectiveBundle_of_epi
    {X : Scheme.{u}} {E F : X.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
    (q : E ⟶ F) [Epi q] :
    ∃ j : F.projectiveBundle ⟶ E.projectiveBundle,
      IsClosedImmersion j ∧ j ≫ E.projectiveBundleπ = F.projectiveBundleπ :=
  exists_isClosedImmersion_projectiveBundle_of_epi_aux q

/-- There is an isomorphism from the projective bundle of a free sheaf with
`n + 1` generators to projective `n`-space over the same scheme.
Source: Stacks Project (2026), Lemma 27.21.5 (Tag 01OE). -/
theorem nonempty_projectiveBundleFreeIsoProjectiveSpace (X : Scheme.{0}) (n : ℕ) :
    let E : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (Fin (n + 1))
    Nonempty (Over.mk E.projectiveBundleπ ≅ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) X)) :=
  nonempty_projectiveBundleFreeIsoProjectiveSpace_aux X n

/-- A choice of isomorphism from the projective bundle of a free sheaf with `n + 1` generators to
projective `n`-space over the same scheme.
Source: Stacks Project (2026), Lemma 27.21.5 (Tag 01OE). -/
-- choice-def: The consumer uses the isomorphism in Over and its projection equations.
noncomputable def projectiveBundleFreeIsoProjectiveSpace (X : Scheme.{0}) (n : ℕ) :
    let E : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (Fin (n + 1))
    Over.mk E.projectiveBundleπ ≅ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) X) :=
  Classical.choice (nonempty_projectiveBundleFreeIsoProjectiveSpace X n)

#print axioms exists_isClosedImmersion_projectiveBundle_of_epi
#print axioms nonempty_projectiveBundleFreeIsoProjectiveSpace
#print axioms projectiveBundleFreeIsoProjectiveSpace

end AlgebraicGeometry
