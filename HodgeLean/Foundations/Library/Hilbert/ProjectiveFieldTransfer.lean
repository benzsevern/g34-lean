module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferProofs

/-! # Field extension comparisons for the projective degree bound

Implication from a Cartesian field extension of a qcqs scheme with a
quasi-coherent module to invariance of the section rank, generation and
positive Čech vanishing. Characteristic zero is required by the
finite-coefficient descent application.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Library.BaseChange

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- Compare the global-section ranks of a quasi-coherent sheaf and its pullback.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source. -/
theorem globalSectionRank_fieldExtension {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N) :
    Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward p).obj M, ⊤) =
      Module.finrank Γ(Spec (.of L), ⊤) Γ((pushforward pL).obj N, ⊤) :=
  ProjectiveFieldTransferProofs.globalSectionRank_fieldExtension_aux p pL h H M N e

example := @globalSectionRank_fieldExtension

#print axioms globalSectionRank_fieldExtension

/-- The affine section comparison intertwines pullback of a module morphism
with scalar extension of its map on sections.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source, and
naturality of the pullback–pushforward unit. -/
theorem geometricSections_fieldExtension_naturality {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens) :
    let f := (toOModulePresheafHom p φ).app V
    let F := (toOModulePresheafHom pL ((Scheme.Modules.pullback h).map φ)).app (h ⁻¹ᵁ V)
    let cM := geometricSectionComparison p pL h H.w M V
    let cN := geometricSectionComparison p pL h H.w N V
    F.comp cM = cN.comp (f.baseChange L) :=
  ProjectiveFieldTransferProofs.geometricSections_fieldExtension_naturality_aux p pL h H φ V

example := @geometricSections_fieldExtension_naturality

#print axioms geometricSections_fieldExtension_naturality

/-- Reflect and preserve surjectivity of the relative evaluation map.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source. Surjectivity descends by faithful flatness. -/
theorem relativeCounit_epi_fieldExtension_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N) :
    Epi ((pullbackPushforwardAdjunction p).counit.app M) ↔
      Epi ((pullbackPushforwardAdjunction pL).counit.app N) :=
  ProjectiveFieldTransferProofs.relativeCounit_epi_fieldExtension_impl p pL h H M N e

example := @relativeCounit_epi_fieldExtension_iff

#print axioms relativeCounit_epi_fieldExtension_iff

/-- Compare vanishing in a positive degree on all ordered affine covers.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source.
Cover independence uses Lemma 30.2.6 (01XD), checked against source. -/
theorem cechHSucc_vanishes_fieldExtension_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N)
    [IsSeparated p] [IsSeparated pL] (C₀ : X.OrderedAffineCover) (i : ℕ) :
    (∀ C : X.OrderedAffineCover, Subsingleton ((toOModulePresheaf p M).HSucc C i)) ↔
      (∀ C : XL.OrderedAffineCover, Subsingleton ((toOModulePresheaf pL N).HSucc C i)) :=
  ProjectiveFieldTransferProofs.cechHSucc_vanishes_fieldExtension_iff_aux p pL h H M N e C₀ i

example := @cechHSucc_vanishes_fieldExtension_iff

#print axioms cechHSucc_vanishes_fieldExtension_iff

end HodgeLean.Foundations.Library.Hilbert
