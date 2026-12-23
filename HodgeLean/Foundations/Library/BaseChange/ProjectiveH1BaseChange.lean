module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveClosedFibreBaseChange

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.Modules
universe u
attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst
open HodgeLean.Foundations.Library.BaseChange

/-- Open: degree-zero cohomology and arbitrary base change for a coherent
S-flat projective family. S-flatness is expressed on every actual affine
section module. The chosen fibre covers compute geometric H¹, including
for families requiring a Čech complex longer than two terms.
Source: Hartshorne, Algebraic Geometry, III.12.9 and III.12.11;
Stacks Project, Tag 07VJ, Lemma 30.22.1 and Remark 30.22.2. -/
theorem projective_flat_H1_baseChange_aux
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ (U : X.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f M U))
    (K : ∀ p : PrimeSpectrum R,
      (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField)).OrderedAffineCover)
    (hH1 : ∀ p : PrimeSpectrum R, Subsingleton
      ((toOModulePresheaf
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField))
        ((pullback (pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField))).obj M)).HSucc (K p) 0)) :
    Module.Finite R (sectionModuleOverBase f M ⊤) ∧
    Module.Projective R (sectionModuleOverBase f M ⊤) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (geometricSectionComparison f
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
        (pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))
        pullback.condition M ⊤) := by
  exact projective_flat_maximal_H1_baseChange f M hflat
    (fun m _ => K ⟨m, inferInstance⟩)
    (fun m _ => hH1 ⟨m, inferInstance⟩)

#print axioms projective_flat_H1_baseChange_aux
end AlgebraicGeometry.Scheme.Modules
