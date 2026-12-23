module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveCechProjectiveComparison
public import HodgeLean.Foundations.Library.BaseChange.UniversalConeComparison
public import HodgeLean.Foundations.Library.BaseChange.MaximalFibreKernel
public import HodgeLean.Foundations.Library.BaseChange.KernelBaseChangeNaturality
public import HodgeLean.Foundations.Library.BaseChange.OrderedGeometricGlobal
public import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
public import HodgeLean.Foundations.Library.BaseChange.AffinePullbackQuasicoherent

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.Modules
universe u
attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst
open HodgeLean.Foundations.Library.BaseChange

/-- Degree-zero cohomology and arbitrary base change for a coherent
S-flat projective family. S-flatness is expressed on every actual affine
section module. Only maximal residue fields are tested. The chosen covers compute H¹, including
for families requiring a Čech complex longer than two terms.
Source: Hartshorne, Algebraic Geometry, III.12.9 and III.12.11;
Stacks Project, Tag 07VJ, Lemma 30.22.1 and Remark 30.22.2. -/
theorem projective_flat_maximal_H1_baseChange
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ (U : X.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f M U))
    (K : ∀ (p : Ideal R) [p.IsMaximal],
      (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R p.ResidueField)).OrderedAffineCover)
    (hH1 : ∀ (p : Ideal R) [p.IsMaximal], Subsingleton
      ((toOModulePresheaf
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap R p.ResidueField))
        ((pullback (pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R p.ResidueField))).obj M)).HSucc (K p) 0)) :
    Module.Finite R (sectionModuleOverBase f M ⊤) ∧
    Module.Projective R (sectionModuleOverBase f M ⊤) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (geometricSectionComparison f
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
        (pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))
        pullback.condition M ⊤) := by
  obtain ⟨K₀, P, e, v, he, hv, hP, hbd, hlift, hinit⟩ :=
    projective_cech_finite_projective_comparison f M hflat
  let F := toOModulePresheaf f M
  let C : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (F.cochain K₀ i)
  have hpflat (i : ℕ) : Module.Flat R (P i) := by
    letI := (hP i).2
    exact Module.Flat.of_projective
  have hCbd : ∃ N, ∀ i, N ≤ i → Subsingleton (C i) :=
    ⟨Fintype.card K₀.ι, fun i hi => F.cochain_subsingleton_of_card_le K₀ i hi⟩
  have H (A : Type u) [CommRing A] [Algebra R A] :=
    universal_cone_comparison_bijective (A := A) C P (F.d K₀) e v
      (F.d_comp_d K₀) he hv (orderedCech_flat f M hflat K₀) hpflat
      hCbd hbd hlift hinit
  have hfibre (s : Ideal R) [s.IsMaximal] : Subsingleton
      (LinearMap.ker ((e 1).baseChange s.ResidueField) ⧸
        (LinearMap.range ((e 0).baseChange s.ResidueField)).comap
          (LinearMap.ker ((e 1).baseChange s.ResidueField)).subtype) := by
    let p := pullback.fst f (Scheme.TwoAffineOpenCover.specMap R s.ResidueField)
    let g := pullback.snd f (Scheme.TwoAffineOpenCover.specMap R s.ResidueField)
    let N := (pullback p).obj M
    letI : N.IsQuasicoherent := affinePullback_isQuasicoherent p M K₀
    let E := (LinearEquiv.ofBijective _ ((H s.ResidueField).2 0)).trans
      (geometricCechHSuccEquiv f g p (IsPullback.of_hasPullback _ _) M K₀ 0)
    obtain ⟨E'⟩ := orderedAffineCover_positive_cohomology_equiv
      g N (K₀.affinePullback p) (K s) 0
    letI := hH1 s
    exact (E.trans E').injective.subsingleton
  have hker : Function.Bijective
      (TwoChartCech.kerMap (e 0) (F.d K₀ 0) (v 0) (v 1) (hv 0)) := by
    constructor
    · intro x y hxy
      have hx := hinit (v 0 y.val) 0 (by
        rw [map_zero]
        exact (LinearMap.congr_fun (hv 0) y.val).trans (by
          rw [LinearMap.comp_apply, y.property, map_zero])) (map_zero _)
      apply Subtype.ext
      exact hx.unique ⟨congrArg Subtype.val hxy, x.property⟩ ⟨rfl, y.property⟩
    · intro y
      obtain ⟨x, hx, _⟩ := hinit y.val 0 (by rw [map_zero]; exact y.property) (map_zero _)
      exact ⟨⟨x, hx.2⟩, Subtype.ext hx.1⟩
  let E := (LinearEquiv.ofBijective _ hker).trans
    (globalSectionsEquivOrderedH0 f M K₀).symm
  letI := (hP 0).1
  letI := (hP 0).2
  letI := (hP 1).1
  letI := (hP 1).2
  letI := (hP 2).1
  letI := (hP 2).2
  obtain ⟨hfin, hproj, hbc⟩ :=
    finite_projective_kernel_baseChange_of_maximal_fibre_H1_zero
      (e 0) (e 1) (he 0) hfibre
  letI := hfin
  letI := hproj
  refine ⟨Module.Finite.equiv E, Module.Projective.of_equiv E, ?_⟩
  intro A _ _
  apply ordered_geometric_global_bijective f _ _ (IsPullback.of_hasPullback _ _) M K₀
  apply TwoChartCech.kerBaseChangeHom_bijective_of_comparison
    (e 0) (F.d K₀ 0) (v 0) (v 1) (hv 0) hker
  · exact (H A).1
  · exact hbc A

#print axioms projective_flat_maximal_H1_baseChange
end AlgebraicGeometry.Scheme.Modules
