module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOne

/-! # Cocycle coordinates related by a coboundary (body)

Body of `CocycleCoboundaryIsoSteps.nonempty_analytify_iso_of_cocycleCoordinates_coboundary`. Filled:
twist the coordinates of `N` by the coboundary (`HasCocycleCoordinates.nonempty_twist`), identify
the twisted factor with `e`, and glue the two coordinate systems with one factor into an isomorphism
(private `sameFactorAnalyticIso`, copied from `FlatLineCoordinatesEvidenceProofs`). -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoStepsProofs

/-- Two cocycle coordinate systems with the same factor give an isomorphism of the analytified
modules (sections are matched through the common cocycle sections). Copied from the private
`sameFactorAnalyticIso` of `FlatLineCoordinatesEvidenceProofs`. -/
private def sameFactorAnalyticIso
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {M N : X.left.Modules} {u : MarkedUniformization X} {e : _}
    (src : HasCocycleCoordinates X M u e) (dst : HasCocycleCoordinates X N u e) :
    (analytifyModules X).obj M ≅ (analytifyModules X).obj N := by
  let sectionEquiv (U : Opens (ComplexPoint X)) := (src.sections U).trans (dst.sections U).symm
  have coord (U : Opens (ComplexPoint X)) (s : ((analytifyModules X).obj M).val.obj (op U)) :
      dst.sections U (sectionEquiv U s) = src.sections U s :=
    (dst.sections U).apply_symm_apply _
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun U ↦ ?_) ?_
  · refine ModuleCat.isoMk (sectionEquiv U.unop).toAddCommGrpIso ?_
    intro r
    ext s
    let t : ((analytifyModules X).obj M).val.obj (op U.unop) := s
    change r • sectionEquiv U.unop t = sectionEquiv U.unop (r • t)
    apply (dst.sections U.unop).injective
    apply Subtype.ext
    funext z
    rw [dst.smul, coord, coord, src.smul]
  · intro U V g
    ext s
    let t : ((analytifyModules X).obj M).val.obj (op U.unop) := s
    change sectionEquiv V.unop (((analytifyModules X).obj M).val.map g t) =
      ((analytifyModules X).obj N).val.map g (sectionEquiv U.unop t)
    apply (dst.sections V.unop).injective
    apply Subtype.ext
    funext z
    let k : V.unop ≤ U.unop := g.unop.le
    have hg : g = (homOfLE k).op := Subsingleton.elim _ _
    rw [hg]
    calc
      _ = (src.sections V.unop (((analytifyModules X).obj M).val.map (homOfLE k).op t)).val z :=
        congrArg (fun p ↦ p.val z) (coord V.unop _)
      _ = (src.sections U.unop t).val ⟨z.val, k z.2⟩ := src.restrict k t z
      _ = (dst.sections U.unop (sectionEquiv U.unop t)).val ⟨z.val, k z.2⟩ :=
        congrArg (fun p ↦ p.val ⟨z.val, k z.2⟩) (coord U.unop t).symm
      _ = _ := (dst.restrict k (sectionEquiv U.unop t) z).symm

/-- Statement: cocycle coordinates of `M` for `e` and of `N` for `e'`,
with `f (z + λ_l) · e' l z = e l z · f z` for a holomorphic nowhere-zero `f`, give an isomorphism of
the analytified modules (multiplication by `f` carries `e'`-sections to `e`-sections). -/
theorem nonempty_analytify_iso_of_cocycleCoordinates_coboundary_aux {X : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    {M N : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N)
    {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (h : HasCocycleCoordinates X M u e) (h' : HasCocycleCoordinates X N u e')
    (f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0)
    (hrel : ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e' l z = e l z * f z) :
    Nonempty ((analytifyModules X).obj M ≅ (analytifyModules X).obj N) := by
  obtain ⟨h''⟩ := h'.nonempty_twist N u e' f hf hf0
  have hfac : (fun l z ↦ e' l z * f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / f z) = e := by
    funext l z
    rw [div_eq_iff (hf0 z), mul_comm (e' l z)]
    exact hrel l z
  rw [hfac] at h''
  exact ⟨sameFactorAnalyticIso h h''⟩

end HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoStepsProofs

end
