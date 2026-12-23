module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames

/-! # The constant cocycle on a marked uniformization -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.TrivialCocycleProofs

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

private def coverOpen (u : MarkedUniformization X) (U : Opens (ComplexPoint X))
    (z : u.domain 0 U) : U :=
  ⟨u.cover (z.val + 0), z.2⟩

private theorem coverOpen_surjective (u : MarkedUniformization X) (U : Opens (ComplexPoint X)) :
    Function.Surjective (coverOpen u U) := by
  intro x
  obtain ⟨z, hz⟩ := u.surjective_cover x.val
  have hp : u.cover (z + 0) = x.val := (congrArg u.cover (add_zero z)).trans hz
  have hzU : z ∈ u.domain 0 U := by
    change u.cover (z + 0) ∈ U
    rw [hp]
    exact x.2
  exact ⟨⟨z, hzU⟩, Subtype.ext hp⟩

private theorem invariant_descends (u : MarkedUniformization X) (U : Opens (ComplexPoint X))
    (s : u.cocycleSectionsOn (fun _ _ ↦ 1) U) :
    ∃ g : (analyticRing X).obj.obj (op U), ∀ z : u.domain 0 U,
      (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
        (coverOpen u U z) = s.val z := by
  let chooseLift := (coverOpen_surjective u U).hasRightInverse.choose
  have lift_spec : Function.RightInverse chooseLift (coverOpen u U) :=
    (coverOpen_surjective u U).hasRightInverse.choose_spec
  let g : U → ℂ := fun x ↦ s.val (chooseLift x)
  have hg (z : u.domain 0 U) : g (coverOpen u U z) = s.val z := by
    let w := chooseLift (coverOpen u U z)
    have hcover : u.cover w.val = u.cover z.val := by
      have he : u.cover (w.val + 0) = u.cover (z.val + 0) :=
        congrArg Subtype.val (lift_spec (coverOpen u U z))
      simpa only [add_zero] using he
    obtain ⟨l, hl⟩ := (u.fibres z.val w.val).mp hcover.symm
    have hw : w = u.shift l z := Subtype.ext hl
    change s.val w = s.val z
    rw [hw]
    exact (s.property.2 l z).trans (one_mul _)
  have hHol : (f4_analytification X).IsHolFun g := by
    apply (u.holomorphic_iff U g).mpr
    obtain ⟨extension, hDifferentiable, hExtension⟩ := s.property.1
    have subsetDomain : u.cover ⁻¹' (U : Set (ComplexPoint X)) ⊆ u.domain 0 U := by
      intro z hz
      change u.cover (z + 0) ∈ U
      rwa [add_zero]
    refine ⟨extension, hDifferentiable.mono subsetDomain, fun z ↦ ?_⟩
    let lift : u.domain 0 U := ⟨z.val, subsetDomain z.2⟩
    have hpoint : (⟨u.cover z.val, z.2⟩ : U) = coverOpen u U lift :=
      Subtype.ext (congrArg u.cover (add_zero z.val).symm)
    exact (congrArg g hpoint).trans ((hg lift).trans (hExtension lift))
  exact ⟨⟨g, hHol⟩, hg⟩

/-- The constant frame in trivial cocycle coordinates descends to the analytic structure module.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1
(citation not checked against the text). -/
theorem analyticUnit_of_one_cocycle (L : Line X.left) (u : MarkedUniformization X)
    (h : HasCocycleCoordinates X L.module u (fun _ _ ↦ 1)) :
    Nonempty ((AnalyticPullback.analytifiedLine X L).module ≅ (trivialAnalyticLine X).module) := by
  let M := (analytifyModules X).obj L.module
  let one : u.cocycleSectionsOn (fun _ _ ↦ 1) ⊤ :=
    ⟨fun _ ↦ 1, ⟨fun _ ↦ 1, differentiableOn_const 1, fun _ ↦ rfl⟩,
      fun _ _ ↦ (one_mul 1).symm⟩
  let frame := (h.sections ⊤).symm one
  let f := globalSectionMorph (analyticRing X) M frame
  have eval (U : Opens (ComplexPoint X)) (g : (analyticRing X).obj.obj (op U))
      (z : u.domain 0 U) :
      (h.sections U (f.val.app (op U) g)).val z =
      (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
        (coverOpen u U z) := by
    let s : M.val.obj (op U) := M.val.map (homOfLE (le_top : U ≤ ⊤)).op frame
    change (h.sections U (g • s)).val z = _
    have hs : (h.sections U s).val z = 1 := by
      change (h.sections U (M.val.map (homOfLE (le_top : U ≤ ⊤)).op frame)).val z = _
      rw [h.restrict le_top frame z]
      change (h.sections ⊤ ((h.sections ⊤).symm one)).val _ = _
      rw [AddEquiv.apply_symm_apply]
    calc
      _ = (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
          (coverOpen u U z) * (h.sections U s).val z := h.smul U g s z
      _ = _ := by rw [hs, mul_one]
  have bijective (U : Opens (ComplexPoint X)) : Function.Bijective (f.val.app (op U)) := by
    constructor
    · intro g k hk
      apply Subtype.ext
      funext x
      obtain ⟨z, rfl⟩ := coverOpen_surjective u U x
      exact (eval U g z).symm.trans ((congrArg (fun q ↦ (h.sections U q).val z) hk).trans
        (eval U k z))
    · intro t
      obtain ⟨g, hg⟩ := invariant_descends u U (h.sections U t)
      refine ⟨g, (h.sections U).injective (Subtype.ext (funext fun z ↦ ?_))⟩
      exact (eval U g z).trans (hg z)
  let isoAt (V : (Opens (ComplexPoint X))ᵒᵖ) :=
    (LinearEquiv.ofBijective (f.val.app V).hom (bijective V.unop)).toModuleIso
  let e : (SheafOfModules.unit (analyticRing X)).val ≅ M.val :=
    PresheafOfModules.isoMk isoAt (fun _ _ g ↦ f.val.naturality g)
  change Nonempty (M ≅ SheafOfModules.unit (analyticRing X))
  exact ⟨(SheafOfModules.forget (analyticRing X)).preimageIso
    (X := M) (Y := SheafOfModules.unit (analyticRing X)) e.symm⟩

#print axioms analyticUnit_of_one_cocycle

end HodgeLean.Foundations.Library.Families.TrivialCocycleProofs
