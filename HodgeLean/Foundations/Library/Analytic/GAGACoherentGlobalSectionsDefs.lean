module

public import HodgeLean.Foundations.Library.Analytic.GAGALineGlobalSections
public import HodgeLean.Foundations.LefschetzOneOne.GagaHomSectionLifting
public import HodgeLean.Foundations.LefschetzOneOne.GagaLineIsoReflection
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_isCoherent_ofModules_of_locallyTrivial
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_ofModules_of_locallyTrivial

/-! # Degree-zero GAGA for the actual coherent module comparison -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic

/-- Surjectivity on global sections of a coherent algebraic module, in the scope of the
existing analytification functor.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 1. -/
structure GAGACoherentGlobalSectionSurjectivity : Prop where
  lift (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (M : X.left.Modules) (hcoh : (OModulePresheaf.ofModules X.hom M).IsCoherent)
    (hqc : (OModulePresheaf.ofModules X.hom M).IsQuasicoherent) :
    Function.Surjective (analytifyGlobalSection X M)

/-- The line specialization used by unit 4e, on the very same analytification map.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 1. -/
theorem GAGACoherentGlobalSectionSurjectivity.line (G : GAGACoherentGlobalSectionSurjectivity)
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) : Function.Surjective (analytifyGlobalSection X L.module) := by
  have ht : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L.module ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial x
    exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.module).symm ≪≫ e⟩⟩
  exact G.lift X L.module
    (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial X.hom L.module ht)
    (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial X.hom L.module ht)

/-- Coherent degree-zero GAGA implies its line-bundle form.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 1. -/
theorem GAGACoherentGlobalSectionSurjectivity.toLine (G : GAGACoherentGlobalSectionSurjectivity) :
    GAGALineGlobalSectionSurjectivity :=
  fun X _ _ _ L => G.line X L

/-- An analytic isomorphism between two given lines on a projective complex scheme.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 2. -/
structure AnalyticLineComparison (X : Over (Spec ↧ℂ)) (M N : X.left.Modules) where
  [integral : IsIntegral X.left]
  [smooth : Smooth X.hom]
  [projective : IsProjective X.hom]
  source : Line X.left
  target : Line X.left
  source_eq : source.module = M
  target_eq : target.module = N
  iso : (analytifyModules X).obj source.module ≅ (analytifyModules X).obj target.module

/-- Lift the given comparison of lines using degree zero on the Hom line.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 2. -/
theorem AnalyticLineComparison.nonempty_iso {X : Over (Spec ↧ℂ)} {M N : X.left.Modules}
    (C : AnalyticLineComparison X M N) (G : GAGALineGlobalSectionSurjectivity) :
    Nonempty (M ≅ N) := by
  letI := C.integral
  letI := C.smooth
  letI := C.projective
  obtain ⟨f, hf⟩ := lineMap_lift_from_actual_homSections X C.source C.target
    (G X (algebraicHomLine C.source C.target)) C.iso.hom
  have hf' : (analytifyModules X).map f = C.iso.hom := hf
  letI : IsIso ((analytifyModules X).map f) := by
    rw [hf']
    infer_instance
  letI : IsIso f := algebraic_line_map_isIso_of_analytic X C.source C.target f
  exact ⟨eqToIso C.source_eq.symm ≪≫ asIso f ≪≫ eqToIso C.target_eq⟩

end HodgeLean.Foundations.Library.Analytic

#print axioms HodgeLean.Foundations.Library.Analytic.GAGACoherentGlobalSectionSurjectivity.line
#print axioms HodgeLean.Foundations.Library.Analytic.GAGACoherentGlobalSectionSurjectivity.toLine
#print axioms HodgeLean.Foundations.Library.Analytic.AnalyticLineComparison.nonempty_iso
