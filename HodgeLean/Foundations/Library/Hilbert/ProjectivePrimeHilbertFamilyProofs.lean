module

public import HodgeLean.Foundations.Library.Hilbert.ProjectivePrimeHilbertFamilyDefs

import HodgeLean.Foundations.Library.Hilbert.AmpleFibreEuler
import HodgeLean.Foundations.Library.Hilbert.AmpleFibreSections
import HodgeLean.Foundations.Library.Hilbert.FibreComapSections
import HodgeLean.Foundations.Library.Hilbert.GeometricFibreDimension
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert
namespace ProjectivePrimeHilbertFamilyProofs

/-- An integral fibre subscheme with ample twists has a nonzero section polynomial of its dimension,
with the same polynomial after geometric field extension. Source: Hartshorne, Algebraic Geometry
(1977), I Theorem 7.5 and III Theorem 9.9 (citation not checked against the text); G34 v1.5, §6,
proof of Lemma 6.1 (checked against source). -/
theorem exists_isRelativeHilbertFamily_of_ample_aux : IntegralFibreHilbertFamilies := by
  intro S X f t J _ twist hample d hdim
  obtain ⟨L, hL, htwist, a, n, j, ha, hjClosed, hj, hproj⟩ := hample
  letI : IsClosedImmersion j := hjClosed
  let p := J.subschemeι ≫ pullback.snd f t
  let q := J.subschemeι ≫ pullback.fst f t
  let π := j ≫ ProjSpace.π ℂ n
  have hπ : π = p := hj
  letI : IsProper π := inferInstanceAs (IsProper (j ≫ ProjSpace.π ℂ n))
  letI : IsProper p := hπ ▸ (inferInstance : IsProper π)
  letI : Subsingleton ↥(Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  letI : Flat p := inferInstance
  have hlfp : LocallyOfFinitePresentation p :=
    inferInstance
  obtain ⟨ea⟩ := htwist a
  obtain ⟨ej⟩ := hproj
  let e : L.tensorPow a ≅ (Scheme.Modules.pullback j).obj (ProjSpace.twistingSheaf ℂ n) :=
    ea.symm ≪≫ ej ≪≫ (Scheme.Modules.pullback j).mapIso (Scheme.Modules.tensorPowOneIso _)
  obtain ⟨P, -, hP⟩ := ampleFibreEulerPolynomial π (ProjSpace.stdCoverPullback j) L hL d hdim.le
  obtain ⟨N, hN⟩ := ampleFibreSections_eventually j L hL a ha ⟨e⟩ P hP
  obtain ⟨hne, hdeg⟩ :=
    GeometricFibreDimension.ampleFibreSections_natDegree j L a ha ⟨e⟩ P ⟨N, fun m hm => (hN m hm).2⟩
  have hd : P.natDegree = d := by exact_mod_cast hdeg.symm.trans hdim
  refine ⟨P, hne, hd, inferInstanceAs (Flat p), hlfp,
    inferInstanceAs (QuasiCompact p), inferInstanceAs (QuasiSeparated p), ?_⟩
  intro K _ _ z
  letI : Algebra ℂ K := (Spec.preimage z).hom.toAlgebra
  have hz : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = z := Spec.map_preimage z
  rw [← hz]
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨em⟩ := htwist m
  let M := (Scheme.Modules.pullback q).obj (twist m)
  letI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent J.subscheme.ringCatSheaf).prop_of_iso em.symm
      (AmpleFibreSections.tensorPow_isQuasicoherent hL m)
  have hrank := hN m hm
  change Module.Finite ℂ (sectionModuleOverBase π (L.tensorPow m) ⊤) ∧
    (Module.finrank ℂ (sectionModuleOverBase π (L.tensorPow m) ⊤) : ℚ) = P.eval (m : ℚ) at hrank
  rw [hπ] at hrank
  have hM := ProjectiveFibreEulerField.sectionModuleOverBase_top_of_iso p em
  have hfin := (GeometricFibrePointIndependence.sectionsOverSpec_finite_iff p M).mpr
    (hM.1.mpr hrank.1)
  have hsec := (ProjectiveFibreEulerField.sectionsOverSpec_finrank_eq p M).trans hM.2
  have hcmp := fibreComap_sections_fieldExtension (K := K) f t J (twist m)
  exact ⟨hcmp.1.mpr hfin,
    (congrArg (fun r : ℕ => (r : ℚ)) (hcmp.2.trans hsec)).trans hrank.2⟩

#print axioms exists_isRelativeHilbertFamily_of_ample_aux

end ProjectivePrimeHilbertFamilyProofs
end HodgeLean.Foundations.Library.Hilbert
