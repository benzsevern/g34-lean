module

public import HodgeLean.Foundations.Library.BaseChange.CechOpenRestriction

@[expose] public section

/-! # Clearing denominators with the original coefficient action -/
noncomputable section
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.OModulePresheaf
open Scheme.TwoAffineOpenCover
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f)

/-- The section of the structure sheaf induced by a base coefficient. -/
def baseSection (_F : OModulePresheaf f) (U : X.Opens) (r : R) : Γ(X, U) :=
  (algebraOfHom f U).algebraMap r

theorem res_baseSection {U V : X.Opens} (h : U ≤ V) (r : R) :
    (X.presheaf.map (homOfLE h).op).hom (F.baseSection V r) = F.baseSection U r :=
  by
    letI := algebraOfHom f V
    letI := algebraOfHom f U
    exact (restrictAlgHom f h).commutes r

theorem baseSection_pow (U : X.Opens) (r : R) (n : ℕ) :
    F.baseSection U (r ^ n) = F.baseSection U r ^ n :=
  map_pow (algebraOfHom f U).algebraMap r n

theorem baseSection_smul (U : X.Opens) (r : R) (z : F.obj U) :
    F.baseSection U r • z = r • z := by
  letI := algebraOfHom f U
  exact IsScalarTower.algebraMap_smul Γ(X, U) r z

theorem basicOpen_baseSection (U : X.Opens) (r : R) :
    X.basicOpen (F.baseSection U r) =
      X.basicOpen (F.baseSection ⊤ r) ⊓ U := by
  rw [← F.res_baseSection (le_top : U ≤ ⊤) r, X.basicOpen_res, inf_comm]

/-- A power of a base coefficient clears denominators on an arbitrary
affine open, with its original structural scalar action.
Source: Hartshorne, Algebraic Geometry, II.5.1, localization of sections. -/
theorem exists_section_lift_pow (hF : F.IsQuasicoherent) (V : X.affineOpens)
    (r : R) (z : F.obj (X.basicOpen (F.baseSection ⊤ r) ⊓ V.1)) :
    ∃ (n : ℕ) (b : F.obj V.1), F.res inf_le_right b = r ^ n • z := by
  obtain ⟨hs, _⟩ := hF V (F.baseSection V.1 r)
  have h := F.basicOpen_baseSection V.1 r
  obtain ⟨n, b, hb⟩ := hs (F.res (le_of_eq h) z)
  rw [map_pow, F.res_baseSection, ← F.baseSection_pow,
    F.baseSection_smul] at hb
  have hb' := congrArg (F.res (le_of_eq h.symm)) hb
  rw [map_smul, F.res_res, F.res_res, F.res_refl_apply] at hb'
  exact ⟨n, b, hb'⟩
/-- A section which vanishes on a base distinguished open is killed by
a power of that coefficient on the original affine open.
Source: Hartshorne, Algebraic Geometry, II.5.1, localization of sections. -/
theorem exists_pow_kills_section (hF : F.IsQuasicoherent) (V : X.affineOpens)
    (r : R) (z : F.obj V.1)
    (hz : F.res (inf_le_right : X.basicOpen (F.baseSection ⊤ r) ⊓ V.1 ≤ V.1) z = 0) :
    ∃ n : ℕ, r ^ n • z = 0 := by
  obtain ⟨_, hk⟩ := hF V (F.baseSection V.1 r)
  have h := F.basicOpen_baseSection V.1 r
  have hz' : F.res (X.basicOpen_le (F.baseSection V.1 r)) z = 0 := by
    have hh := congrArg (F.res (le_of_eq h)) hz
    rw [F.res_res, map_zero] at hh
    exact hh
  obtain ⟨n, hn⟩ := hk z hz'
  refine ⟨n, ?_⟩
  rw [← F.baseSection_pow, F.baseSection_smul] at hn
  exact hn

#print axioms baseSection
#print axioms res_baseSection
#print axioms baseSection_pow
#print axioms baseSection_smul
#print axioms basicOpen_baseSection
#print axioms exists_section_lift_pow
#print axioms exists_pow_kills_section
end AlgebraicGeometry.OModulePresheaf
