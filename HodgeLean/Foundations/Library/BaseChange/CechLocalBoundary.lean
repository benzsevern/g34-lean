module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

/-! # Patching power multiples of native Čech boundaries

Checked: the differential and its image here are the original restriction
differential. Different basic opens may require different exponents.
-/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f)
    (K : X.OrderedAffineCover)

/-- Power-multiple boundaries on basic opens covering the coefficient
spectrum patch to an actual boundary, without a finiteness assumption.
Source: Hartshorne, Algebraic Geometry, III.3.5, clearing denominators. -/
theorem boundary_of_basicOpen_cover (s : Set R)
    (hs : (⨆ r : s, PrimeSpectrum.basicOpen (r : R)) = ⊤)
    (q : ℕ) (z : F.cochain K (q + 1))
    (hz : ∀ r : s, ∃ (n : ℕ) (b : F.cochain K q),
      F.d K q b = (r : R) ^ n • z) :
    ∃ b : F.cochain K q, F.d K q b = z := by
  apply (LinearMap.range (F.d K q)).mem_of_span_eq_top_of_smul_pow_mem s
    (PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp (by simpa only [iSup_subtype] using hs)) z
  intro r
  obtain ⟨n, b, hb⟩ := hz r
  exact ⟨n, b, hb⟩

#print axioms boundary_of_basicOpen_cover

end AlgebraicGeometry.OModulePresheaf
