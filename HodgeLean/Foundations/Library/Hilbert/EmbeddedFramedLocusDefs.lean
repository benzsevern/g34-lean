module

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyDefs
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

/-- The affine test for a complex coefficient algebra.
Source: Mathlib v4.36.0, Definition `AlgebraicGeometry.Spec`. -/
abbrev coefficientSpec (R : Type) [CommRing R] [Algebra ℂ R] : Over (Spec ↧ℂ) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

/-- An affine test map induced by a change of coefficient algebra.
Source: Mathlib v4.36.0, Lemma `AlgebraicGeometry.Spec.map_comp`. -/
def coefficientSpecMap {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (a : R →ₐ[ℂ] S) :
    coefficientSpec S ⟶ coefficientSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom a.toRingHom)) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = _
    rw [← Spec.map_comp]
    exact congrArg (fun f : ℂ →+* S ↦ Spec.map (CommRingCat.ofHom f))
      (RingHom.ext a.commutes))

/-- Each evaluation on the refined coefficient ring extends its original evaluation.
Source: Mathlib v4.36.0, Lemma `AlgHom.comp_apply`. -/
def EvaluationsOver {R S W : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (a : R →ₐ[ℂ] S)
    (q : W → R →ₐ[ℂ] ℂ) (q' : W → S →ₐ[ℂ] ℂ) : Prop :=
  ∀ w : W, (q' w).comp a = q w

#print axioms coefficientSpec
#print axioms coefficientSpecMap
#print axioms EvaluationsOver

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
