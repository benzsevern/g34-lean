module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- A map from a short complex with zero differentials is a quasi-isomorphism
when it identifies its middle module with the target cycles, and the target
has no incoming boundaries.
Source: Hartshorne, Algebraic Geometry, III.1, cohomology of complexes. -/
theorem shortComplex_quasiIso_of_unique_cycles
    {A : Type u} [CommRing A] {S T : ShortComplex (ModuleCat.{u} A)}
    (φ : S ⟶ T) (hf : S.f = 0) (hg : S.g = 0) (ht : T.f = 0)
    (h : ∀ z : T.X₂, T.g z = 0 → ∃! x : S.X₂, φ.τ₂ x = z) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff_isIso_liftCycles φ hf hg ht,
    ConcreteCategory.isIso_iff_bijective]
  let j := T.liftCycles φ.τ₂ (by rw [φ.comm₂₃, hg, Limits.zero_comp])
  have hj (x : S.X₂) : T.iCycles (j x) = φ.τ₂ x :=
    congrArg (fun f : S.X₂ ⟶ T.X₂ => f x) (T.liftCycles_i _ _)
  have hz (z : T.cycles) : T.g (T.iCycles z) = 0 :=
    congrArg (fun f : T.cycles ⟶ T.X₃ => f z) T.iCycles_g
  change Function.Bijective j
  constructor
  · intro x y hxy
    obtain ⟨w, _, hw⟩ := h _ (hz (j x))
    exact (hw x (hj x).symm).trans
      (hw y ((hj y).symm.trans (congrArg (fun z => T.iCycles z) hxy.symm))).symm
  · intro z
    obtain ⟨x, hx, _⟩ := h _ (hz z)
    refine ⟨x, ?_⟩
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    exact (hj x).trans hx

/-- An augmentation concentrated in degree zero is a quasi-isomorphism
if initial cocycles have unique lifts and all positive cocycles are boundaries.
Source: Hartshorne, Algebraic Geometry, III.4.5, exact augmented rows. -/
theorem initialColumn_quasiIso
    {A : Type u} [CommRing A] (X : ModuleCat.{u} A)
    (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (φ : (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℕ) 0).obj X ⟶ C)
    (hinitial : ∀ z : C.X 0, C.d 0 1 z = 0 →
      ∃! x : ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℕ) 0).obj X).X 0,
        φ.f 0 x = z)
    (hpositive : ∀ (q : ℕ) (z : C.X (q + 1)), C.d (q + 1) (q + 2) z = 0 →
      ∃ x : C.X q, C.d q (q + 1) x = z) :
    QuasiIso φ := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    apply shortComplex_quasiIso_of_unique_cycles
    · exact HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 X 0 0
    · exact HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 X 0 1
    · exact C.shape 0 0 (by simp only [ComplexShape.up_Rel]; omega)
    · exact hinitial
  | succ q =>
    have hs := HomologicalComplex.exactAt_single_obj
      (ComplexShape.up ℕ) 0 X (q + 1) (by omega)
    apply (quasiIsoAt_iff_exactAt φ (q + 1) hs).mpr
    rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact congrArg (fun f : C.X q ⟶ C.X (q + 2) => f x) (C.d_comp_d _ _ _)
    · intro z hz
      exact hpositive q z hz

#print axioms shortComplex_quasiIso_of_unique_cycles
#print axioms initialColumn_quasiIso
end HodgeLean.Foundations.Library.BaseChange
