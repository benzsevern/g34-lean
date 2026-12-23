module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Maps

/-! # The coefficient ideal of a linear map into a projective module (H-hilb U9, sub-statement 1)

For a commutative ring `R`, an `R`-module `E`, a projective `R`-module `F` and `φ : E →ₗ[R] F`,
there is an ideal `I` of `R` such that, for every `R`-algebra `B`, the base change `B ⊗ φ`
vanishes exactly when `I` maps to zero in `B`. The ideal is spanned by the values `g (φ e)` of all
linear forms `g : F →ₗ[R] R`; a projective `F` has enough coordinate forms (a dual basis) to
detect `B ⊗ φ = 0`. Algebra only: no scheme or sheaf appears.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace HodgeLean.Foundations.Library.Algebra

/-- The coefficient ideal of `φ : E →ₗ[R] F`: the ideal of `R` spanned by the values `g (φ e)` of
all linear forms `g : F →ₗ[R] R` on the image of `φ`. Source: Grothendieck, EGA III₂, Publ. Math.
IHÉS 17 (1963), Thm. 7.7.6 (a coherent module whose dual represents the maps into a flat sheaf,
which cuts out their vanishing) (citation not checked against the text); Mathlib,
`Module.projective_def` (dual basis of a projective module). -/
def baseChangeCoefficientIdeal {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E]
    [Module R E] [AddCommGroup F] [Module R F] (φ : E →ₗ[R] F) : Ideal R :=
  Ideal.span {r | ∃ (g : F →ₗ[R] R) (e : E), g (φ e) = r}

/-- The coefficient ideal cuts out the vanishing of `B ⊗ φ`: for a projective target `F` and every
`R`-algebra `B`, `baseChangeCoefficientIdeal φ` maps to zero in `B` exactly when
`φ.baseChange B = 0`. Source: Grothendieck, EGA III₂, Publ. Math. IHÉS 17 (1963), Thm. 7.7.6 (a
coherent module whose dual represents the maps into a flat sheaf, which cuts out their vanishing)
(citation not checked against the text); Mathlib, `Module.projective_def` (dual basis of a
projective module). -/
theorem baseChangeCoefficientIdeal_le_ker_iff {R : Type*} [CommRing R] {E F : Type*}
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [Module.Projective R F]
    (φ : E →ₗ[R] F) (B : Type*) [CommRing B] [Algebra R B] :
    baseChangeCoefficientIdeal φ ≤ RingHom.ker (algebraMap R B) ↔ φ.baseChange B = 0 := by
  rw [baseChangeCoefficientIdeal, Ideal.span_le]
  constructor
  · intro hI
    obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R F›
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul b e =>
      rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, ← hs (φ e),
        Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hc : algebraMap R B (s (φ e) x) = 0 :=
        RingHom.mem_ker.mp (hI ⟨(Finsupp.lapply x).comp s, e, rfl⟩)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, hc, zero_mul, TensorProduct.zero_tmul]
    | add z w hz hw => simp only [map_add, hz, hw, LinearMap.zero_apply, add_zero]
  · intro h0
    rintro r ⟨g, e, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have h1 := LinearMap.congr_fun h0 ((1 : B) ⊗ₜ[R] e)
    rw [LinearMap.baseChange_tmul, LinearMap.zero_apply] at h1
    have h2 := congrArg (fun z => TensorProduct.rid R B (g.baseChange B z)) h1
    simp only [LinearMap.baseChange_tmul, map_zero, TensorProduct.rid_tmul] at h2
    rwa [Algebra.smul_def, mul_one] at h2

/-- Sub-statement 1 of the U9 split (the coefficient ideal): for a projective target `F`, the
vanishing of `B ⊗ φ` over all `R`-algebras `B` is cut out by one ideal of `R`. Source: Grothendieck,
EGA III₂, Publ. Math. IHÉS 17 (1963), Thm. 7.7.6 (a coherent module whose dual represents the maps
into a flat sheaf, which cuts out their vanishing) (citation not checked against the text); Mathlib,
`Module.projective_def` (dual basis of a projective module). -/
theorem exists_ideal_le_ker_iff_baseChange_eq_zero {R : Type*} [CommRing R] {E F : Type*}
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [Module.Projective R F]
    (φ : E →ₗ[R] F) :
    ∃ I : Ideal R, ∀ (B : Type*) [CommRing B] [Algebra R B],
      I ≤ RingHom.ker (algebraMap R B) ↔ φ.baseChange B = 0 :=
  ⟨baseChangeCoefficientIdeal φ, fun B _ _ => baseChangeCoefficientIdeal_le_ker_iff φ B⟩

#print axioms baseChangeCoefficientIdeal_le_ker_iff
#print axioms exists_ideal_le_ker_iff_baseChange_eq_zero

end HodgeLean.Foundations.Library.Algebra
