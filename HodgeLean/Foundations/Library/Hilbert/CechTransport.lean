module

public import HodgeLean.Foundations.Library.Hilbert.GlobalEquations

@[expose] public section

/-! # Transport of native Čech cohomology by sectionwise isomorphisms -/

noncomputable section
open ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: bijective native cochain maps lift every cocycle to a cocycle.
Injectivity in the following degree detects closedness of the lift.
Source: cohomology invariance under a chain isomorphism; Hartshorne III.4. -/
theorem gradedCech_kernel_surjective {n : ℕ} {D E : GradedModule ℂ n}
    (f : GradedModule.Hom D E)
    (hf : ∀ i : ℕ, Function.Bijective (GradedModule.Hom.cochainMap f i)) (i : ℕ) :
    Function.Surjective (GradedModule.Hom.cochainMapKer f i) := by
  intro z
  obtain ⟨y, hy⟩ := (hf i).2 z.1
  have hclosed : GradedModule.d D i y = 0 := by
    apply (hf (i + 1)).1
    rw [map_zero]
    calc
      _ = GradedModule.d E i (GradedModule.Hom.cochainMap f i y) :=
        (LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm f i) y).symm
      _ = 0 := by rw [hy]; exact z.2
  exact ⟨⟨y, LinearMap.mem_ker.mpr hclosed⟩, Subtype.ext hy⟩

/-- Checked: bijective native cochain maps induce surjective cohomology maps.
Source: cohomology invariance under a chain isomorphism; Hartshorne III.4. -/
theorem gradedCech_HMap_surjective {n : ℕ} {D E : GradedModule ℂ n}
    (f : GradedModule.Hom D E)
    (hf : ∀ i : ℕ, Function.Bijective (GradedModule.Hom.cochainMap f i)) :
    ∀ i : ℕ, Function.Surjective (GradedModule.Hom.HMap f i)
  | 0 => gradedCech_kernel_surjective f hf 0
  | i + 1 => by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        obtain ⟨y, hy⟩ := gradedCech_kernel_surjective f hf (i + 1) z
        refine ⟨Submodule.Quotient.mk y, ?_⟩
        change Submodule.Quotient.mk (GradedModule.Hom.cochainMapKer f (i + 1) y) =
          Submodule.Quotient.mk z
        rw [hy]

/-- Checked: bijective native cochain maps also reflect cohomological boundaries.
A boundary preimage is lifted in the preceding degree, then injectivity detects
that the original cocycle is that boundary.
Source: cohomology invariance under a chain isomorphism; Hartshorne III.4. -/
theorem gradedCech_HMap_injective {n : ℕ} {D E : GradedModule ℂ n}
    (f : GradedModule.Hom D E)
    (hf : ∀ i : ℕ, Function.Bijective (GradedModule.Hom.cochainMap f i)) :
    ∀ i : ℕ, Function.Injective (GradedModule.Hom.HMap f i)
  | 0 => by
      intro x y hxy
      apply Subtype.ext
      apply (hf 0).1
      exact congrArg Subtype.val hxy
  | i + 1 => by
      apply (injective_iff_map_eq_zero _).mpr
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        change (Submodule.Quotient.mk (GradedModule.Hom.cochainMapKer f (i + 1) z) :
          GradedModule.H E (i + 1)) = 0 at hq
        obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
        obtain ⟨v, hv⟩ := (hf i).2 w
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        refine ⟨v, ?_⟩
        apply (hf (i + 1)).1
        calc
          _ = GradedModule.d E i (GradedModule.Hom.cochainMap f i v) :=
            (LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm f i) v).symm
          _ = GradedModule.d E i w := congrArg _ hv
          _ = GradedModule.Hom.cochainMap f (i + 1) z.1 := hw

/-- Checked: native cohomology is invariant under degreewise bijective cochain maps.
Source: cohomology invariance under a chain isomorphism; Hartshorne III.4. -/
theorem gradedCech_HMap_bijective {n : ℕ} {D E : GradedModule ℂ n}
    (f : GradedModule.Hom D E)
    (hf : ∀ i : ℕ, Function.Bijective (GradedModule.Hom.cochainMap f i)) (i : ℕ) :
    Function.Bijective (GradedModule.Hom.HMap f i) :=
  ⟨gradedCech_HMap_injective f hf i, gradedCech_HMap_surjective f hf i⟩

#print axioms gradedCech_kernel_surjective
#print axioms gradedCech_HMap_surjective
#print axioms gradedCech_HMap_injective
#print axioms gradedCech_HMap_bijective

end HodgeLean.Foundations.Library.Hilbert
