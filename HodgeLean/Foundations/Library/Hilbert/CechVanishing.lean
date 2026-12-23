module

public import HodgeLean.Foundations.Library.Hilbert.IdealCech
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistPositiveVanishing

@[expose] public section

/-! # Vanishing tools for the native ideal Čech complexes -/

noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_Presentation_finite_H_of_ses.ProjSpaceCech.GradedModule

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: vanishing in the free term and the next kernel cohomology forces
vanishing in the presented module. The proof uses the native connecting map.
Source: the long exact cohomology sequence; Nitsure, §2, hyperplane/vanishing induction. -/
theorem cech_subsingleton_of_presentation {n : ℕ} {D : GradedModule ℂ n}
    (σ : GradedModule.Presentation D) (j : ℕ)
    [Subsingleton (GradedModule.H σ.F (j + 1))]
    [Subsingleton (GradedModule.H σ.ker (j + 1 + 1))] :
    Subsingleton (GradedModule.H D (j + 1)) := by
  have hz : ∀ q : GradedModule.H D (j + 1), q = 0 := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      have hδ : delta0 σ (j + 1) z = 0 := Subsingleton.elim _ _
      obtain ⟨f, hf⟩ := ker_delta0_le σ (j + 1) hδ
      have hF : Subsingleton (GradedModule.H σ.F (j + 1)) := inferInstance
      have hf0 : (Submodule.Quotient.mk f : GradedModule.H σ.F (j + 1)) = 0 :=
        hF.elim _ _
      obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hf0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨GradedModule.Hom.cochainMap σ.hom j g, ?_⟩
      calc
        _ = GradedModule.Hom.cochainMap σ.hom (j + 1) (GradedModule.d σ.F j g) :=
          LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm σ.hom j) g
        _ = GradedModule.Hom.cochainMap σ.hom (j + 1) f.1 := congrArg _ hg
        _ = z.1 := congrArg Subtype.val hf
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Checked: a nonnegative shifted free polynomial module has no positive native
Čech cohomology, via the existing comparison with the computed twisting complex.
Source: projective-space twisting-sheaf cohomology; Nitsure, §2;
ProjSpaceCech.Twist.subsingleton_cohomology_succ_of_nonneg. -/
theorem free_cech_subsingleton_of_nonneg (n : ℕ) (t : ℤ) (ht : 0 ≤ t) (j : ℕ) :
    Subsingleton (GradedModule.H (GradedModule.FD ℂ n t) (j + 1)) := by
  haveI := Twist.subsingleton_cohomology_succ_of_nonneg ℂ n t ht j
  exact (Classical.choice (GradedModule.nonempty_HEquiv_FD ℂ n t (j + 1))).symm.injective.subsingleton

/-- Checked: shifting a constructed finite presentation shifts its actual kernel.
Source: the graded presentation/kernel sequence; Nitsure, §2. -/
theorem shiftGradedPresentation_kernel {n : ℕ} {D : GradedModule ℂ n}
    (σ : GradedModule.Presentation D) (t : ℤ) :
    (shiftGradedPresentation σ t).ker = σ.ker.shift t := by
  simp only [GradedModule.Presentation.ker, GradedModule.Presentation.F,
    GradedModule.sub, shiftGradedPresentation, GradedModule.shift, GradedModule.pi,
    GradedModule.FD, GradedModule.Presentation.K]
  congr 1
  funext d
  congr 1
  congr 1
  funext j
  congr 1
  omega

/-- Checked: a shifted presentation's free term has no positive cohomology when
all its summand twists are nonnegative.
Source: cohomology of sums of twisting sheaves; Nitsure, §2. -/
theorem presentation_free_cech_vanishing {n : ℕ} {D : GradedModule ℂ n}
    (σ : GradedModule.Presentation D) (t : ℤ)
    (ht : ∀ k, 0 ≤ σ.d₀ k + t) (j : ℕ) :
    Subsingleton (GradedModule.H (shiftGradedPresentation σ t).F (j + 1)) := by
  haveI : ∀ k, Subsingleton (GradedModule.H (GradedModule.FD ℂ n (σ.d₀ k + t)) (j + 1)) :=
    fun k => free_cech_subsingleton_of_nonneg n _ (ht k) j
  exact (Classical.choice (GradedModule.nonempty_HEquiv_pi
    (fun k => GradedModule.FD ℂ n (σ.d₀ k + t)) (j + 1))).injective.subsingleton

/-- Checked: a finite free presentation has a common twist threshold for vanishing
of all positive cohomology of its free term.
Source: finite sums of twists of projective-space line bundles; Nitsure, §2. -/
theorem presentation_free_cech_eventual_vanishing {n : ℕ} {D : GradedModule ℂ n}
    (σ : GradedModule.Presentation D) :
    ∃ m : ℕ, ∀ t : ℤ, (m : ℤ) ≤ t → ∀ j : ℕ,
      Subsingleton (GradedModule.H (shiftGradedPresentation σ t).F (j + 1)) := by
  obtain ⟨b, hb⟩ := (Set.finite_range σ.d₀).bddBelow
  refine ⟨(-b).toNat, fun t ht j => presentation_free_cech_vanishing σ t (fun k => ?_) j⟩
  have hk := hb (Set.mem_range_self k)
  omega

/-- Checked: each positive native Čech degree of a finitely presented graded
module vanishes in sufficiently large twists. Descending cohomological induction
terminates at the length of the actual coordinate cover.
Source: Serre vanishing via finite graded presentations; Nitsure, §§2–3. -/
theorem graded_cech_eventual_vanishing (n : ℕ) (D : GradedModule ℂ n)
    (hD : GradedModule.IsFG D) (j : ℕ) :
    ∃ m : ℕ, ∀ t : ℤ, (m : ℤ) ≤ t →
      Subsingleton (GradedModule.H (D.shift t) (j + 1)) := by
  suffices h : ∀ j, ∀ (D : GradedModule ℂ n), GradedModule.IsFG D →
      ∃ m : ℕ, ∀ t : ℤ, (m : ℤ) ≤ t →
        Subsingleton (GradedModule.H (D.shift t) (j + 1)) from h j D hD
  intro j
  induction j using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨n, fun j hj D _ => ⟨0, fun t _ => ?_⟩⟩
    exact GradedModule.subsingleton_cohomology_of_lt (D.shift t) (by omega)
  | step j IH =>
    intro D ⟨σ⟩
    obtain ⟨mK, hK⟩ := IH (j + 1) (Nat.lt_succ_self j) σ.ker
      (GradedModule.Presentation.ker_isFG σ)
    obtain ⟨mF, hF⟩ := presentation_free_cech_eventual_vanishing σ
    refine ⟨max mK mF, fun t ht => ?_⟩
    have htK : (mK : ℤ) ≤ t := by omega
    have htF : (mF : ℤ) ≤ t := by omega
    haveI := hF t htF j
    haveI : Subsingleton (GradedModule.H (shiftGradedPresentation σ t).ker (j + 1 + 1)) := by
      rw [shiftGradedPresentation_kernel]
      exact hK t htK
    exact cech_subsingleton_of_presentation (shiftGradedPresentation σ t) j

/-- Checked: a single threshold suffices for all positive Čech degrees of one
finitely presented graded module. Degrees above the cover length vanish identically.
Source: Serre vanishing; Nitsure, §§2–3. -/
theorem graded_cech_eventual_vanishing_all (n : ℕ) (D : GradedModule ℂ n)
    (hD : GradedModule.IsFG D) :
    ∃ m : ℕ, ∀ t : ℤ, (m : ℤ) ≤ t → ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift t) i) := by
  classical
  choose m hm using graded_cech_eventual_vanishing n D hD
  refine ⟨(Finset.range n).sup m, fun t ht i hi => ?_⟩
  by_cases hn : n < i
  · exact GradedModule.subsingleton_cohomology_of_lt (D.shift t) hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hj : j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  apply hm j t
  have hjm := Finset.le_sup (f := m) hj
  omega

/-- Checked: every actual polynomial ideal has eventual vanishing of all positive
native Čech cohomology in one common twist range. The bound may depend on the ideal.
Source: Serre vanishing applied to the ideal sheaf; Nitsure, §§2–3. -/
theorem ideal_cech_eventual_vanishing (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∃ m : ℕ, ∀ t : ℤ, (m : ℤ) ≤ t → ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H ((idealCechModule n I).shift t) i) :=
  graded_cech_eventual_vanishing_all n _ ⟨idealCechPresentation n I⟩

/-- Checked: each ideal has an individual Castelnuovo–Mumford vanishing bound,
expressed using the actual native Čech cohomology in degrees m-i.
Uniformity in the Hilbert polynomial is not asserted here.
Source: Serre vanishing and the definition of m-regularity; Nitsure, §2. -/
theorem ideal_cech_individual_regularity (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∃ m : ℕ, ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H ((idealCechModule n I).shift ((m : ℤ) - i)) i) := by
  obtain ⟨b, hb⟩ := ideal_cech_eventual_vanishing n I
  refine ⟨b + n, fun i hi => ?_⟩
  by_cases hn : n < i
  · exact GradedModule.subsingleton_cohomology_of_lt _ hn
  apply hb _ ?_ i hi
  omega

#print axioms ideal_cech_individual_regularity

#print axioms graded_cech_eventual_vanishing_all
#print axioms ideal_cech_eventual_vanishing

#print axioms graded_cech_eventual_vanishing

#print axioms presentation_free_cech_vanishing
#print axioms presentation_free_cech_eventual_vanishing

#print axioms shiftGradedPresentation_kernel

#print axioms cech_subsingleton_of_presentation
#print axioms free_cech_subsingleton_of_nonneg

end HodgeLean.Foundations.Library.Hilbert
