module

public import HodgeLean.Papers.IsogWeilTransportProofs

@[expose] public section

noncomputable section

set_option maxRecDepth 2000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters

/-! # Weil-class algebraicity under isogeny

The Weil-plane comparison supplies transport without a dimension or positivity premise on the
carrier. The paper-facing statements restrict it to positive-dimensional polarized Weil type
at ℚ(√−3), via the cohomological quadratic action on rational H¹.
-/

namespace HodgeLean.Papers

/-- The K-linear pullback identifies the Weil planes in their common cohomological degree.
Source: G32 v0.16, §2, Lemma 2.2, first sentence and its proof. -/
theorem wtr_weilPlane_pullback {P Q : g32t_Sixfold} (f : P.X ⟶ Q.X)
    [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : letI := (torusCohomology_cupProductOf P.X).finite; P.W.IsWeilType) :
    ∃ (hQ : letI := (torusCohomology_cupProductOf Q.X).finite; Q.W.IsWeilType)
      (h : IsogWeilTransportDefs.weilCodim Q = IsogWeilTransportDefs.weilCodim P),
      ((IsogWeilTransportDefs.weilPlane Q hQ).map
        (HQ.castEquiv Q.X (congrArg (fun k : ℕ => 2 * k) h)).toLinearMap).map
          (homPullback f (2 * IsogWeilTransportDefs.weilCodim P)) =
        IsogWeilTransportDefs.weilPlane P hP :=
  wtr_weilPlane_pullback_aux f hf hJ hP

/-- Weil-class algebraicity is invariant under a K-linear polarized isogeny.
Source: G32 v0.16, §2, Lemma 2.2, first sentence; van Geemen, LNM 1594 (1994), §5.2. -/
theorem wtr_weilAlg_iff_of_KIsog {n : ℕ} (P Q : wtr_Variety n) (h : wtr_KIsog P Q) :
    wtr_WeilAlg P ↔ wtr_WeilAlg Q :=
  wtr_weilAlg_iff_of_KIsog_aux (n := n) P Q h

/-- The generic transport theorem gives G32 transport via the common carrier and predicates.
Source: G32 v0.16, §2, Lemma 2.2, first sentence. -/
theorem g32t_weilAlg_iff_of_KIsog (P Q : g32t_Sixfold) (h : g32t_KIsog P Q) :
    g32t_WeilAlg P ↔ g32t_WeilAlg Q :=
  g32t_weilAlg_iff_of_KIsog_aux P Q h

/-- Pullback identifies the Weil planes of positive-dimensional polarized Weil-type varieties.
Source: G32 v0.16, §2, Definition 2.1 and proof of Lemma 2.2. -/
theorem wtr_weilPlane_pullback_paper {n : ℕ} (hn : 0 < n) {P Q : wtr_Variety n} (f : P.X ⟶ Q.X)
    [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : wtr_PolarizedWeil n P) (hQ : wtr_PolarizedWeil n Q) :
    ∃ (h : IsogWeilTransportDefs.weilCodim Q = IsogWeilTransportDefs.weilCodim P),
      ((IsogWeilTransportDefs.weilPlane Q hQ.isWeilType).map
        (HQ.castEquiv Q.X (congrArg (fun k : ℕ => 2 * k) h)).toLinearMap).map
          (homPullback f (2 * IsogWeilTransportDefs.weilCodim P)) =
        IsogWeilTransportDefs.weilPlane P hP.isWeilType :=
  wtr_weilPlane_pullback_paper_aux hn f hf hJ hP hQ

/-- Cohomological specialization of isogeny invariance at the field ℚ(√−3).
Source: G32 v0.16, §2, Definition 2.1 and Lemma 2.2. -/
theorem wtr_weilAlg_iff_of_KIsog_paper {n : ℕ} (hn : 0 < n)
    (P Q : wtr_Variety n)
    (hP : wtr_PolarizedWeil n P) (hQ : wtr_PolarizedWeil n Q)
    (h : wtr_KIsog P Q) :
    wtr_WeilAlg P ↔ wtr_WeilAlg Q :=
  wtr_weilAlg_iff_of_KIsog_paper_aux hn P Q hP hQ h

example (P Q : wtr_Variety 4) (h : wtr_KIsog P Q) (hAlg : wtr_WeilAlg Q) :
    wtr_WeilAlg P := by
  exact (wtr_weilAlg_iff_of_KIsog (n := 4) P Q h).mpr hAlg

example (P Q : g32t_Sixfold) (h : g32t_KIsog P Q) (hAlg : g32t_WeilAlg P) :
    g32t_WeilAlg Q := by
  exact (g32t_weilAlg_iff_of_KIsog P Q h).mp hAlg

example {P Q : wtr_Variety 3} (f : P.X ⟶ Q.X) [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : wtr_PolarizedWeil 3 P) :
    letI := (torusCohomology_cupProductOf Q.X).finite; Q.W.IsWeilType := by
  obtain ⟨hQ, _, _⟩ := wtr_weilPlane_pullback f hf hJ hP.isWeilType
  exact hQ

example {P Q : wtr_Variety 3} (f : P.X ⟶ Q.X) [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : wtr_PolarizedWeil 3 P) (hQ : wtr_PolarizedWeil 3 Q) :
    IsogWeilTransportDefs.weilCodim Q = IsogWeilTransportDefs.weilCodim P := by
  obtain ⟨hk, _⟩ := wtr_weilPlane_pullback_paper (n := 3) (by decide) f hf hJ hP hQ
  exact hk

example (P Q : wtr_Variety 3) (hP : wtr_PolarizedWeil 3 P) (hQ : wtr_PolarizedWeil 3 Q)
    (h : wtr_KIsog P Q) (hAlg : wtr_WeilAlg P) : wtr_WeilAlg Q := by
  exact (wtr_weilAlg_iff_of_KIsog_paper (by decide) P Q hP hQ h).mp hAlg

#print axioms wtr_weilPlane_pullback_paper
#print axioms wtr_weilAlg_iff_of_KIsog_paper
#print axioms wtr_weilPlane_pullback
#print axioms wtr_weilAlg_iff_of_KIsog
#print axioms g32t_weilAlg_iff_of_KIsog

end HodgeLean.Papers
