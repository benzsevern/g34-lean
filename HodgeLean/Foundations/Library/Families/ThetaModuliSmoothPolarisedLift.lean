module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLevel
import HodgeLean.Foundations.Library.Families.WeilModuliU1Proofs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The polarised abelian scheme on a specified small lift -/

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

open WeilModuliSmallLiftSymmetric (degree_of_smallLift exists_groupLaw_of_smallLift
  ker_sq_of_small veryAmple_of_smallLift)
open WeilModuliSmallLiftSymmetricLevel (exists_level_of_squareZero_groupPullback)
open WeilModuliU1Proofs (gPt gPt_liftPt liftPt)

/-- Over a nontrivial ring, level zero forces genus zero. Apply the spanning field to the
unit section over the algebraic closure of a residue field.
Source: FLT port at 6e837e75, `AlgebraicGeometry.PolarisedAbelianScheme`, field `P_span`
(checked against the local port). -/
public theorem genus_eq_zero_of_level_zero {g d : ℕ} {T : Type} [CommRing T] [Nontrivial T]
    (X : PolarisedAbelianScheme g d 0 T) : g = 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let _ : Field (T ⧸ m) := Ideal.Quotient.field m
  let k := AlgebraicClosure (T ⧸ m)
  let sk : T →+* k := (algebraMap (T ⧸ m) k).comp (Ideal.Quotient.mk m)
  obtain ⟨a, _⟩ := X.P_span k sk (X.L.one _) (X.L.nsmul_zero _ _)
  by_contra hg
  exact Fin.elim0 (a ⟨0, by omega⟩)

/-- Assemble the group and level on the specified smooth proper lift with its given line. Source:
Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Lemma 2.2.2.1, Cor.
2.2.2.2 and Prop. 2.2.2.5 (citation not checked against the text), with S1-C4b as the very-ampleness
input. -/
public theorem polarisedAbelianScheme_lift_of_abelian_lift_of_C4b
    (hC4b : closedImmersionBySections_of_small_lift_target) :
    polarisedAbelianScheme_lift_of_abelian_lift_target := by
  intro g d n T' T _ _ _ _ _ _ _ π hπ hsmall X Y fY c hpb hsmooth hproper polY hpolY hline
  let φ : T' →+* T := π
  have hker : (RingHom.ker φ) ^ 2 = ⊥ := ker_sq_of_small φ hsmall
  obtain ⟨L, hcomm, hbundle, hdim, hmul⟩ :=
    exists_groupLaw_of_smallLift φ hπ hsmall X hpb hsmooth hproper
  have hgroup : WeilModuli.IsGroupPullback φ L X.L c := ⟨hpb, hmul⟩
  have hlevel : ∃ P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) fY,
      (∀ i, (X.P i).1 ≫ c = Spec.map (CommRingCat.ofHom φ) ≫ (P i).1) ∧
      (∀ i, L.nsmul (𝟙 (Spec (CommRingCat.of T'))) n (P i) = L.one (𝟙 (Spec (CommRingCat.of T')))) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : T' →+* k) (a b : Fin (2 * g) → Fin n),
        L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) =
          L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (b i : ℕ)) → a = b) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : T' →+* k)
        (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) fY),
        L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
          ∃ a : Fin (2 * g) → Fin n,
            L.finComb (Spec.map (CommRingCat.ofHom sk))
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) = Q := by
    by_cases hn : n = 0
    · subst n
      have hg := genus_eq_zero_of_level_zero X
      subst g
      let P : Fin (2 * 0) → SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) fY := Fin.elim0
      refine ⟨P, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
      · intro k _ _ sk a b _
        exact Subsingleton.elim a b
      · intro k _ _ sk
        let _ : (RingHom.ker sk).IsPrime := RingHom.ker_isPrime sk
        have hle : RingHom.ker φ ≤ RingHom.ker sk := Ideal.IsPrime.le_of_pow_le (hker.le.trans bot_le)
        let sk₀ := φ.liftOfSurjective hπ ⟨sk, hle⟩
        have hsk : sk₀.comp φ = sk := φ.liftOfSurjective_comp hπ _
        have hs : Spec.map (CommRingCat.ofHom sk) =
            Spec.map (CommRingCat.ofHom sk₀) ≫ Spec.map (CommRingCat.ofHom φ) := by
          rw [← hsk, CommRingCat.ofHom_comp, Spec.map_comp]
        rw [hs]
        intro Q _
        let t := Spec.map (CommRingCat.ofHom sk₀)
        have hpoints (Q₁ Q₂ : SchemeHomOver t X.f) : Q₁ = Q₂ := by
          obtain ⟨a, ha⟩ := X.P_span k sk₀ Q₁ (X.L.nsmul_zero _ _)
          obtain ⟨b, hb⟩ := X.P_span k sk₀ Q₂ (X.L.nsmul_zero _ _)
          rw [Subsingleton.elim a b] at ha
          exact ha.symm.trans hb
        let a : Fin (2 * 0) → Fin 0 := Fin.elim0
        let Q' := L.finComb (t ≫ Spec.map (CommRingCat.ofHom φ))
          (fun i => schemeHomOverComp _ (Category.comp_id _) (P i)) (fun i => (a i : ℕ))
        refine ⟨a, show Q' = Q from ?_⟩
        calc
          Q' = gPt hgroup t (liftPt hgroup t Q') := (gPt_liftPt hgroup t Q').symm
          _ = gPt hgroup t (liftPt hgroup t Q) := congrArg (gPt hgroup t) (hpoints _ _)
          _ = Q := gPt_liftPt hgroup t Q
    · have hnC : IsUnit (n : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
      have hnT' : IsUnit (n : T') := by
        simpa only [map_natCast] using hnC.map (algebraMap ℂ T')
      exact exists_level_of_squareZero_groupPullback hnT' φ hπ hker X L hcomm hbundle hgroup
  obtain ⟨P, hPc, hPtors, hPindep, hPspan⟩ := hlevel
  let X' : PolarisedAbelianScheme g d n T' :=
    { A := Y
      f := fY
      L := L
      comm := hcomm
      bundle := hbundle
      dim_fibre := hdim
      P := P
      P_torsion := hPtors
      P_indep := hPindep
      P_span := hPspan
      pol := polY
      pol_isInvertible := hpolY
      pol_veryAmple := veryAmple_of_smallLift hC4b φ hπ hsmall X hpb hsmooth hproper polY hpolY hline
      pol_finrank := degree_of_smallLift φ hπ hker X hpb polY hline }
  exact ⟨X', c, hpb, hmul, hPc, hline⟩

#print axioms genus_eq_zero_of_level_zero
#print axioms polarisedAbelianScheme_lift_of_abelian_lift_of_C4b

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
