module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricGroup
import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernelFiniteEtale
import HodgeLean.Foundations.Library.Families.WeilModuliU1Proofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Smooth_exists_lift_comp_eq_of_isNilpotent_of_isAffine

/-! # Ordered torsion sections on a chosen Weil small lift -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLevel

open WeilModuliU1Proofs (gPt gPt_mul gPt_injective gPt_liftPt liftPt)

private theorem exists_section_lift {R S : Type} [CommRing R] [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R)) [IsFinite f] [Etale f]
    (x₀ : SchemeHomOver (Spec.map (CommRingCat.ofHom π)) f) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f,
      Spec.map (CommRingCat.ofHom π) ≫ x.1 = x₀.1 := by
  let r := π.quotientKerEquivOfSurjective hπ
  let j := Spec.map (CommRingCat.ofHom r.symm.toRingHom)
  haveI : IsAffine Z := isAffine_of_isAffineHom f
  have hr : r.symm.toRingHom.comp π = Ideal.Quotient.mk (RingHom.ker π) := by
    ext x
    change r.symm (π x) = Ideal.Quotient.mk _ x
    exact r.symm_apply_eq.mpr (RingHom.quotientKerEquivOfSurjective_apply_mk hπ x).symm
  have hj : j ≫ Spec.map (CommRingCat.ofHom π) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker π))) := by
    change Spec.map (CommRingCat.ofHom r.symm.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
  obtain ⟨x, hx, hred⟩ := Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine f
    (RingHom.ker π) hker (𝟙 _) (j ≫ x₀.1) (by rw [Category.assoc, x₀.2, hj, Category.comp_id])
  haveI : IsIso j := by
    change IsIso (Spec.map r.symm.toCommRingCatIso.hom)
    infer_instance
  refine ⟨⟨x, hx⟩, (cancel_epi j).mp ?_⟩
  rw [← Category.assoc, hj, hred]

section GroupPullback

variable {R S : Type} [CommRing R] [CommRing S]
  {π : R →+* S} {Y A : Scheme.{0}}
  {fY : Y ⟶ Spec (CommRingCat.of R)} {f : A ⟶ Spec (CommRingCat.of S)}
  {L : RelativeGroupLaw R fY} {G : RelativeGroupLaw S f} {c : A ⟶ Y}
  (hg : WeilModuli.IsGroupPullback π L G c)

private noncomputable def pointsHom {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S)) :
    letI := G.pointGroup t
    letI := L.pointGroup (t ≫ Spec.map (CommRingCat.ofHom π))
    SchemeHomOver t f →* SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom π)) fY :=
  letI := G.pointGroup t
  letI := L.pointGroup (t ≫ Spec.map (CommRingCat.ofHom π))
  MonoidHom.mk' (gPt hg t) (gPt_mul hg t)

private theorem gPt_one {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S)) :
    gPt hg t (G.one t) = L.one (t ≫ Spec.map (CommRingCat.ofHom π)) := by
  letI := G.pointGroup t
  letI := L.pointGroup (t ≫ Spec.map (CommRingCat.ofHom π))
  exact (pointsHom hg t).map_one

private theorem gPt_nsmul {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S))
    (n : ℕ) (P : SchemeHomOver t f) :
    gPt hg t (G.nsmul t n P) =
      L.nsmul (t ≫ Spec.map (CommRingCat.ofHom π)) n (gPt hg t P) := by
  induction n with
  | zero => exact gPt_one hg t
  | succ n ih => rw [G.nsmul_succ, L.nsmul_succ, gPt_mul, ih]

private theorem gPt_finComb {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S))
    {m : ℕ} (P : Fin m → SchemeHomOver t f) (a : Fin m → ℕ) :
    gPt hg t (G.finComb t P a) =
      L.finComb (t ≫ Spec.map (CommRingCat.ofHom π)) (fun i => gPt hg t (P i)) a := by
  letI := G.pointGroup t
  letI := L.pointGroup (t ≫ Spec.map (CommRingCat.ofHom π))
  change pointsHom hg t (List.ofFn fun i => P i ^ a i).prod =
    (List.ofFn fun i => pointsHom hg t (P i) ^ a i).prod
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod
    (congrArg List.ofFn (funext fun i => (pointsHom hg t).map_pow (P i) (a i)))

end GroupPullback

section Torsion

variable {R : Type} [CommRing R] {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R fY) (n : ℕ)

private theorem comp_schemeNsmul {U : Scheme.{0}} {t : U ⟶ Spec (CommRingCat.of R)}
    (P : SchemeHomOver t fY) :
    P.1 ≫ L.schemeNsmul n = (L.nsmul t n P).1 := by
  have h := L.nsmul_natural fY t P.1 P.2 n (RelativeGroupLaw.idPoint (f := fY))
  have hP : schemeHomOverComp P.1 P.2 (RelativeGroupLaw.idPoint (f := fY)) = P :=
    Subtype.ext (Category.comp_id _)
  rw [hP] at h
  exact congrArg Subtype.val h

private theorem comp_one {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of R)) :
    t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 = (L.one t).1 :=
  congrArg Subtype.val (L.one_natural (𝟙 _) t t (Category.comp_id _))

private theorem exists_torsion_section_lift {S : Type} [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hcomm : L.IsCommutative) (hbundle : AbelianSchemePropertyBundle R fY)
    (hn : IsUnit (n : R)) (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom π)) fY)
    (hQ : L.IsTorsionPoint (Spec.map (CommRingCat.ofHom π)) n Q) :
    ∃ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) fY,
      Spec.map (CommRingCat.ofHom π) ≫ P.1 = Q.1 ∧
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of R))) n P := by
  let σ := Spec.map (CommRingCat.ofHom π)
  let e := (L.one (𝟙 (Spec (CommRingCat.of R)))).1
  let i : L.schemeKer n ⟶ Y := pullback.fst (L.schemeNsmul n) e
  let p := L.schemeKerStr n
  haveI : IsFinite p :=
    (RelativeGroupLawKernelFiniteEtale.isFinite_etale_schemeKerStr L hcomm hbundle n hn).1
  haveI : Etale p :=
    (RelativeGroupLawKernelFiniteEtale.isFinite_etale_schemeKerStr L hcomm hbundle n hn).2
  have hQ' : Q.1 ≫ L.schemeNsmul n = σ ≫ e :=
    (comp_schemeNsmul L n Q).trans ((congrArg Subtype.val hQ).trans (comp_one L σ).symm)
  let q : SchemeHomOver σ p := ⟨pullback.lift Q.1 σ hQ', pullback.lift_snd _ _ _⟩
  obtain ⟨x, hx⟩ := exists_section_lift π hπ hker p q
  have hi : i ≫ fY = p := by
    calc
      i ≫ fY = i ≫ (L.schemeNsmul n ≫ fY) := by rw [L.schemeNsmul_over]
      _ = p ≫ e ≫ fY := by rw [← Category.assoc, pullback.condition, Category.assoc]
      _ = p := by rw [(L.one (𝟙 _)).2, Category.comp_id]
  let P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) fY :=
    ⟨x.1 ≫ i, by rw [Category.assoc, hi, x.2]⟩
  refine ⟨P, ?_, ?_⟩
  · change σ ≫ x.1 ≫ i = Q.1
    rw [← Category.assoc, hx]
    exact pullback.lift_fst _ _ _
  · apply Subtype.ext
    rw [← comp_schemeNsmul]
    change (x.1 ≫ i) ≫ L.schemeNsmul n = e
    rw [Category.assoc, pullback.condition, ← Category.assoc, x.2, Category.id_comp]

end Torsion

private theorem factor_field {R S k : Type} [CommRing R] [CommRing S] [Field k]
    (π : R →+* S) (hπ : Function.Surjective π) (hker : (RingHom.ker π) ^ 2 = ⊥)
    (sk : R →+* k) : ∃ sk₀ : S →+* k, sk₀.comp π = sk := by
  have hle : RingHom.ker π ≤ RingHom.ker sk := by
    intro x hx
    have hxx := Ideal.mul_mem_mul hx hx
    rw [← pow_two, hker] at hxx
    have hz := Ideal.mem_bot.mp hxx
    apply RingHom.mem_ker.mpr
    apply mul_self_eq_zero.mp
    rw [← map_mul, hz, map_zero]
  exact ⟨π.liftOfSurjective hπ ⟨sk, hle⟩, π.liftOfSurjective_comp hπ _⟩

/-- An ordered level lifts along a square-zero group pullback when its order is
invertible. The lift uses the finite étale torsion kernel, and the two geometric
level conditions are transported along the original group pullback.
Source: Lan (2021 revision), Lemma 2.1.1.6 and Corollary 2.2.2.8,
*Arithmetic compactifications of PEL-type Shimura varieties* (checked against source). -/
public theorem exists_level_of_squareZero_groupPullback
    {g d n : ℕ} {R S : Type} [CommRing R] [CommRing S] (hn : IsUnit (n : R))
    (π : R →+* S) (hπ : Function.Surjective π) (hker : (RingHom.ker π) ^ 2 = ⊥)
    (X : PolarisedAbelianScheme g d n S)
    {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of R)} {c : X.A ⟶ Y}
    (L : RelativeGroupLaw R fY) (hcomm : L.IsCommutative)
    (hbundle : AbelianSchemePropertyBundle R fY)
    (hg : WeilModuli.IsGroupPullback π L X.L c) :
    ∃ P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) fY,
      (∀ i, (X.P i).1 ≫ c = Spec.map (CommRingCat.ofHom π) ≫ (P i).1) ∧
      (∀ i, L.nsmul (𝟙 (Spec (CommRingCat.of R))) n (P i) = L.one (𝟙 (Spec (CommRingCat.of R)))) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) (a b : Fin (2 * g) → Fin n),
        L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) =
          L.finComb (Spec.map (CommRingCat.ofHom sk))
            (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (b i : ℕ)) → a = b) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k)
        (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) fY),
        L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
          ∃ a : Fin (2 * g) → Fin n,
            L.finComb (Spec.map (CommRingCat.ofHom sk))
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (a i : ℕ)) = Q := by
  classical
  let σ := Spec.map (CommRingCat.ofHom π)
  have hP₀ (i : Fin (2 * g)) :
      ∃ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) fY,
        (X.P i).1 ≫ c = σ ≫ P.1 ∧ L.IsTorsionPoint (𝟙 _) n P := by
    let Q₀ := gPt hg (𝟙 _) (X.P i)
    have hQ₀ : L.IsTorsionPoint (𝟙 _ ≫ σ) n Q₀ := by
      change L.nsmul _ n (gPt hg (𝟙 _) (X.P i)) = L.one _
      rw [← gPt_nsmul, X.P_torsion, gPt_one]
    have hσ : 𝟙 _ ≫ (𝟙 _ ≫ σ) = σ := by simp only [Category.id_comp]
    let Q := schemeHomOverComp (𝟙 _) hσ Q₀
    have hQ : L.IsTorsionPoint σ n Q :=
      L.isTorsionPoint_schemeHomOverComp _ _ _ hσ n hQ₀
    obtain ⟨P, hred, htor⟩ := exists_torsion_section_lift L n π hπ ⟨2, hker⟩
      hcomm hbundle hn Q hQ
    refine ⟨P, ?_, htor⟩
    rw [hred]
    exact (Category.id_comp _).symm
  choose P hred htor using hP₀
  have hp {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S)) (i : Fin (2 * g)) :
      gPt hg t (schemeHomOverComp t (Category.comp_id _) (X.P i)) =
        schemeHomOverComp (t ≫ σ) (Category.comp_id _) (P i) := by
    apply Subtype.ext
    change (t ≫ (X.P i).1) ≫ c = (t ≫ σ) ≫ (P i).1
    rw [Category.assoc, hred, Category.assoc]
  have hcomb {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S))
      (a : Fin (2 * g) → Fin n) :
      gPt hg t (X.L.finComb t (fun i => schemeHomOverComp t (Category.comp_id _) (X.P i))
        (fun i => (a i : ℕ))) =
        L.finComb (t ≫ σ) (fun i => schemeHomOverComp (t ≫ σ) (Category.comp_id _) (P i))
          (fun i => (a i : ℕ)) := by
    rw [gPt_finComb]
    exact congrArg (fun V => L.finComb (t ≫ σ) V (fun i => (a i : ℕ))) (funext (hp t))
  have hs {k : Type} [Field k] (sk₀ : S →+* k) :
      Spec.map (CommRingCat.ofHom (sk₀.comp π)) = Spec.map (CommRingCat.ofHom sk₀) ≫ σ := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  refine ⟨P, hred, htor, ?_, ?_⟩
  · intro k _ _ sk
    obtain ⟨sk₀, rfl⟩ := factor_field π hπ hker sk
    let t := Spec.map (CommRingCat.ofHom sk₀)
    rw [hs sk₀]
    intro a b hab
    exact X.P_indep k sk₀ a b
      (gPt_injective hg t ((hcomb t a).trans (hab.trans (hcomb t b).symm)))
  · intro k _ _ sk
    obtain ⟨sk₀, rfl⟩ := factor_field π hπ hker sk
    rw [hs sk₀]
    intro Q hQ
    let t := Spec.map (CommRingCat.ofHom sk₀)
    let Q₀ := liftPt hg t Q
    have hQ₀ : X.L.nsmul t n Q₀ = X.L.one t := by
      apply gPt_injective hg t
      simp only [Q₀, gPt_nsmul, gPt_one, gPt_liftPt]
      exact hQ
    obtain ⟨a, ha⟩ := X.P_span k sk₀ Q₀ hQ₀
    exact ⟨a, (hcomb t a).symm.trans
      ((congrArg (gPt hg t) ha).trans (gPt_liftPt hg t Q))⟩

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLevel
