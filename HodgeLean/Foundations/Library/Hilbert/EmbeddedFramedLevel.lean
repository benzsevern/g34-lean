module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedIncidence
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_isFinite_etale_schemeKerStr_and_etale_isOpenImmersion_of_forall_nsmulPt_eq_one_of_isUnit
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isClopen_setOf_forall_finComb_injective_of_isUnit
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isClopen_setOf_forall_torsion_exists_finComb_eq_of_isUnit

/-! # The ordered mark sections of the finite étale torsion kernel -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsLevelBasis)

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

local notation "SpecR(" R ")" => Spec (CommRingCat.of R)
local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

/-- The finite étale basis locus is closed. Detecting evaluations therefore
suffice to test independence and spanning on all geometric fibres.
Source: FLT port at 6e837e75 (2026), Theorem `RelativeGroupLaw.isClopen_setOf_forall_finComb_injective_of_isUnit` and the companion theorem of
`GoodReductionJacobian.RelativeGroupLaw` on the clopen basis conditions. -/
theorem isLevelBasis_of_dense_geometricEvaluations
    {R W : Type} [CommRing R] [Algebra ℂ R]
    {A : Scheme} {f : A ⟶ SpecR(R)} (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (g n : ℕ) (hn : IsUnit (n : R))
    (P : Fin (2 * g) → SchemeHomOver (𝟙 (SpecR(R))) f)
    (ht : ∀ i, L.nsmul (𝟙 (SpecR(R))) n (P i) = L.one (𝟙 (SpecR(R))))
    (q : W → R →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0)
    (hgeom : ∀ (w : W) (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k),
      RingHom.ker sk = RingHom.ker (q w).toRingHom →
      let t := Spec.map (CommRingCat.ofHom sk)
      let P' := fun i => schemeHomOverComp t (Category.comp_id _) (P i)
      (∀ c c' : Fin (2 * g) → Fin n,
        L.finComb t P' (fun i => (c i : ℕ)) = L.finComb t P' (fun i => (c' i : ℕ)) → c = c') ∧
      (∀ Q : SchemeHomOver t f, L.nsmul t n Q = L.one t →
        ∃ c : Fin (2 * g) → Fin n, L.finComb t P' (fun i => (c i : ℕ)) = Q)) :
    IsLevelBasis L g n P := by
  let e : W → SpecR(R) := fun w ↦ (test(q w)).base default
  have hd : DenseRange e := denseRange_coefficientEvaluation_of_detectsZero q hdetect
  have hker {k : Type} [Field k] (x : R →+* k) (y : SpecR(k)) :
      (PrimeSpectrum.comap x y).asIdeal = RingHom.ker x := by
    have : y.asIdeal.IsPrime := y.isPrime
    change Ideal.comap x y.asIdeal = RingHom.ker x
    rw [Ideal.eq_bot_of_prime y.asIdeal, ← RingHom.ker_eq_comap_bot]
  have heker (w : W) : (e w).asIdeal = RingHom.ker (q w).toRingHom :=
    hker (q w).toRingHom default
  have cover {U : Set (SpecR(R))} (hU : IsClosed U) (h : ∀ w, e w ∈ U)
      (s : SpecR(R)) : s ∈ U :=
    closure_minimal (Set.range_subset_iff.mpr h) hU (hd s)
  refine ⟨ht, ?_, ?_⟩
  · intro k _ _ sk
    let s : SpecR(R) := PrimeSpectrum.comap sk (default : SpecR(k))
    have hs := cover (L.isClopen_setOf_forall_finComb_injective_of_isUnit hc hA g n hn P ht).1
      (fun w k' _ _ sk' hk ↦ (hgeom w k' sk' (hk.trans (heker w))).1) s
    exact hs k sk (hker sk default).symm
  · intro k _ _ sk
    let s : SpecR(R) := PrimeSpectrum.comap sk (default : SpecR(k))
    have hs := cover (L.isClopen_setOf_forall_torsion_exists_finComb_eq_of_isUnit hc hA g n hn P ht).1
      (fun w k' _ _ sk' hk ↦ (hgeom w k' sk' (hk.trans (heker w))).2) s
    exact hs k sk (hker sk default).symm

private theorem finiteEtale_kernel
    {R : Type} [CommRing R] {A : Scheme} {f : A ⟶ SpecR(R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite (L.schemeKerStr n) ∧ Etale (L.schemeKerStr n) := by
  let z := L.one (𝟙 (SpecR(R)))
  have : IsProper f := hA.proper
  have : IsClosedImmersion (z.1 ≫ f) := by rw [z.2]; infer_instance
  have hz : IsClosedImmersion z.1 := IsClosedImmersion.of_comp _ f
  have hf : Flat (z.1 ≫ f) := by rw [z.2]; infer_instance
  have hp : LocallyOfFinitePresentation (z.1 ≫ f) := by rw [z.2]; infer_instance
  have ht {T : Scheme} (t : T ⟶ SpecR(R)) (P : SchemeHomOver t f)
      (hP : CerednikDrinfeld.QM.FactorsThrough z.1 P) :
      CerednikDrinfeld.QM.nsmulPt L t n P = L.one t := by
    obtain ⟨v, hv⟩ := hP
    have hvt : v ≫ 𝟙 _ = t := by rw [← z.2, ← Category.assoc, hv, P.2]
    have he : schemeHomOverComp v hvt z = P := Subtype.ext hv
    rw [← he, L.one_natural]
    have hOne (m : ℕ) : CerednikDrinfeld.QM.nsmulPt L t m (L.one t) = L.one t := by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [CerednikDrinfeld.QM.nsmulPt, ih, L.mul_one]
    exact hOne n
  obtain ⟨hfin, het, _, _⟩ :=
    CerednikDrinfeld.QM.isFinite_etale_schemeKerStr_and_etale_isOpenImmersion_of_forall_nsmulPt_eq_one_of_isUnit
      L hc hA z.1 hz n ht hf hp hn
  exact ⟨hfin, het⟩

/-- The coordinate sections of the projective ambient restrict to sections of
the finite étale torsion kernel and recover the ordered level basis.
Source: FLT port at 6e837e75 (2026), Theorem on the finite étale scheme kernel and clopen level-basis lemmas,
with Stacks Project (2026), §26.12, Lemma 26.12.7 for closed incidence. -/
theorem exists_orderedLevelSections_of_closedIncidence
    {R W : Type} [CommRing R] [Algebra ℂ R]
    {A X : Scheme} {f : A ⟶ SpecR(R)} (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (i : A ⟶ X) [IsClosedImmersion i] (p : X ⟶ SpecR(R)) [IsSeparated p]
    (hif : i ≫ p = f)
    (q : W → R →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0)
    (g n : ℕ) (hn : IsUnit (n : R))
    (v : Fin (2 * g) → SchemeHomOver (𝟙 (SpecR(R))) p)
    (levelAt : ∀ w, Fin (2 * g) → SchemeHomOver (test(q w)) f)
    (htAt : ∀ w l, L.nsmul (test(q w)) n (levelAt w l) = L.one (test(q w)))
    (hat : ∀ w l, (levelAt w l).1 ≫ i = test(q w) ≫ (v l).1)
    (hBasisAt : ∀ (w : W) (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k)
      (u : SpecR(k) ⟶ SpecR(ℂ)) (hu : u ≫ test(q w) = Spec.map (CommRingCat.ofHom sk)),
      let t := Spec.map (CommRingCat.ofHom sk)
      let P' := fun l => schemeHomOverComp u hu (levelAt w l)
      (∀ c c' : Fin (2 * g) → Fin n,
        L.finComb t P' (fun l => (c l : ℕ)) = L.finComb t P' (fun l => (c' l : ℕ)) → c = c') ∧
      (∀ Q : SchemeHomOver t f, L.nsmul t n Q = L.one t →
        ∃ c : Fin (2 * g) → Fin n, L.finComb t P' (fun l => (c l : ℕ)) = Q)) :
    IsFinite (L.schemeKerStr n) ∧ Etale (L.schemeKerStr n) ∧
      ∃ (P : Fin (2 * g) → SchemeHomOver (𝟙 (SpecR(R))) (L.schemeKerStr n))
        (marks : Fin (2 * g) → SchemeHomOver (𝟙 (SpecR(R))) f),
        IsLevelBasis L g n marks ∧
        ∀ l, (P l).1 ≫ pullback.fst (L.schemeNsmul n) (L.one (𝟙 _)).1 = (marks l).1 ∧
          ∀ w, (levelAt w l).1 = test(q w) ≫ (marks l).1 := by
  classical
  let z := L.one (𝟙 (SpecR(R)))
  let j : L.schemeKer n ⟶ A := pullback.fst (L.schemeNsmul n) z.1
  have : IsProper f := hA.proper
  have : IsClosedImmersion (z.1 ≫ f) := by rw [z.2]; infer_instance
  have : IsClosedImmersion z.1 := IsClosedImmersion.of_comp _ f
  have : IsClosedImmersion j := by dsimp only [j]; infer_instance
  have hj : j ≫ f = L.schemeKerStr n := by
    calc
      j ≫ f = j ≫ (L.schemeNsmul n ≫ f) :=
        congrArg (fun m : A ⟶ SpecR(R) ↦ j ≫ m) (L.schemeNsmul_over n).symm
      _ = (j ≫ L.schemeNsmul n) ≫ f := (Category.assoc _ _ _).symm
      _ = L.schemeKerStr n := by
        dsimp only [j]
        rw [pullback.condition, Category.assoc, z.2, Category.comp_id]
  have hpoint (w : W) (l : Fin (2 * g)) :
      (levelAt w l).1 ≫ L.schemeNsmul n = test(q w) ≫ z.1 := by
    rw [← L.coe_nsmul_eq_comp_schemeNsmul, htAt w l]
    exact (congrArg Subtype.val (L.one_natural (𝟙 _) (test(q w)) (test(q w))
      (Category.comp_id _))).symm
  let pointAt (w : W) (l : Fin (2 * g)) :=
    pullback.lift (levelAt w l).1 (test(q w)) (hpoint w l)
  have hsec (l : Fin (2 * g)) : IsClosedImmersion ((v l).1 ≫ p) := by rw [(v l).2]; infer_instance
  have lift (l : Fin (2 * g)) : ∃ s : SpecR(R) ⟶ L.schemeKer n,
      s ≫ L.schemeKerStr n = 𝟙 _ ∧ ∀ w, pointAt w l = test(q w) ≫ s := by
    have : IsClosedImmersion ((v l).1 ≫ p) := hsec l
    have : IsClosedImmersion (v l).1 := IsClosedImmersion.of_comp _ p
    have hproj : (j ≫ i) ≫ p = L.schemeKerStr n := by rw [Category.assoc, hif, hj]
    obtain ⟨s, hs, _⟩ := existsUnique_embeddedSection_of_detectingEvaluations
      (j ≫ i) p (v l).1 (v l).2 q hdetect (fun w => pointAt w l) (fun w ↦ by
        rw [← Category.assoc]
        change (pullback.lift _ _ (hpoint w l) ≫ pullback.fst _ _) ≫ i = _
        rw [pullback.lift_fst, hat])
    have hsection := hs.1
    rw [hproj] at hsection
    exact ⟨s, hsection, hs.2.2⟩
  choose s hs hsAt using lift
  let P : Fin (2 * g) → SchemeHomOver (𝟙 (SpecR(R))) (L.schemeKerStr n) := fun l => ⟨s l, hs l⟩
  let marks : Fin (2 * g) → SchemeHomOver (𝟙 (SpecR(R))) f :=
    fun l => ⟨s l ≫ j, by rw [Category.assoc, hj, hs l]⟩
  have hmarks (w : W) (l : Fin (2 * g)) : (levelAt w l).1 = test(q w) ≫ (marks l).1 := by
    have h := congrArg (fun m : SpecR(ℂ) ⟶ L.schemeKer n => m ≫ j) (hsAt l w)
    change pullback.lift _ _ (hpoint w l) ≫ pullback.fst _ _ = (test(q w) ≫ s l) ≫ j at h
    rw [pullback.lift_fst, Category.assoc] at h
    exact h
  have hT (l : Fin (2 * g)) : L.nsmul (𝟙 _) n (marks l) = z := by
    apply Subtype.ext
    rw [L.coe_nsmul_eq_comp_schemeNsmul]
    change (s l ≫ pullback.fst _ _) ≫ L.schemeNsmul n = z.1
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s l ≫ L.schemeKerStr n) ≫ z.1 = z.1
    rw [hs l, Category.id_comp]
  obtain ⟨hfin, het⟩ := finiteEtale_kernel L hc hA n hn
  refine ⟨hfin, het, P, marks, ?_, fun l ↦ ⟨rfl, fun w ↦ hmarks w l⟩⟩
  refine isLevelBasis_of_dense_geometricEvaluations L hc hA g n hn marks hT q hdetect ?_
  intro w k _ _ sk hk
  let x : ℂ →+* k := sk.comp (algebraMap ℂ R)
  have hx : x.comp (q w).toRingHom = sk := by
    ext r
    have hr : r - algebraMap ℂ R (q w r) ∈ RingHom.ker (q w).toRingHom := by
      rw [RingHom.mem_ker]
      change (q w) (r - algebraMap ℂ R (q w r)) = 0
      rw [map_sub, (q w).commutes]
      exact sub_self _
    rw [← hk, RingHom.mem_ker, map_sub] at hr
    exact (sub_eq_zero.mp hr).symm
  let u : SpecR(k) ⟶ SpecR(ℂ) := Spec.map (CommRingCat.ofHom x)
  have hu : u ≫ test(q w) = Spec.map (CommRingCat.ofHom sk) := by
    dsimp only [u]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hx]
  have hcompare (l : Fin (2 * g)) :
      schemeHomOverComp u hu (levelAt w l) =
        schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (marks l) := by
    apply Subtype.ext
    change u ≫ (levelAt w l).1 = Spec.map (CommRingCat.ofHom sk) ≫ (marks l).1
    rw [hmarks w l, ← Category.assoc, hu]
  have h := hBasisAt w k sk u hu
  simpa only [hcompare] using h

#print axioms isLevelBasis_of_dense_geometricEvaluations
#print axioms exists_orderedLevelSections_of_closedIncidence

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
