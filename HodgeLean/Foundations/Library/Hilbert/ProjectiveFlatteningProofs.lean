module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningSectionRanksProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFibrePolynomialsProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningStratumFlatnessProofs
import HodgeLean.Foundations.Library.Hilbert.FittingRankWindowProofs
import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamily
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanks
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocusProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningCoherence
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningProofs

open FittingRankWindowProofs
open ProjectiveFlatteningSectionRanksProofs (fixedFamily_eventually_sectionRank)
open ProjectiveFlatPolynomialLocusProofs (fibreSectionsMatch_comap)
open HodgeLean.Foundations.Curves.Picard.Families (ideal_pullback_comp)
open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square)

private theorem eventually_eval_separates (Qs : Finset (Polynomial ℚ)) (P : Polynomial ℚ) :
    ∃ B : ℕ, ∀ Q ∈ Qs, ∀ d ≥ B, Q.eval (d : ℚ) = P.eval (d : ℚ) → Q = P := by
  classical
  have hex (Q : Polynomial ℚ) :
      ∃ B : ℕ, ∀ d ≥ B, Q.eval (d : ℚ) = P.eval (d : ℚ) → Q = P := by
    by_cases h : Q = P
    · exact ⟨0, fun _ _ _ => h⟩
    obtain ⟨a, ha⟩ := Polynomial.exists_max_root (Q - P) (sub_ne_zero.mpr h)
    obtain ⟨B, hB⟩ := exists_nat_gt a
    refine ⟨B, fun d hd he => ?_⟩
    have hz : (Q - P).IsRoot (d : ℚ) := by
      change (Q - P).eval (d : ℚ) = 0
      rw [Polynomial.eval_sub, he, sub_self]
    have hBd : (B : ℚ) ≤ d := by exact_mod_cast hd
    exact (not_lt_of_ge ((ha _ hz).trans' hBd) hB).elim
  choose B hB using hex
  exact ⟨Qs.sup B, fun Q hQ d hd => hB Q d ((Finset.le_sup hQ).trans hd)⟩

private theorem geometric_rank_unique {K : Type} [Field K] (M : (Spec (.of K)).Modules)
    {r s : ℕ} (hr : f5_IsLocallyFreeOfRank r M) (hs : f5_IsLocallyFreeOfRank s M) : r = s := by
  obtain ⟨e⟩ := sectionsEquiv_of_locallyFree_of_subsingleton M hr
  obtain ⟨f⟩ := sectionsEquiv_of_locallyFree_of_subsingleton M hs
  letI : Nontrivial Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  simpa only [Module.finrank_fin_fun] using (e.symm.trans f).finrank_eq

private theorem rankAtGeometricPoint_controls_tail (n : ℕ)
    {S : Over (Spec ↧ℂ)} [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ) (L : ℕ) :
    ∃ D ≥ L, ∀ (K : Type) [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ S.left),
      (∃ r : ℕ, (r : ℚ) = P.eval (D : ℚ) ∧ f5_IsLocallyFreeOfRank r
        ((Scheme.Modules.pullback u).obj (projectiveFlatteningSections n J D))) →
      ∀ d ≥ D, ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧ f5_IsLocallyFreeOfRank r
        ((Scheme.Modules.pullback u).obj (projectiveFlatteningSections n J d)) := by
  classical
  obtain ⟨Qs, hQs⟩ := ProjectiveFlatteningFibrePolynomialsProofs.finite_fibrePolynomials n J
  choose N hN using fun Q => fixedFamily_eventually_sectionRank n J Q
  obtain ⟨B, hB⟩ := eventually_eval_separates Qs P
  let D := max L (max B (Qs.sup N))
  refine ⟨D, le_max_left _ _, fun K _ _ u ⟨r, hr, hf⟩ d hd => ?_⟩
  let t : Over.mk (u ≫ S.hom) ⟶ S := Over.homMk u rfl
  obtain ⟨Q, hQ, hfamily⟩ := hQs K _ t
  have hND : N Q ≤ D := (Finset.le_sup hQ).trans ((le_max_right _ _).trans (le_max_right _ _))
  have rankQ (k : ℕ) (hk : D ≤ k) :
      ∃ s : ℕ, (s : ℚ) = Q.eval (k : ℚ) ∧
        f5_IsLocallyFreeOfRank s ((Scheme.Modules.pullback u).obj (projectiveFlatteningSections n J k)) := by
    rcases hN Q _ t hfamily k (hND.trans hk) with hempty | he
    · exact (hempty.false (IsLocalRing.closedPoint K)).elim
    · exact he
  obtain ⟨s, hs, hg⟩ := rankQ D le_rfl
  have hrs : s = r := geometric_rank_unique _ hg hf
  have hQP : Q = P :=
    hB Q hQ D ((le_max_left _ _).trans (le_max_right _ _)) (hs.symm.trans ((congrArg (fun t : ℕ => (t : ℚ)) hrs).trans hr))
  exact hQP ▸ rankQ d hd

private theorem geometricPolynomial_of_rankTail (n : ℕ)
    {S T : Over (Spec ↧ℂ)} (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (P : Polynomial ℚ) (g : T ⟶ S) (D : ℕ)
    (hgeo : ∀ d ≥ D, projectiveFlatteningGeometricComparison n J d)
    (h : ∀ d ≥ D, IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
      f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g.left).obj (projectiveFlatteningSections n J d))) :
    HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
      (J.comap (productMap (degreeProjectiveSpace n) g)) := by
  intro K _ _ s u
  apply (fibreSectionsMatch_comap J g K u).2
  refine ⟨D, fun d hd => ?_⟩
  rcases h d hd with hempty | ⟨r, hr, hf⟩
  · exact (hempty.false (u.left (IsLocalRing.closedPoint K))).elim
  · let E := projectiveFlatteningSections n J d
    letI := hgeo d hd K s (u ≫ g)
    let e := (pullbackComp u.left g.left).app E ≪≫
      asIso (projectiveFlatteningSectionComparison n J (u ≫ g) d)
    have hfree := locallyFree_of_iso e (locallyFree_pullback u.left hf)
    let M : (Spec (.of K)).Modules :=
      projectiveFlatteningSections n (J.comap (productMap (degreeProjectiveSpace n) (u ≫ g))) d
    obtain ⟨b⟩ := sectionsEquiv_of_locallyFree_of_subsingleton M hfree
    letI : Nontrivial Γ(Spec (.of K), ⊤) :=
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
    change Module.Finite Γ(Spec (.of K), ⊤) Γ(M, ⊤) ∧
      (Module.finrank Γ(Spec (.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)
    refine ⟨Module.Finite.equiv b.symm, ?_⟩
    rw [b.finrank_eq, Module.finrank_fin_fun]
    exact hr

private theorem fixedFamily_of_flat_and_polynomial (n : ℕ)
    {S T : Over (Spec ↧ℂ)} [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ) (g : T ⟶ S)
    (hflat : Flat ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hpoly : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
      (J.comap (productMap (degreeProjectiveSpace n) g))) :
    IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
      (J.comap (productMap (degreeProjectiveSpace n) g)) := by
  let X := degreeProjectiveSpace n
  let q := pullback.snd X.hom S.hom
  let p := J.subschemeι ≫ q
  letI : IsProjective X.hom := HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  letI : IsProjective q := BaseChange.projective_pullback_snd _ _
  letI : IsProper q := IsProjective.isProper
  have hfp : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hsq := ideal_parameter_square X g J
  exact ⟨hflat, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hsq hfp,
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq (inferInstanceAs (QuasiCompact p)),
    MorphismProperty.of_isPullback (P := @QuasiSeparated) hsq (inferInstanceAs (QuasiSeparated p)), hpoly⟩

theorem projectiveFlatteningStratum_factor_aux (n : ℕ) {S : Over (Spec ↧ℂ)} [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ) :
    ∃ D E : ℕ, D ≤ E ∧
      ∃ (V : S.left.Opens) (I : V.toScheme.IdealSheafData),
        ∀ (T : Over (Spec ↧ℂ)) (g : T ⟶ S),
          let factors := ∃! h : T.left ⟶ I.subscheme, h ≫ I.subschemeι ≫ V.ι = g.left
          (factors ↔ IsFixedHilbertFamily (degreeProjectiveSpace n) T
            (projectiveDegreeTwist n) P (J.comap (productMap (degreeProjectiveSpace n) g))) ∧
          (factors ↔ ∀ d ∈ Finset.Icc D E,
            IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
              f5_IsLocallyFreeOfRank r
                ((Scheme.Modules.pullback g.left).obj (projectiveFlatteningSections n J d))) := by
  let X := degreeProjectiveSpace n
  let M := projectiveFlatteningSections n J
  let v (d : ℕ) := P.eval (d : ℚ)
  have hqc (d : ℕ) : (M d).IsQuasicoherent := (projectiveFlatteningSections_coherent n J d).1
  have hft (d : ℕ) : (M d).IsFiniteType := (projectiveFlatteningSections_coherent n J d).2
  obtain ⟨L₁, hforward⟩ := fixedFamily_eventually_sectionRank n J P
  obtain ⟨L₂, hcomp⟩ := projectiveFlattening_fibreSectionsEventually n J
  obtain ⟨D, hD, hgeom⟩ := rankAtGeometricPoint_controls_tail n J P (max L₁ L₂)
  obtain ⟨E, hDE, htail⟩ := finiteRankConditions_detect_tail M hqc hft v D hgeom
  let H := ↥(Finset.Icc D E)
  obtain ⟨V, I, hfac⟩ := finiteRankConditions_factor (ι := H) (fun d => M d)
    (fun d => hqc d) (fun d => hft d) (fun d => v d)
  have hwindow {T : Over (Spec ↧ℂ)} (g : T ⟶ S) :
      (∃! h : T.left ⟶ I.subscheme, h ≫ I.subschemeι ≫ V.ι = g.left) ↔
        ∀ d ∈ Finset.Icc D E, IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
          f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g.left).obj (M d)) := by
    exact (hfac g.left).trans ⟨fun hw d hd => hw ⟨d, hd⟩, fun hw d => hw d d.property⟩
  let T₀ := Over.mk (I.subschemeι ≫ V.ι ≫ S.hom)
  let g₀ : T₀ ⟶ S := Over.homMk (I.subschemeι ≫ V.ι) (Category.assoc _ _ _)
  have hu₀ : ∃! h : T₀.left ⟶ I.subscheme, h ≫ I.subschemeι ≫ V.ι = g₀.left := by
    refine ⟨𝟙 _, Category.id_comp _, fun h hh => ?_⟩
    apply (cancel_mono (I.subschemeι ≫ V.ι)).1
    exact hh.trans (Category.id_comp _).symm
  have h₀ := htail g₀.left ((hwindow g₀).1 hu₀)
  have hflat := ProjectiveFlatteningStratumFlatnessProofs.flat_of_locallyFreeTail_on_stratum
    n J V I D fun d hd => (h₀ d hd).imp id fun ⟨r, _, hr⟩ => ⟨r, hr⟩
  have hpoly := geometricPolynomial_of_rankTail n J P g₀ D
    (fun d hd => hcomp d ((le_max_right _ _).trans (hD.trans hd))) h₀
  have hfixed := fixedFamily_of_flat_and_polynomial n J P g₀ hflat hpoly
  refine ⟨D, E, hDE, V, I, fun T g => ⟨?_, hwindow g⟩⟩
  constructor
  · rintro ⟨h, hh, -⟩
    let u : T ⟶ T₀ := Over.homMk h (by
      change h ≫ I.subschemeι ≫ V.ι ≫ S.hom = T.hom
      rw [← Category.assoc I.subschemeι V.ι S.hom,
        ← Category.assoc h (I.subschemeι ≫ V.ι) S.hom, hh, Over.w g])
    have he : u ≫ g₀ = g := Over.OverMorphism.ext hh
    have hf := fixedHilbertFamily_comap u hfixed
    rw [← ideal_pullback_comp, he] at hf
    exact hf
  · intro hf
    exact (hwindow g).2 fun d hd =>
      hforward T g hf d ((le_max_left _ _).trans (hD.trans (Finset.mem_Icc.mp hd).1))

#print axioms projectiveFlatteningStratum_factor_aux

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningProofs
