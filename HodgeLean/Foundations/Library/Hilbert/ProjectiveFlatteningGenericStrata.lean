module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
public import HodgeLean.Foundations.Library.Mathlib.GenericFlatSmooth
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.LocallyClosed
import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

@[expose] public section

/-! # Generic-flatness strata for an embedded projective family (H-hilb unit U1e)

Three statements: one generic-flatness step over an integral locally Noetherian base, a
Noetherian-induction helper on topological spaces, and the cover of an affine Noetherian base by
finitely many reduced affine strata over which the embedded family is flat.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningGenericStrata

/-- The reduced induced closed-subscheme structure on a closed set is reduced: its affine charts
are quotients by vanishing ideals, which are radical. -/
theorem vanishingIdeal_subscheme_isReduced {Z : Scheme.{0}} (C : Closeds Z) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by
  set I := Scheme.IdealSheafData.vanishingIdeal C
  have h : ∀ U : Z.affineOpens, IsReduced (I.subschemeCover.openCover.X U) := fun U => by
    have : _root_.IsReduced (Γ(Z, U.1) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _)
    change IsReduced (Spec (CommRingCat.of (Γ(Z, U.1) ⧸ I.ideal U)))
    infer_instance
  exact @IsReduced.of_openCover _ I.subschemeCover.openCover h

/-- The Noetherian-induction step on closed sets: every closed set is covered by finitely many
locally closed sets with the generic property. -/
theorem exists_finite_locallyClosed_cover_of_closeds {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (Q : Set X → Prop)
    (hQ : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ W ⊆ Z, W.Nonempty ∧
      IsOpen (Subtype.val ⁻¹' W : Set Z) ∧ Q W)
    (C : Closeds X) :
    ∃ 𝒲 : Set (Set X), 𝒲.Finite ∧ (∀ W ∈ 𝒲, IsLocallyClosed W ∧ Q W) ∧
      (C : Set X) ⊆ ⋃₀ 𝒲 := by
  induction C using WellFoundedLT.induction with
  | ind C ih =>
  by_cases hne : (C : Set X).Nonempty
  · by_cases hirr : IsPreirreducible (C : Set X)
    · obtain ⟨W, hWC, hWne, hWo, hQW⟩ := hQ C C.isClosed ⟨hne, hirr⟩
      obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hWo
      have hW : W = O ∩ (C : Set X) := by
        ext x
        constructor
        · intro hx
          refine ⟨?_, hWC hx⟩
          have : (⟨x, hWC hx⟩ : (C : Set X)) ∈ Subtype.val ⁻¹' O := by
            rw [hOW]
            exact hx
          exact this
        · rintro ⟨hxO, hxC⟩
          have : (⟨x, hxC⟩ : (C : Set X)) ∈ Subtype.val ⁻¹' W := by
            rw [← hOW]
            exact hxO
          exact this
      let C' : Closeds X := ⟨(C : Set X) \ O, C.isClosed.sdiff hO⟩
      have hle : C' ≤ C := SetLike.coe_subset_coe.mp Set.diff_subset
      have hlt : C' < C := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        obtain ⟨x, hx⟩ := hWne
        rw [hW] at hx
        have hx' : x ∈ (C' : Set X) := by
          rw [heq]
          exact hx.2
        exact (show x ∈ (C : Set X) \ O from hx').2 hx.1
      obtain ⟨𝒲, hfin, hprop, hcov⟩ := ih C' hlt
      refine ⟨insert W 𝒲, hfin.insert W, ?_, ?_⟩
      · rintro V (rfl | hV)
        · exact ⟨⟨O, C, hO, C.isClosed, hW⟩, hQW⟩
        · exact hprop V hV
      · intro x hx
        by_cases hxO : x ∈ O
        · exact Set.mem_sUnion.mpr ⟨W, Set.mem_insert _ _, hW ▸ ⟨hxO, hx⟩⟩
        · obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (hcov ⟨hx, hxO⟩)
          exact Set.mem_sUnion.mpr ⟨V, Set.mem_insert_of_mem _ hV, hxV⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      push_neg at hirr
      obtain ⟨z₁, z₂, hz₁, hz₂, hsub, hn₁, hn₂⟩ := hirr
      let A : Closeds X := ⟨(C : Set X) ∩ z₁, C.isClosed.inter hz₁⟩
      let B : Closeds X := ⟨(C : Set X) ∩ z₂, C.isClosed.inter hz₂⟩
      have hA : A < C := by
        refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp Set.inter_subset_left) ?_
        intro heq
        apply hn₁
        intro x hx
        have hx' : x ∈ (A : Set X) := by
          rw [heq]
          exact hx
        exact (show x ∈ (C : Set X) ∩ z₁ from hx').2
      have hB : B < C := by
        refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp Set.inter_subset_left) ?_
        intro heq
        apply hn₂
        intro x hx
        have hx' : x ∈ (B : Set X) := by
          rw [heq]
          exact hx
        exact (show x ∈ (C : Set X) ∩ z₂ from hx').2
      obtain ⟨𝒜, hfa, hpa, hca⟩ := ih A hA
      obtain ⟨ℬ, hfb, hpb, hcb⟩ := ih B hB
      refine ⟨𝒜 ∪ ℬ, hfa.union hfb, fun V hV => hV.elim (hpa V) (hpb V), ?_⟩
      intro x hx
      rcases hsub hx with h₁ | h₂
      · obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (hca ⟨hx, h₁⟩)
        exact Set.mem_sUnion.mpr ⟨V, Or.inl hV, hxV⟩
      · obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (hcb ⟨hx, h₂⟩)
        exact Set.mem_sUnion.mpr ⟨V, Or.inr hV, hxV⟩
  · refine ⟨∅, Set.finite_empty, by simp, ?_⟩
    intro x hx
    exact absurd ⟨x, hx⟩ hne

end ProjectiveFlatteningGenericStrata

/-- Noetherian induction: a property that holds on a nonempty open of every irreducible closed
subset yields finitely many locally closed pieces with it, covering the space.
Source: Stacks Project (2026), Tag 0052 (Lemma 5.9.4, Noetherian induction) and Tag 053Y
(constructible stratifications), citation not checked against the text. -/
theorem exists_finite_locallyClosed_cover_of_generic {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (Q : Set X → Prop)
    (hQ : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ W ⊆ Z, W.Nonempty ∧
      IsOpen (Subtype.val ⁻¹' W : Set Z) ∧ Q W) :
    ∃ (m : ℕ) (W : Fin m → Set X), (∀ i, IsLocallyClosed (W i) ∧ Q (W i)) ∧
      ⋃ i, W i = Set.univ := by
  obtain ⟨𝒲, hfin, hprop, hcov⟩ :=
    ProjectiveFlatteningGenericStrata.exists_finite_locallyClosed_cover_of_closeds Q hQ ⊤
  haveI : Finite 𝒲 := hfin.to_subtype
  let e := Finite.equivFin 𝒲
  refine ⟨Nat.card 𝒲, fun i => (e.symm i).1, fun i => hprop _ (e.symm i).2, ?_⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (hcov (by simp))
  refine Set.mem_iUnion.mpr ⟨e ⟨V, hV⟩, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hxV

/-- One generic-flatness step: over an integral locally Noetherian base the embedded
family is flat over a nonempty affine open.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005),
§4 Theorem 4.3, step (A); EGA IV₂, Théorème 6.9.1, citation not checked against the text. -/
theorem projectiveFlattening_exists_affine_flat_open_of_integral (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsIntegral S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ U : S.left.Opens, (U : Set S.left).Nonempty ∧ IsAffineOpen U ∧
      let T : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ S.hom)
      let g : T ⟶ S := Over.homMk U.ι rfl
      Flat ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
        pullback.snd (degreeProjectiveSpace n).hom T.hom) := by
  let X := degreeProjectiveSpace n
  letI : IsProjective X.hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  let q := pullback.snd X.hom S.hom
  letI : IsProjective q := HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  letI : IsProper q := IsProjective.isProper
  let f := J.subschemeι ≫ q
  haveI : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (J.subschemeι ≫ q))
  haveI : QuasiCompact f := inferInstanceAs (QuasiCompact (J.subschemeι ≫ q))
  obtain ⟨U₀, hU₀, hflat⟩ := gfs_exists_flat_over_dense_open f
  obtain ⟨x, hx⟩ := hU₀.nonempty
  obtain ⟨V, hVaff, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens S.left) (show x ∈ U₀ from hx)
  refine ⟨V, ⟨x, hxV⟩, hVaff, ?_⟩
  intro T g
  let j : (V : Scheme) ⟶ U₀ := S.left.homOfLE hVU
  have hj : j ≫ U₀.ι = Scheme.Opens.ι V := S.left.homOfLE_ι hVU
  have s := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square X g J
  have t := (isPullback_morphismRestrict f U₀).flip
  let comapFam := (J.comap (productMap X g)).subschemeι ≫ pullback.snd X.hom T.hom
  let top := (J.comapIso (productMap X g)).hom ≫ pullback.snd _ _
  have hw : top ≫ f = (comapFam ≫ j) ≫ U₀.ι := by
    rw [Category.assoc comapFam j U₀.ι, hj]
    exact s.w
  let h₁₁ := t.lift top (comapFam ≫ j) hw
  have s' : IsPullback (h₁₁ ≫ (f ⁻¹ᵁ U₀).ι) comapFam f (j ≫ U₀.ι) := by
    rw [IsPullback.lift_fst, hj]
    exact s
  have p : h₁₁ ≫ (f ∣_ U₀) = comapFam ≫ j := IsPullback.lift_snd _ _ _ _
  exact MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_right s' p t) hflat

end HodgeLean.Foundations.Library.Hilbert

#print axioms HodgeLean.Foundations.Library.Hilbert.exists_finite_locallyClosed_cover_of_generic
#print axioms HodgeLean.Foundations.Library.Hilbert.projectiveFlattening_exists_affine_flat_open_of_integral
#print axioms HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGenericStrata.vanishingIdeal_subscheme_isReduced
