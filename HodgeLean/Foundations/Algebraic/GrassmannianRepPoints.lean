module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepScheme
public import HodgeLean.Foundations.Algebraic.GrassmannianRepGlue

@[expose] public section

/-! # Grassmannian representability: affine points of the Grassmannian

Chart morphisms and chart points correspond: two chart morphisms agree exactly when the
corresponding points of the Grassmannian functor agree. Every morphism from an affine scheme
into the Grassmannian is a chart morphism near each prime; two such morphisms that agree on a
Zariski cover agree; and chart morphisms on a cover that agree on overlaps glue.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Algebraic

variable {k n : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem f5rep_SpecMap_chartMor (g : B →+* C) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → B) :
    Spec.map (CommRingCat.ofHom g) ≫ f5rep_chartMor I y = f5rep_chartMor I (g ∘ y) := by
  rw [f5rep_chartMor_eq, f5rep_chartMor_eq, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply]
  generalize f5rep_chartToPoly k n I z = q
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, eval₂Hom_X', Function.comp_apply]

theorem f5rep_range_chartMor (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    Set.range (f5rep_chartMor I y) ⊆
      (Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I) :
        Set (Proj (f5_pluckerGrading k n))) := by
  rintro _ ⟨x, rfl⟩
  rw [f5rep_chartMor_eq, Scheme.Hom.comp_apply, SetLike.mem_coe,
    ← Proj.opensRange_awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos]
  exact ⟨_, rfl⟩

theorem f5rep_chartPoint_injective (J : f5_PluckerIndex k n) :
    Function.Injective (f5rep_chartPoint (A := B) J) := by
  intro z z' h
  have := congrArg (f5rep_chartEquiv (A := B) J)
    (Subtype.ext h : (⟨_, f5rep_chartPoint_inChart J z⟩ : {N // f5rep_InChart J N}) =
      ⟨_, f5rep_chartPoint_inChart J z'⟩)
  simpa [f5rep_chartEquiv, f5rep_chartCoords_chartPoint] using this

theorem f5rep_chartPoint_eq_of_chartMor_eq {I J : f5_PluckerIndex k n}
    {y : f5rep_ChartVar k n I → B} {y' : f5rep_ChartVar k n J → B}
    (h : f5rep_chartMor I y = f5rep_chartMor J y') : f5rep_chartPoint I y = f5rep_chartPoint J y' := by
  have hdet := f5rep_isUnit_of_chartMor_range I J y (h ▸ f5rep_range_chartMor J y')
  have h2 := (f5rep_chartMor_transition I J y hdet).trans h
  rw [← f5rep_chartMor_injective J h2, f5rep_chartPoint_transition I J y hdet]

theorem f5rep_chartMor_eq_of_chartPoint_eq {I J : f5_PluckerIndex k n}
    {y : f5rep_ChartVar k n I → B} {y' : f5rep_ChartVar k n J → B}
    (h : f5rep_chartPoint I y = f5rep_chartPoint J y') : f5rep_chartMor I y = f5rep_chartMor J y' := by
  have hJ : f5rep_InChart J (f5rep_chartPoint I y) := h ▸ f5rep_chartPoint_inChart J y'
  have hdet := (f5rep_chartPoint_inChart_iff I J y).mp hJ
  have h2 := (f5rep_chartPoint_transition I J y hdet).trans h
  have h3 : f5rep_transition I J y = y' := f5rep_chartPoint_injective J h2
  rw [← h3, f5rep_chartMor_transition I J y hdet]


/-- The restriction of a morphism from `Spec A` to the basic open `D(s)`.
Source: EGA I, §1.3 (the affine opens `D(s)` of `Spec A`). -/
abbrev f5rep_resH {X : Scheme} (s : A) (x : Spec (CommRingCat.of A) ⟶ X) :
    Spec (CommRingCat.of (f5rep_Loc s)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc s))) ≫ x

example {X : Scheme} (s : A) (x : Spec (CommRingCat.of A) ⟶ X) :
    f5rep_resH s x = Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc s))) ≫ x := rfl

/-- Near every prime, a morphism from an affine scheme into the Grassmannian is a chart
morphism. -/
theorem f5rep_exists_local_chartMor (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n))
    (p : PrimeSpectrum A) :
    ∃ s ∉ p.asIdeal, ∃ (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → f5rep_Loc s),
      f5rep_resH s x = f5rep_chartMor I y := by
  have hx : x p ∈ (⨆ I, Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I)) := by
    rw [show (⨆ I, Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I)) = ⊤ from
      f5rep_charts_cover k n]
    trivial
  obtain ⟨I, hI⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  set U := x ⁻¹ᵁ Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I)
  have hU : p ∈ U := hI
  obtain ⟨_, ⟨s, rfl⟩, hps, hsU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := p)
      (u := (U : Set (Spec (CommRingCat.of A)))) hU U.2
  refine ⟨s, hps, ?_⟩
  obtain ⟨y, hy⟩ := f5rep_exists_chartMor I (f5rep_resH s x) (by
    rintro _ ⟨z, rfl⟩
    rw [f5rep_resH, Scheme.Hom.comp_apply]
    apply hsU
    have := PrimeSpectrum.localization_away_comap_range (f5rep_Loc s) s
    have hz : (Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc s))) z : PrimeSpectrum A) ∈
        Set.range (PrimeSpectrum.comap (algebraMap A (f5rep_Loc s))) := ⟨z, rfl⟩
    rw [this] at hz
    exact hz)
  exact ⟨I, y, hy.symm⟩

/-- Two morphisms from an affine scheme that agree on a Zariski cover agree. -/
theorem f5rep_hom_ext_local {X : Scheme} {x x' : Spec (CommRingCat.of A) ⟶ X}
    (h : ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal, f5rep_resH s x = f5rep_resH s x') : x = x' := by
  let T := {s : A | f5rep_resH s x = f5rep_resH s x'}
  have hT : Ideal.span (Set.range (Subtype.val : T → A)) = ⊤ := by
    rw [Subtype.range_coe]
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨s, hs, e⟩ := h ⟨m, hm.isPrime⟩
    exact hs (hle (Ideal.subset_span e))
  refine (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hT).openCover.hom_ext
    _ _ fun i => ?_
  exact i.2

/-- Morphisms from the basic opens of a Zariski cover of an affine scheme that agree on
overlaps glue. -/
theorem f5rep_exists_glue_hom {X : Scheme} (S : Set A) (hS : Ideal.span S = ⊤)
    (g : ∀ s : S, Spec (CommRingCat.of (f5rep_Loc s.1)) ⟶ X)
    (hg : ∀ s t : S, Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := A) (A := f5rep_Loc s.1) (B := f5rep_Loc t.1))) ≫ g s =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A)
        (A := f5rep_Loc s.1) (B := f5rep_Loc t.1)).toRingHom) ≫ g t) :
    ∃ x : Spec (CommRingCat.of A) ⟶ X, ∀ s : S, f5rep_resH s.1 x = g s := by
  have hS' : Ideal.span (Set.range (Subtype.val : S → A)) = ⊤ := by rwa [Subtype.range_coe]
  have hc : ∀ i j : S,
      pullback.fst ((Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hS').openCover.f i)
        ((Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hS').openCover.f j) ≫ g i =
      pullback.snd ((Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hS').openCover.f i)
        ((Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hS').openCover.f j) ≫
          g j := by
    intro i j
    have e1 := pullbackSpecIso_inv_fst A (f5rep_Loc i.1) (f5rep_Loc j.1)
    have e2 := pullbackSpecIso_inv_snd A (f5rep_Loc i.1) (f5rep_Loc j.1)
    change pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc i.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc j.1)))) ≫ g i =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc i.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (f5rep_Loc j.1)))) ≫ g j
    rw [← cancel_epi (pullbackSpecIso A (f5rep_Loc i.1) (f5rep_Loc j.1)).inv,
      reassoc_of% e1, reassoc_of% e2]
    exact hg i j
  refine ⟨(Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hS').openCover.glueMorphisms
    g hc, fun s => ?_⟩
  exact (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) _ hS').openCover.ι_glueMorphisms
    g hc s

end HodgeLean.Foundations.Algebraic
