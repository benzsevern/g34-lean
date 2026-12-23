module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bChartLocal
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bTangentLocal
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bClasses
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aThom

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

section Points
variable {Y N : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} (Q : N ⟶ Y)
  (π : N ⟶ (pullback p p : Scheme.{0})) (hQπ : Q ≫ pullback.diagonal p = π)
  (C : AlgebraicCycle N ℚ) (γ : AlgebraicCycle Y ℚ)
  (hC : ∀ η, C η ≠ 0 → ∃ y : Y, closure {η} = π ⁻¹' closure {pullback.diagonal p y})
  (hγ : ∀ y, γ y = a3b3_fullPreimageCoeff π C (pullback.diagonal p y))
include hQπ

omit hQπ in
theorem a3b4b_diag_closure [IsSeparated p] (y y' : Y) :
    pullback.diagonal p y ∈ closure {pullback.diagonal p y'} ↔ y ∈ closure {y'} := by
  rw [(pullback.diagonal p).isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
    Set.image_singleton]
  rfl

theorem a3b4b_mem_fullPreimage [IsSeparated p] (n : N) (y : Y) :
    n ∈ π ⁻¹' closure {pullback.diagonal p y} ↔ Q n ∈ closure {y} := by
  rw [Set.mem_preimage, ← hQπ, Scheme.Hom.comp_apply, a3b4b_diag_closure]

include hC hγ in

theorem a3b4b_thom_support [IsSeparated p] (n : N) :
    n ∈ ⋃ η ∈ C.support, closure {η} ↔ Q n ∈ ⋃ y ∈ γ.support, closure {y} := by
  constructor
  · intro hn
    obtain ⟨η, hη, hnη⟩ := Set.mem_iUnion₂.1 hn
    obtain ⟨y₀, hy₀⟩ := hC η hη
    rw [hy₀, a3b4b_mem_fullPreimage Q π hQπ] at hnη
    refine Set.mem_iUnion₂.2 ⟨y₀, ?_, hnη⟩
    rw [Function.mem_support, hγ, a3b3_fullPreimageCoeff_eq π C _ η hy₀]
    exact hη
  · intro hn
    obtain ⟨y₀, hy₀, hny⟩ := Set.mem_iUnion₂.1 hn
    rw [Function.mem_support, hγ] at hy₀
    unfold a3b3_fullPreimageCoeff at hy₀
    split_ifs at hy₀ with hex
    · refine Set.mem_iUnion₂.2 ⟨hex.choose, hy₀, ?_⟩
      rw [hex.choose_spec, a3b4b_mem_fullPreimage Q π hQπ]
      exact hny
    · exact absurd rfl hy₀

include hC hγ in

theorem a3b4b_thom_supportC [IsSeparated p] (n : a3b4_an (Q ≫ p)) :
    n ∈ a3b4_cycleSupport (Q ≫ p) C ↔
      a3b4_anMap (q' := p) Q rfl n ∈ a3b4_cycleSupport p γ :=
  a3b4b_thom_support Q π hQπ C γ hC hγ (Point.underlying n)

theorem a3b4b_fullPreimage_inj [IsSeparated p] (z₀ : Y ⟶ N) (hz₀ : z₀ ≫ Q = 𝟙 Y) (y y' : Y)
    (h : π ⁻¹' closure {pullback.diagonal p y} = π ⁻¹' closure {pullback.diagonal p y'}) :
    y = y' := by
  have key : ∀ a b : Y, π ⁻¹' closure {pullback.diagonal p a} =
      π ⁻¹' closure {pullback.diagonal p b} → a ∈ closure {b} := by
    intro a b hab
    have h1 : z₀ a ∈ π ⁻¹' closure {pullback.diagonal p a} := by
      rw [a3b4b_mem_fullPreimage Q π hQπ, ← Scheme.Hom.comp_apply, hz₀]
      exact subset_closure rfl
    rw [hab, a3b4b_mem_fullPreimage Q π hQπ, ← Scheme.Hom.comp_apply, hz₀] at h1
    exact h1
  have h1 := key y y' h
  have h2 := key y' y h.symm
  exact ((specializes_iff_mem_closure.2 h2).antisymm (specializes_iff_mem_closure.2 h1)).eq

include hC hγ in

theorem a3b4b_thom_cond [IsSeparated p] (η : N) (y₀ : Y)
    (hηy : closure {η} = π ⁻¹' closure {pullback.diagonal p y₀})
    (s : C(a3b4_an p, a3b4_an (Q ≫ p))) (hs : ∀ y, a3b4_anMap (q' := p) Q rfl (s y) = y)
    (x : a3b4_an p) :
    (∃ U : Set (ComplexPoint (Over.mk (Q ≫ p))), IsOpen U ∧ s x ∈ U ∧
        U ∩ a3b4_cycleSupport (Q ≫ p) C ⊆ Point.underlying ⁻¹' closure {η}) ↔
      ∃ U : Set (ComplexPoint (Over.mk p)), IsOpen U ∧ x ∈ U ∧
        U ∩ a3b4_cycleSupport p γ ⊆ Point.underlying ⁻¹' closure {y₀} := by
  constructor
  · rintro ⟨U, hU, hxU, hsub⟩
    refine ⟨s ⁻¹' U, hU.preimage s.continuous, hxU, fun y ⟨hyU, hyγ⟩ => ?_⟩
    have hsC : s y ∈ a3b4_cycleSupport (Q ≫ p) C := by
      rw [a3b4b_thom_supportC Q π hQπ C γ hC hγ, hs y]
      exact hyγ
    have := hsub ⟨hyU, hsC⟩
    rw [Set.mem_preimage, hηy, a3b4b_mem_fullPreimage Q π hQπ] at this
    have e : Q (Point.underlying (s y)) = Point.underlying y := by
      conv_rhs => rw [← hs y]
      rfl
    rw [Set.mem_preimage, ← e]
    exact this
  · rintro ⟨U, hU, hxU, hsub⟩
    refine ⟨a3b4_anMap (q' := p) Q rfl ⁻¹' U,
      hU.preimage (a3b4_anMap (q' := p) Q rfl).hom.continuous, by
        rw [Set.mem_preimage, hs x]; exact hxU, fun n ⟨hnU, hnC⟩ => ?_⟩
    rw [a3b4b_thom_supportC Q π hQπ C γ hC hγ] at hnC
    have := hsub ⟨hnU, hnC⟩
    rw [Set.mem_preimage, hηy, a3b4b_mem_fullPreimage Q π hQπ]
    exact this

include hC hγ in

theorem a3b4b_thom_mult [IsSeparated p] [QuasiCompact (Q ≫ p)] [QuasiCompact p]
    (z₀ : Y ⟶ N) (hz₀ : z₀ ≫ Q = 𝟙 Y)
    (s : C(a3b4_an p, a3b4_an (Q ≫ p))) (hs : ∀ y, a3b4_anMap (q' := p) Q rfl (s y) = y)
    (x : a3b4_an p) :
    a3b4_multiplicity (Q ≫ p) C (s x) = a3b4_multiplicity p γ x := by
  classical
  have hsuppC : ∀ η, C η ≠ 0 → ∃ y : Y, closure {η} = π ⁻¹' closure {pullback.diagonal p y} :=
    hC
  have hsuppγ : ∀ y, γ y ≠ 0 → ∃ η : N, closure {η} = π ⁻¹' closure {pullback.diagonal p y} ∧
      C η ≠ 0 := by
    intro y hy
    rw [hγ] at hy
    unfold a3b3_fullPreimageCoeff at hy
    split_ifs at hy with hex
    · exact ⟨hex.choose, hex.choose_spec, hy⟩
    · exact absurd rfl hy
  have hcoef : ∀ η y, closure {η} = π ⁻¹' closure {pullback.diagonal p y} → γ y = C η :=
    fun η y h => by rw [hγ, a3b3_fullPreimageCoeff_eq π C _ η h]
  have hgen : ∀ a b : N, closure {a} = closure {b} → a = b := fun a b h =>
    (inseparable_iff_closure_eq.2 h).eq
  unfold a3b4_multiplicity
  refine Finset.sum_bij' (fun η hη => (hsuppC η (by simpa using hη)).choose)
    (fun y hy => (hsuppγ y (by simpa using hy)).choose) ?_ ?_ ?_ ?_ ?_
  · intro η hη
    have hη' : C η ≠ 0 := by simpa using hη
    simp only [Set.Finite.mem_toFinset, Function.mem_support]
    rw [hcoef η _ (hsuppC η hη').choose_spec]
    exact hη'
  · intro y hy
    have hy' : γ y ≠ 0 := by simpa using hy
    simp only [Set.Finite.mem_toFinset, Function.mem_support]
    exact (hsuppγ y hy').choose_spec.2
  · intro η hη
    have hη' : C η ≠ 0 := by simpa using hη
    apply hgen
    have hy0 : γ (hsuppC η hη').choose ≠ 0 := by
      rw [hcoef η _ (hsuppC η hη').choose_spec]
      exact hη'
    exact ((hsuppγ _ hy0).choose_spec.1).trans (hsuppC η hη').choose_spec.symm
  · intro y hy
    have hy' : γ y ≠ 0 := by simpa using hy
    apply a3b4b_fullPreimage_inj Q π hQπ z₀ hz₀
    exact ((hsuppC _ (hsuppγ y hy').choose_spec.2).choose_spec).symm.trans
      (hsuppγ y hy').choose_spec.1
  · intro η hη
    have hη' : C η ≠ 0 := by simpa using hη
    have hspec := (hsuppC η hη').choose_spec
    exact if_congr (a3b4b_thom_cond Q π hQπ C γ hC hγ η _ hspec s hs x)
      (hcoef η _ hspec).symm rfl

end Points

theorem a3b4b_thom {Y N : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y]
    [Smooth p] [IsSeparated p] (Q : N ⟶ Y) (π : N ⟶ (pullback p p : Scheme.{0}))
    (hQπ : Q ≫ pullback.diagonal p = π) (z₀ : Y ⟶ N) (hz₀ : z₀ ≫ Q = 𝟙 Y)
    [LocallyOfFiniteType Q] [QuasiCompact Q] [IsSeparated Q]
    (hloc : ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ ∃ (r : ℕ)
      (coord : (Q ⁻¹ᵁ U.1).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) ℂ))),
      IsPullback (Q ∣_ U.1) coord (U.1.ι ≫ p)
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ)))))
    (qZ : N ⟶ Spec (CommRingCat.of ℂ)) (hq : Q ≫ p = qZ) [LocallyOfFiniteType qZ]
    [QuasiCompact qZ] [IsSeparated qZ]
    (s : C(a3b4_an p, a3b4_an qZ)) (hs : ∀ y, a3b4_anMap (q' := p) Q hq (s y) = y)
    (C : AlgebraicCycle N ℚ) (γ : AlgebraicCycle Y ℚ)
    (hC : ∀ η, C η ≠ 0 → ∃ y : Y, closure {η} = π ⁻¹' closure {pullback.diagonal p y})
    (hγ : ∀ y, γ y = a3b3_fullPreimageCoeff π C (pullback.diagonal p y)) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an qZ) (a3b4_cycleSupport qZ C)ᶜ)
      (2 * c))
    (hβ : a3b4_IsCycleClass qZ C c β) :
    ∃ h, a3b4_IsCycleClass p γ c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap (TopCat.ofHom s) _ _ h) β) := by
  subst hq
  have hsupp : ∀ y, (TopCat.ofHom s) y ∈ a3b4_cycleSupport (Q ≫ p) C →
      y ∈ a3b4_cycleSupport p γ := fun y hy => by
    rw [a3b4b_thom_supportC Q π hQπ C γ hC hγ] at hy
    change a3b4_anMap (q' := p) Q rfl (s y) ∈ _ at hy
    rwa [hs y] at hy
  refine ⟨hsupp, ?_⟩
  intro r e hS x hx hxγ hhol
  obtain ⟨U, hxU, r', coord, hP⟩ := hloc (Point.underlying x)
  obtain ⟨W, E', hWo, hxW, hWe, hhol', hE'₁, hE'₂⟩ :=
    a3b4b_flatteningChart_local p Q U coord hP e hhol x hx hxU
  have hS' : ∀ n ∈ E'.source, n ∈ a3b4_cycleSupport (Q ≫ p) C ↔ (E' n).2 = 0 := by
    intro n hn
    have hQn := hE'₂ n hn
    rw [a3b4b_thom_supportC Q π hQπ C γ hC hγ, (hE'₁ n hQn).2]
    exact hS _ (hWe hQn)
  have hsx : s x ∈ E'.source := (hE'₁ (s x) (by rw [hs x]; exact hxW)).1
  have hsxC : s x ∈ a3b4_cycleSupport (Q ≫ p) C := by
    rw [a3b4b_thom_supportC Q π hQπ C γ hC hγ, hs x]
    exact hxγ
  obtain ⟨W'', hW''E, hW''o, hsxW'', hres⟩ := hβ _ E' hS' (s x) hsx hsxC hhol'
  have hW₀ : W ∩ s ⁻¹' W'' ⊆ e.source := fun y hy => hWe hy.1
  have hFW : ∀ y ∈ W ∩ s ⁻¹' W'', s y ∈ W'' := fun y hy => hy.2
  have hF : ∀ y ∈ W ∩ s ⁻¹' W'', (E' (s y)).2 = (e y).2 := by
    intro y hy
    have := (hE'₁ (s y) (by rw [hs y]; exact hy.1)).2
    rw [this, hs y]
  obtain ⟨hT, hTeq⟩ := a3b4a_thomNaturality_of e E' (a3b4_cycleSupport p γ)
    (a3b4_cycleSupport (Q ≫ p) C) hS hS' s (W ∩ s ⁻¹' W'') W'' hW₀ hW''E hFW hF
  refine ⟨W ∩ s ⁻¹' W'', hW₀, hWo.inter (hW''o.preimage s.continuous), ⟨hxW, hsxW''⟩, ?_⟩
  have hpair : a3b4_neighborhoodPairMap (W ∩ s ⁻¹' W'') (a3b4_cycleSupport p γ) ≫
      a3b4_supportPairMap (TopCat.ofHom s) _ _ hsupp =
      a3b4a_restrictPairMap s (W ∩ s ⁻¹' W'') (a3b4_cycleSupport p γ) W''
        (a3b4_cycleSupport (Q ≫ p) C) hFW hT ≫
      a3b4_neighborhoodPairMap W'' (a3b4_cycleSupport (Q ≫ p) C) :=
    a3b4b_pairHom_ext _ _ fun _ => rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hpair, relativeCohomologyMap_comp,
    LinearMap.comp_apply, hres, map_smul, hTeq,
    a3b4b_thom_mult Q π hQπ C γ hC hγ z₀ hz₀ s hs x]

end HodgeLean.Adapters
