module

public import HodgeLean.Adapters.NormalConeB4aDefs
public import HodgeLean.Adapters.CycleClassDivisorLocal

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular
open TopologicalSpace

theorem a3b4b_pairHom_ext {T T' : TopCat.{0}} {S : Set T} {S' : Set T'}
    (F G : TopPair.ofSubset (X := T) S ⟶ TopPair.ofSubset (X := T') S')
    (h : ∀ x, TopPair.Hom.fst F x = TopPair.Hom.fst G x) : F = G := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext a
    apply Subtype.ext
    have hF := ConcreteCategory.congr_hom F.hom.w a
    have hG := ConcreteCategory.congr_hom G.hom.w a
    simp only [TopCat.comp_app] at hF hG
    exact hF.trans ((h a.1).trans hG.symm)
  · ext x
    exact h x

theorem a3b4b_supportPairMap_eq_comp {Y Z : TopCat.{0}} (f : Y ⟶ Z) (A : Set Y) (S : Closeds Z)
    (h : ∀ x, f x ∈ (S : Set Z) → x ∈ A) :
    a3b4_supportPairMap f A S h =
      TopPair.ofSubsetHom (A := Aᶜ) (B := ((S.preimage f.hom.continuous : Closeds Y) : Set Y)ᶜ)
        (𝟙 Y) (fun x hx hS => hx (h x hS)) ≫ ccm17_preimagePair Y Z f.hom S :=
  a3b4b_pairHom_ext _ _ fun _ => rfl

theorem a3b4b_relativeCohomologyMap_eq_id {Y : TopCat.{0}} {A B : Set Y} (hAB : A = B)
    (F : TopPair.ofSubset (X := Y) Aᶜ ⟶ TopPair.ofSubset (X := Y) Bᶜ)
    (hF : ∀ x, TopPair.Hom.fst F x = x) (n : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := Y) Bᶜ) n) :
    relativeCohomologyMap ℚ n F β = cast (by rw [hAB]) β := by
  subst hAB
  have : F = 𝟙 _ := a3b4b_pairHom_ext _ _ hF
  subst this
  simp

theorem a3b4b_relativeCup_congr {Y : TopCat.{0}} (A B S T : Closeds Y) (hA : A = S) (hB : B = T)
    (m n : ℕ) (P : TopPair.ofSubset (X := Y) (S : Set Y)ᶜ ⟶ TopPair.ofSubset (X := Y) (A : Set Y)ᶜ)
    (Q : TopPair.ofSubset (X := Y) (T : Set Y)ᶜ ⟶ TopPair.ofSubset (X := Y) (B : Set Y)ᶜ)
    (R : TopPair.ofSubset (X := Y) ((S ⊓ T : Closeds Y) : Set Y)ᶜ ⟶
      TopPair.ofSubset (X := Y) ((A ⊓ B : Closeds Y) : Set Y)ᶜ)
    (hP : ∀ x, TopPair.Hom.fst P x = x) (hQ : ∀ x, TopPair.Hom.fst Q x = x)
    (hR : ∀ x, TopPair.Hom.fst R x = x)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := Y) (A : Set Y)ᶜ) m)
    (γ : RelativeCohomology ℚ (TopPair.ofSubset (X := Y) (B : Set Y)ᶜ) n) :
    relativeCohomologyMap ℚ (m + n) R (ccm15_relativeCup Y A B m n β γ) =
      ccm15_relativeCup Y S T m n (relativeCohomologyMap ℚ m P β)
        (relativeCohomologyMap ℚ n Q γ) := by
  subst hA hB
  have hP' : P = 𝟙 _ := a3b4b_pairHom_ext _ _ hP
  have hQ' : Q = 𝟙 _ := a3b4b_pairHom_ext _ _ hQ
  have hR' : R = 𝟙 _ := a3b4b_pairHom_ext _ _ hR
  subst hP' hQ' hR'
  simp

theorem a3b4b_diagonal_cup {Y Z : TopCat.{0}} (δ : Y ⟶ Z) (p₁ p₂ : Z ⟶ Y)
    (h₁ : ∀ x, p₁ (δ x) = x) (h₂ : ∀ x, p₂ (δ x) = x) (S T : Closeds Y) (m n : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) m)
    (γ : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) n) :
    ∃ h, relativeCohomologyMap ℚ (m + n)
        (a3b4_supportPairMap δ ((S ⊓ T : Closeds Y) : Set Y)
          (((S.preimage p₁.hom.continuous) ⊓ (T.preimage p₂.hom.continuous) : Closeds Z) : Set Z)
          h)
        (ccm15_relativeCup Z (S.preimage p₁.hom.continuous) (T.preimage p₂.hom.continuous) m n
          (relativeCohomologyMap ℚ m (ccm17_preimagePair _ _ p₁.hom S) β)
          (relativeCohomologyMap ℚ n (ccm17_preimagePair _ _ p₂.hom T) γ)) =
      ccm15_relativeCup Y S T m n β γ := by
  have h : ∀ x, δ x ∈ (((S.preimage p₁.hom.continuous) ⊓ (T.preimage p₂.hom.continuous) :
      Closeds Z) : Set Z) → x ∈ ((S ⊓ T : Closeds Y) : Set Y) := by
    rintro x ⟨hS, hT⟩
    exact ⟨h₁ x ▸ hS, h₂ x ▸ hT⟩
  refine ⟨h, ?_⟩
  rw [a3b4b_supportPairMap_eq_comp, relativeCohomologyMap_comp, LinearMap.comp_apply,
    ccm17_relativeCup_pullback]
  have hA : (S.preimage p₁.hom.continuous).preimage δ.hom.continuous = S := by
    ext x
    exact Iff.of_eq (congrArg (· ∈ (S : Set Y)) (h₁ x))
  have hB : (T.preimage p₂.hom.continuous).preimage δ.hom.continuous = T := by
    ext x
    exact Iff.of_eq (congrArg (· ∈ (T : Set Y)) (h₂ x))
  refine (a3b4b_relativeCup_congr _ _ S T hA hB m n
    (TopPair.ofSubsetHom (𝟙 Y) (fun x hx hS => hx (by rw [hA] at hS; simpa using hS)))
    (TopPair.ofSubsetHom (𝟙 Y) (fun x hx hS => hx (by rw [hB] at hS; simpa using hS)))
    _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _).trans ?_
  rw [← LinearMap.comp_apply (relativeCohomologyMap ℚ m _), ← relativeCohomologyMap_comp,
    ← LinearMap.comp_apply (relativeCohomologyMap ℚ m _), ← relativeCohomologyMap_comp,
    a3b4b_relativeCohomologyMap_eq_id rfl _ (fun x => h₁ x),
    ← LinearMap.comp_apply (relativeCohomologyMap ℚ n _), ← relativeCohomologyMap_comp,
    ← LinearMap.comp_apply (relativeCohomologyMap ℚ n _), ← relativeCohomologyMap_comp,
    a3b4b_relativeCohomologyMap_eq_id rfl _ (fun x => h₂ x)]
  rfl

theorem a3b4b_anMap_eq_self {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} (g : Z ⟶ Z)
    (hg : g ≫ q = q) (hgid : g = 𝟙 Z) (z : a3b4_an q) : a3b4_anMap g hg z = z := by
  subst hgid
  exact a3b4a_anMap_id _ _

theorem a3b4b_anMap_retract {Z Z' : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} (δ : Z ⟶ Z') (r : Z' ⟶ Z) (hδ : δ ≫ q' = q)
    (hr : r ≫ q = q') (hrδ : δ ≫ r = 𝟙 Z) (z : a3b4_an q) :
    a3b4_anMap r hr (a3b4_anMap δ hδ z) = z := by
  rw [a3b4a_anMap_comp δ r hδ hr (by rw [Category.assoc, hr, hδ])]
  exact a3b4b_anMap_eq_self _ _ hrδ z

end HodgeLean.Adapters
