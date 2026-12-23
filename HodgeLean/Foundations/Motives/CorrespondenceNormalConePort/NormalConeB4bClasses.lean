module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCup

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

universe u

theorem a3b4b_imageCycle_congr {Z Z' N : Scheme.{u}} (g : Z ⟶ N) (g' : Z' ⟶ N)
    (h : g.ker = g'.ker) (hN : IsNoetherian N) :
    a3b3_imageCycle g hN = a3b3_imageCycle g' hN := by
  unfold a3b3_imageCycle
  generalize_proofs h1 h2 h3 h4
  revert h1 h2 h3 h4
  rw [h]
  intros
  rfl

theorem a3b4b_cycleClass_congr {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] (γ₁ γ₂ : AlgebraicCycle Z ℚ)
    (h : γ₁ = γ₂) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ₂)ᶜ)
      (2 * c))
    (hβ : a3b4_IsCycleClass q γ₂ c β) :
    ∃ β₁, a3b4_IsCycleClass q γ₁ c β₁ ∧
      ∀ (T : TopCat.{0}) (F : T ⟶ a3b4_an q) (A : Set T) h₁ h₂,
        relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap F A (a3b4_cycleSupport q γ₁) h₁)
            β₁ =
          relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap F A (a3b4_cycleSupport q γ₂) h₂)
            β := by
  subst h
  exact ⟨β, hβ, fun _ _ _ _ _ => rfl⟩

theorem a3b4b_supportPairMap_comp {T T' T'' : TopCat.{0}} (a : T ⟶ T') (b : T' ⟶ T'')
    (A : Set T) (B : Set T') (S : Set T'') (ha : ∀ x, a x ∈ B → x ∈ A)
    (hb : ∀ x, b x ∈ S → x ∈ B) (h : ∀ x, (a ≫ b) x ∈ S → x ∈ A) :
    a3b4_supportPairMap (a ≫ b) A S h =
      a3b4_supportPairMap a A B ha ≫ a3b4_supportPairMap b B S hb :=
  a3b4b_pairHom_ext _ _ fun _ => rfl

theorem a3b4b_supportPairMap_congr {T T' : TopCat.{0}} (a a' : T ⟶ T') (haa : a = a')
    (A : Set T) (S : Set T') (h : ∀ x, a x ∈ S → x ∈ A) (h' : ∀ x, a' x ∈ S → x ∈ A) :
    a3b4_supportPairMap a A S h = a3b4_supportPairMap a' A S h' := by
  subst haa
  rfl

theorem a3b4b_coheight_iso {Z Z' : Scheme.{u}} (φ : Z ≅ Z') (x : Z) :
    Order.coheight (φ.hom x) ≤ Order.coheight x := by
  have hmono : StrictMono (φ.inv : Z' → Z) := by
    intro a b hab
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at hab ⊢
    refine ⟨hab.1.map φ.inv.continuous, fun h => hab.2 ?_⟩
    have := h.map φ.hom.continuous
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Iso.inv_hom_id] at this
  have := Order.coheight_le_coheight_apply_of_strictMono _ hmono (φ.hom x)
  rwa [← Scheme.Hom.comp_apply, Iso.hom_inv_id] at this

theorem a3b4b_relativeCohomologyMap_factor {T T' : TopCat.{0}} (F : T ⟶ T') (A B : Set T)
    (S : Set T') (hAB : B ⊆ A) (hB : ∀ x, F x ∈ S → x ∈ B) (h : ∀ x, F x ∈ S → x ∈ A) (n : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := T') Sᶜ) n) :
    relativeCohomologyMap ℚ n (a3b4_supportPairMap F A S h) β =
      relativeCohomologyMap ℚ n (a3b4_supportPairMap (𝟙 T) A B fun _ hx => hAB hx)
        (relativeCohomologyMap ℚ n (a3b4_supportPairMap F B S hB) β) := by
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  congr 2

end HodgeLean.Adapters
