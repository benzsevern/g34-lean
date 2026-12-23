module

public import HodgeLean.Foundations.Library.BaseChange.LocalizationQuasicoherentGlobal
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public section

/-! # Localization of sections under affine pushforward -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme.Modules

/-- The existing section localization clauses pass through affine
pushforward with its actual restriction and scalar maps.
Source: Hartshorne, Algebraic Geometry, II.5.8(c). -/
theorem basicOpenLocalization_affinePushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent]
    (U : Y.affineOpens) (a : Γ(Y, U.1)) :
    BasicOpenLocalization ((pushforward f).obj M) U.1 a := by
  have h := basicOpenLocalization_of_isQuasicoherent M
    ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩ (f.app U.1 a)
  unfold BasicOpenLocalization at h ⊢
  have ht (V : X.Opens) (hle : V ≤ f ⁻¹ᵁ U.1)
      (he : X.basicOpen (f.app U.1 a) = V) :
      (∀ x : Γ(M, V), ∃ (n : ℕ) (y : Γ(M, f ⁻¹ᵁ U.1)),
        M.presheaf.map (homOfLE hle).op y =
          X.presheaf.map (homOfLE hle).op ((f.app U.1 a) ^ n) • x) ∧
      (∀ y : Γ(M, f ⁻¹ᵁ U.1), M.presheaf.map (homOfLE hle).op y = 0 →
        ∃ n : ℕ, (f.app U.1 a) ^ n • y = 0) := by
    subst V
    exact h
  have h' := ht (f ⁻¹ᵁ Y.basicOpen a)
    ((TopologicalSpace.Opens.map f.base).map (homOfLE (Y.basicOpen_le a))).le
    (Scheme.preimage_basicOpen f a).symm
  have hnat (n : ℕ) :
      X.presheaf.map ((TopologicalSpace.Opens.map f.base).map
          (homOfLE (Y.basicOpen_le a))).op ((f.app U.1 a) ^ n) =
        f.app (Y.basicOpen a)
          (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op (a ^ n)) := by
    rw [← map_pow]
    exact congrArg (fun k : Γ(Y, U.1) ⟶ Γ(X, f ⁻¹ᵁ Y.basicOpen a) => k (a ^ n))
      (f.naturality (homOfLE (Y.basicOpen_le a)).op).symm
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := h'.1 (show Γ(M, f ⁻¹ᵁ Y.basicOpen a) from x)
    refine ⟨n, y, ?_⟩
    change M.presheaf.map _ y =
      f.app (Y.basicOpen a) (Y.presheaf.map _ (a ^ n)) •
        (show Γ(M, f ⁻¹ᵁ Y.basicOpen a) from x)
    rw [← hnat]
    exact hy
  · intro y hy
    obtain ⟨n, hn⟩ := h'.2 (show Γ(M, f ⁻¹ᵁ U.1) from y) hy
    refine ⟨n, ?_⟩
    change f.app U.1 (a ^ n) • (show Γ(M, f ⁻¹ᵁ U.1) from y) = 0
    rw [map_pow]
    exact hn

/-- Pushforward along an affine morphism preserves quasicoherence.
Source: Hartshorne, Algebraic Geometry, II.5.8(c). -/
theorem isQuasicoherent_affinePushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent] :
    ((pushforward f).obj M).IsQuasicoherent := by
  apply isQuasicoherent_of_basicOpenLocalization
  exact basicOpenLocalization_affinePushforward f M

#print axioms basicOpenLocalization_affinePushforward
#print axioms isQuasicoherent_affinePushforward
end AlgebraicGeometry.Scheme.Modules
