module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.Frames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTwistTools

@[expose] public section

/-! # The ample twist (HM-A2P-pol, step E2′): body

Body of the step of `RelativeAmpleCocycle.lean`, from which (with the tools of
`RelativeAmpleCocycleTools.lean`) the body of step E2′ (`exists_affineCover_cocycle_glued_of_locIsoOnBase_aux`) is
built. The body assembles the tools of `RelativeAmpleCocycleTwistTools.lean`: the charts are open immersions onto the
`π⁻¹ V a`, their frames move to `X`, the cocycle `π^* u` twists them into frames on all of `X`
(`exists_ampleCocycle_of_isFrameOn_of_cocycle`), and the resulting ample cocycle is the transition data of a glued
module (`exists_isFrameOn_of_ampleCocycle`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle

/-- Proof of `RelativeAmpleCocycle.exists_isFrameOn_affineCover_of_chartFrames`. Source: Stacks Project, Tag
01VG (§29.38, the definition of ample before Definition 29.38.1) and Tag 01VJ (Lemma 29.38.4 (3)⇒(1)), both
checked against source; EGA II (1961), Cor. 4.6.13(ii) (a relatively ample sheaf twisted by a power of an
ample sheaf of a quasi-compact base is ample; citation not checked against the text). -/
theorem exists_isFrameOn_affineCover_of_chartFrames_aux {X Z : Scheme.{0}} (π : X ⟶ Z)
    [QuasiCompact π] [QuasiSeparated π]
    {r : ℕ} (V : Fin r → Z.Opens) (hVaff : ∀ a, IsAffineOpen (V a)) (hcov : (⨆ a, V a) = ⊤)
    (u : ∀ a : Fin r, Fin r → Γ(Z, V a)) (hu1 : ∀ a, u a a = 1)
    (hu2 : ∀ a b c : Fin r,
      Z.presheaf.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (u a c) =
        Z.presheaf.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (u a b) *
          Z.presheaf.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op (u b c))
    (hu3 : ∀ a b : Fin r, Z.basicOpen (u a b) = V a ⊓ V b)
    (A : Fin r → Scheme.{0}) (j : ∀ a, A a ⟶ X) (f : ∀ a, A a ⟶ Spec (CommRingCat.of Γ(Z, V a)))
    (hj : ∀ a, IsPullback (f a ≫ (hVaff a).isoSpec.inv) (j a) (V a).ι π)
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hframe : ∀ a, ∃ (q : ℕ) (W : Fin q → (A a).Opens) (_ : ∀ i, IsAffineOpen (W i)) (_ : (⨆ i, W i) = ⊤)
      (s : Fin q → Γ((Scheme.Modules.pullback (j a)).obj 𝓛, ⊤)) (w : ∀ i : Fin q, Fin q → Γ(A a, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i k, ((Scheme.Modules.pullback (j a)).obj 𝓛).presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s k) =
        w i k • ((Scheme.Modules.pullback (j a)).obj 𝓛).presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) ∧
      (∀ i k, (A a).basicOpen (w i k) = W i ⊓ W k)) :
    ∃ (E : X.Modules) (q : ℕ) (W : Fin q → X.Opens) (_ : ∀ i, IsAffineOpen (W i)) (_ : (⨆ i, W i) = ⊤)
      (s : Fin q → Γ(E, ⊤)) (w : ∀ i : Fin q, Fin q → Γ(X, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i j, E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s j) =
        w i j • E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) ∧
      (∀ i j, X.basicOpen (w i j) = W i ⊓ W j) := by
  classical
  have : ∀ a, IsOpenImmersion (j a) := fun a => isOpenImmersion_of_isPullback_opens_ι (hj a)
  obtain ⟨hv1, hv2, hv3⟩ :=
    Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf π V u hu1 hu2 hu3
  have hcharts : ∀ a, ∃ (q : ℕ) (W : Fin q → X.Opens) (hWF : ∀ i, W i ≤ π ⁻¹ᵁ V a)
      (_ : ∀ i, IsAffineOpen (W i)) (_ : (⨆ i, W i) = π ⁻¹ᵁ V a) (s : Fin q → Γ(𝓛, π ⁻¹ᵁ V a))
      (w : ∀ i : Fin q, Fin q → Γ(X, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i k, 𝓛.presheaf.map (homOfLE (hWF i)).op (s k) = w i k • 𝓛.presheaf.map (homOfLE (hWF i)).op (s i)) ∧
      (∀ i k, X.basicOpen (w i k) = W i ⊓ W k) :=
    fun a => exists_isFrameOn_cover_of_chartFrames (j a) 𝓛 (π ⁻¹ᵁ V a)
      (image_top_eq_preimage_of_isPullback_opens_ι (hj a)) (hframe a)
  choose q W hWF hWaff hWcov s w hs hsw hw3 using hcharts
  have : 𝓛.IsQuasicoherent := isQuasicoherent_of_isInvertible h𝓛
  obtain ⟨n, W', hW'aff, hW'cov, w', hw'1, hw'2, hw'3⟩ :=
    exists_ampleCocycle_of_isFrameOn_of_cocycle 𝓛 (fun a => π ⁻¹ᵁ V a)
      (fun a => π.isCompact_preimage (hVaff a).isCompact)
      (fun a => π.isQuasiSeparated_preimage (hVaff a).isQuasiSeparated)
      (π.iSup_preimage_eq_top hcov) (fun a b => π.app (V a) (u a b)) hv1 hv2 hv3
      q W hWF hWaff hWcov s w hs hsw hw3
  obtain ⟨E, t, ht, htw⟩ := exists_isFrameOn_of_ampleCocycle W' hW'aff hW'cov w' hw'1 hw'2 hw'3
  exact ⟨E, n, W', hW'aff, hW'cov, t, w', ht, htw, hw'3⟩

end HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle
