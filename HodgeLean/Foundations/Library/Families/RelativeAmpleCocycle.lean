module

public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleProofs
public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTools

@[expose] public section

/-! # The ample twist (HM-A2P-pol, step E2′)

The step from which (with `RelativeAmpleCocycleTools.lean`) step E2′ of the polarization block of the glued
family (`SatisfyingGluedFamilyAmpleCocycle.lean`) has a body:
* `exists_isFrameOn_affineCover_of_chartFrames` (body in `RelativeAmpleCocycleProofs.lean`, from the tools of
  `RelativeAmpleCocycleTwistTools.lean`): over a
  base `Z` with an ample cocycle `(V, u)`, an invertible sheaf whose pullback to every chart over `V a` has global
  frames on an affine cover of the chart (with ratios whose non-vanishing loci are the pairwise intersections) has a
  twist with finitely many global sections `s i` that are frames on affine opens `W i` covering the total space,
  with `s j = w i j • s i` on `W i` and `D(w i j) = W i ⊓ W j`;
* `exists_isFrameOn_affineCover_of_closedImmersionBySections` (body from it and
  `RelativeAmpleCocycleTools.exists_isFrameOn_affineCover_overSpec`): the same conclusion when the pullback to every
  chart embeds it by sections over `Spec Γ(Z, V a)`.
What is claimed: the two implications above. What is not claimed: any statement about the degree of the twist or
the number of sections.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle

/-- **The ample twist, chart-frame form.** Let `π : X ⟶ Z` be quasi-compact and quasi-separated, `(V, u)` an ample
cocycle on `Z` (finite affine open cover, `u a a = 1`, cocycle identity, `D(u a b) = V a ⊓ V b`), and for each `a`
let `j a : A a ⟶ X` and `f a : A a ⟶ Spec Γ(Z, V a)` present `A a` as the preimage of `V a`. If an invertible sheaf
`𝓛` on `X` pulled back to each `A a` has global sections that are frames on affine opens covering `A a`, with ratios
whose non-vanishing loci are the pairwise intersections (so the pullback is ample on `A a`, Stacks Tag 01VG),
then some sheaf `E` on `X` (a power of a twist `𝓛 ⊗ π^* 𝒪(k)` in the proof) has global sections `s i`, frames on
affine opens `W i` covering `X`, with `s j = w i j • s i` on `W i` and `D(w i j) = W i ⊓ W j`.
Source: Stacks Project, Tag 01VG (§29.38, the definition of ample before Definition 29.38.1) and Tag 01VJ
(Lemma 29.38.4 (3)⇒(1)), both checked against source; EGA II (1961), Cor. 4.6.13(ii) (a relatively ample sheaf
twisted by a power of an ample sheaf of a quasi-compact base is ample; citation not checked against the text). -/
theorem exists_isFrameOn_affineCover_of_chartFrames {X Z : Scheme.{0}} (π : X ⟶ Z)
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
      (∀ i j, X.basicOpen (w i j) = W i ⊓ W j) :=
  exists_isFrameOn_affineCover_of_chartFrames_aux π V hVaff hcov u hu1 hu2 hu3 A j f hj 𝓛 h𝓛 hframe

/-- **The ample twist.** Let `π : X ⟶ Z` be quasi-compact and quasi-separated, `(V, u)` an ample cocycle on `Z`
(finite affine open cover, `u a a = 1`, cocycle identity, `D(u a b) = V a ⊓ V b`), and for each `a` let
`j a : A a ⟶ X` and `f a : A a ⟶ Spec Γ(Z, V a)` present `A a` as the preimage of `V a`. If an invertible sheaf `𝓛`
on `X` pulled back to each `A a` embeds `A a` by sections over `Spec Γ(Z, V a)`, then some sheaf `E` on `X` (a twist
`𝓛 ⊗ π^* 𝒪(k)` in the proof) has global sections `s i`, frames on affine opens `W i` covering `X`, with
`s j = w i j • s i` on `W i` and `D(w i j) = W i ⊓ W j`. Body: the frames of the presentation on each chart
(`exists_isFrameOn_affineCover_overSpec`) and the chart-frame form `exists_isFrameOn_affineCover_of_chartFrames`.
Source: EGA II (1961), Cor. 4.6.13(ii) and Thm. 4.5.2(a)⇒(a') (citation not checked against the text); the NYLL
port's `Scheme.Modules.ProjPresentation` (checked against source). -/
theorem exists_isFrameOn_affineCover_of_closedImmersionBySections {X Z : Scheme.{0}} (π : X ⟶ Z)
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
    (hample : ∀ a, Scheme.Modules.ClosedImmersionBySections ((Scheme.Modules.pullback (j a)).obj 𝓛) (f a)) :
    ∃ (E : X.Modules) (q : ℕ) (W : Fin q → X.Opens) (_ : ∀ i, IsAffineOpen (W i)) (_ : (⨆ i, W i) = ⊤)
      (s : Fin q → Γ(E, ⊤)) (w : ∀ i : Fin q, Fin q → Γ(X, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i j, E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s j) =
        w i j • E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) ∧
      (∀ i j, X.basicOpen (w i j) = W i ⊓ W j) :=
  exists_isFrameOn_affineCover_of_chartFrames π V hVaff hcov u hu1 hu2 hu3 A j f hj 𝓛 h𝓛
    fun a => exists_isFrameOn_affineCover_overSpec (f a) (hample a)

end HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle
