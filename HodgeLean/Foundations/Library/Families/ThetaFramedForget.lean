module

public import HodgeLean.Foundations.Library.Families.ThetaFramedForgetProofs

/-! # HM-A2c-2: the forget-frame classifying map from the theta-adapted locus to a theta-type moduli

`forgetFrame_classifyingMap`: let `H` be a fine moduli of framed polarised abelian schemes (FLT
`FramedPolarisedAbelianScheme.IsFineModuli`), let `ι : Hθ ⟶ H` be a morphism whose points classify theta-adapted
framed objects, and let `M` be a fine moduli of theta-type polarised abelian schemes (FLT
`PolarisedAbelianScheme.Satisfying.IsFineModuli` with `ThetaTypeLocally δ`). Then there is a morphism `c : Hθ ⟶ M`
over the base that sends the point of a theta-adapted framed object `X` to the point of `X` with its frame
forgotten.

Scope. Claimed: the existence of `c` with the point identity, for the data above. The body
(`forgetFrame_classifyingMap_aux`) uses FLT layers 47 and 46 and FLT's gluing of natural
affine points (`Scheme.existsUnique_hom_over_of_forall_schemeHomOver`). Not claimed here: the iso `c^*𝒜 ≅ A_θ` of
families over the cover. Its point form is `forgetFrame_baseChange_fibre` (`ThetaFramedForgetFibre.lean`). A global
form against unit A2-2's `ThetaFramedCarrierBase` needs the carrier built from FLT's `Hθ`. The
data `H, Hθ, ι, M` are hypotheses; FLT layers 50 and 52 supply them together
(`ThetaFramedForgetModuliChecks.forgetFrame_classifyingMap_at_flt_moduli`).
This statement uses only main's ported FLT definitions. It asks only the forward half of
FLT's `exists_isClosedImmersion_iff_isThetaAdapted` (`hι`) and a theta-type proof `hQ` per object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

/-- **The forget-frame classifying map (HM-A2c-2).** A morphism `c : Hθ ⟶ M` over the base such that, for every
theta-adapted framed object `X` over `S` with point `y` of `Hθ` over its framed point, `y ≫ c` is the theta-type
point of `X` with its frame forgotten.
Source: G34 v1.5 §2.1 (subsec:moduli l.150, `weil-qsqrt3-v1.5.tex`: ℳ = Γ(ℓ)\ℋₙ with
its universal family; checked against source); FLT port at 6e837e75,
`AlgebraicGeometry.FramedPolarisedAbelianScheme.IsFineModuli`,
`AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.IsFineModuli`,
`AlgebraicGeometry.FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted` (layer 47) and
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isPullback_type0` (layer 46) (statements checked against
source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §7.1 (citation not checked against the text). -/
theorem forgetFrame_classifyingMap {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {𝒪 : Type} [CommRing 𝒪] (ζ : 𝒪) (hζ : ζ ^ (N + 1) = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of 𝒪)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (hι : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S) (y : Spec (CommRingCat.of S) ⟶ Hθ),
      y ≫ ι = (ptH S s X).1 → X.IsThetaAdapted δ e)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    ∃ c : Hθ ⟶ M, c ≫ πM = ι ≫ πH ∧
      ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
        (X : FramedPolarisedAbelianScheme g N n S)
        (hQ : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
        (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
          y ≫ c = (pt S s ⟨X.toPolarisedAbelianScheme, hQ⟩).1 :=
  forgetFrame_classifyingMap_aux δ hδd e ζ hζ hζu hH ι hι hM

/-- The forget-frame map lies over the base. -/
example {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {𝒪 : Type} [CommRing 𝒪] (ζ : 𝒪) (hζ : ζ ^ (N + 1) = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of 𝒪)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (hι : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S) (y : Spec (CommRingCat.of S) ⟶ Hθ),
      y ≫ ι = (ptH S s X).1 → X.IsThetaAdapted δ e)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    ∃ c : Hθ ⟶ M, c ≫ πM = ι ≫ πH :=
  (forgetFrame_classifyingMap δ hδd e ζ hζ hζu hH ι hι hM).imp fun _ h ↦ h.1

end HodgeLean.Foundations.Library.Families
