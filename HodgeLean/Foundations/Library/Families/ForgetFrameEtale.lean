module

public import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleProofs

@[expose] public section

/-! # Étaleness of the forget-frame map from the theta-adapted locus -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

/-- **The forget-frame map from the theta-adapted locus is étale.** Let `H` be a fine moduli scheme of framed
polarised abelian schemes over `ℂ`, `ι : Hθ ⟶ H` a closed immersion whose affine points over `ptH S s X` exist exactly
when `X` is theta-adapted for `δ` and `e`, `M` a fine moduli scheme of theta-type polarised abelian schemes with level
`n ≥ 3`, and `c : Over.mk (ι ≫ πH) ⟶ Over.mk πM` a map sending the point of every theta-adapted framed object to the
point of the object with its frame forgotten. Then `c.left : Hθ ⟶ M` is étale. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against source); FLT port at 6e837e75,
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted` (statement checked against
source); Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1 (theta groups, Schrödinger
representation) (citation not checked against the text). -/
theorem forgetFrame_etale {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hιc : IsClosedImmersion ι)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) :
    Etale c.left :=
  forgetFrame_etale_aux hn δ e hH ι hιc hιθ hM c hc

end HodgeLean.Foundations.Library.Families

#print axioms HodgeLean.Foundations.Library.Families.forgetFrame_etale
