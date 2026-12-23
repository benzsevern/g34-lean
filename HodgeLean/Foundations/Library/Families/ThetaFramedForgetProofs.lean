module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_existsUnique_hom_over_of_forall_schemeHomOver

/-! # HM-A2c-2 (forget the frame): proof

Body of `forgetFrame_classifyingMap` (`ThetaFramedForget.lean`). Route: on an affine point `x` of `Hθ` over
`Spec T`, `hH.pt_surjective` gives a framed object `X` with framed point `x ≫ ι`; `hι` makes it theta-adapted and
FLT P3 layer 47 (`FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted`) makes it theta-type, so `x`
goes to the theta-type point of `X` with its frame forgotten. This is independent of the choice of `X`
(`hH.pt_injective`, then `hM.pt_iso`: a framed isomorphism contains an unframed one), and natural in `T` (FLT P3
layer 46 `FramedPolarisedAbelianScheme.exists_isPullback_type0` gives a framed pullback; `hH.pt_pullback` and
`hM.pt_pullback`, since a framed pullback contains an unframed one). The FLT gluing theorem
`Scheme.existsUnique_hom_over_of_forall_schemeHomOver` turns these natural affine points into `c : Hθ ⟶ M` over the
base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

theorem forgetFrame_classifyingMap_aux {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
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
          y ≫ c = (pt S s ⟨X.toPolarisedAbelianScheme, hQ⟩).1 := by
  -- A framed object classified by each affine point of `Hθ`.
  have hpt : ∀ (T : Type) [CommRing T] (φ : 𝒪 →+* T)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πH)),
      ∃ X : FramedPolarisedAbelianScheme g N n T,
        (ptH T (Spec.map (CommRingCat.ofHom φ)) X).1 = x.1 ≫ ι := by
    intro T _ φ x
    obtain ⟨X, hX⟩ := hH.pt_surjective T (Spec.map (CommRingCat.ofHom φ))
      ⟨x.1 ≫ ι, by rw [Category.assoc]; exact x.2⟩
    exact ⟨X, congrArg Subtype.val hX⟩
  choose Xof hXof using hpt
  -- It is theta-type (`hι`, then FLT layer 47).
  have hθ : ∀ (T : Type) [CommRing T] (φ : 𝒪 →+* T)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πH)),
      PolarisedAbelianScheme.ThetaTypeLocally δ T (Xof T φ x).toPolarisedAbelianScheme := by
    intro T _ φ x
    exact FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e 𝒪 ζ hζ hζu T
      (Spec.map (CommRingCat.ofHom φ)) (Xof T φ x)
      (hι T (Spec.map (CommRingCat.ofHom φ)) (Xof T φ x) x.1 (hXof T φ x).symm)
  -- The theta-type point of that object with its frame forgotten.
  let E : ∀ (T : Type) [CommRing T] (φ : 𝒪 →+* T),
      SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πH) →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πM :=
    fun (T : Type) [CommRing T] (φ : 𝒪 →+* T) x ↦
      pt T (Spec.map (CommRingCat.ofHom φ)) ⟨(Xof T φ x).toPolarisedAbelianScheme, hθ T φ x⟩
  -- Independence of the chosen framed object.
  have hE : ∀ (T : Type) [CommRing T] (φ : 𝒪 →+* T)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πH))
      (X : FramedPolarisedAbelianScheme g N n T)
      (hQ : PolarisedAbelianScheme.ThetaTypeLocally δ T X.toPolarisedAbelianScheme),
      x.1 ≫ ι = (ptH T (Spec.map (CommRingCat.ofHom φ)) X).1 →
        (E T φ x).1 = (pt T (Spec.map (CommRingCat.ofHom φ)) ⟨X.toPolarisedAbelianScheme, hQ⟩).1 := by
    intro T _ φ x X hQ hx
    have h1 : ptH T (Spec.map (CommRingCat.ofHom φ)) (Xof T φ x) =
        ptH T (Spec.map (CommRingCat.ofHom φ)) X :=
      Subtype.ext ((hXof T φ x).trans hx)
    obtain ⟨i, hi, -, hmul, hP, hpol⟩ := hH.pt_injective T _ _ _ h1
    exact congrArg Subtype.val (hM.pt_iso T (Spec.map (CommRingCat.ofHom φ))
      ⟨(Xof T φ x).toPolarisedAbelianScheme, hθ T φ x⟩ ⟨X.toPolarisedAbelianScheme, hQ⟩
      ⟨i, hi, hmul, hP, hpol⟩)
  -- Naturality in the affine test scheme (FLT layer 46).
  have hnat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (φ : 𝒪 →+* T) (ψ : T →+* T')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πH)),
      (E T' (ψ.comp φ) ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by
          rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ (E T φ x).1 := by
    intro T T' _ _ φ ψ x
    have hs : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    obtain ⟨X', hX'⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 ψ (Xof T φ x)
    have hpb : (ptH T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) X').1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ (ptH T (Spec.map (CommRingCat.ofHom φ)) (Xof T φ x)).1 :=
      hH.pt_pullback T T' ψ _ _ hs (Xof T φ x) X' hX'
    have hy : (Spec.map (CommRingCat.ofHom ψ) ≫ x.1) ≫ ι =
        (ptH T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) X').1 := by
      rw [hpb, hXof T φ x, Category.assoc]
    have hQ' : PolarisedAbelianScheme.ThetaTypeLocally δ T' X'.toPolarisedAbelianScheme :=
      FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e 𝒪 ζ hζ hζu T'
        (Spec.map (CommRingCat.ofHom (ψ.comp φ))) X'
        (hι T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) X' _ hy)
    have hpb' : PolarisedAbelianScheme.Satisfying.IsPullback ψ
        (⟨(Xof T φ x).toPolarisedAbelianScheme, hθ T φ x⟩ :
          PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) T)
        ⟨X'.toPolarisedAbelianScheme, hQ'⟩ := by
      obtain ⟨gA, hg, hmul, hP, hpol, -⟩ := hX'
      exact ⟨gA, hg, hmul, hP, hpol⟩
    refine (hE T' (ψ.comp φ) _ X' hQ' hy).trans ?_
    exact hM.pt_pullback T T' ψ _ _ hs _ _ hpb'
  obtain ⟨c, hc, hcpt, -⟩ :=
    AlgebraicGeometry.Scheme.existsUnique_hom_over_of_forall_schemeHomOver (ι ≫ πH) πM E hnat
  refine ⟨c, hc, ?_⟩
  intro S _ s X hQ y hy
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  have hx : y ≫ ι ≫ πH = Spec.map (CommRingCat.ofHom φ.hom) := by
    rw [← Category.assoc, hy]
    exact (ptH S _ X).2
  exact (hcpt S φ.hom ⟨y, hx⟩).trans (hE S φ.hom ⟨y, hx⟩ X hQ hy)

end HodgeLean.Foundations.Library.Families
