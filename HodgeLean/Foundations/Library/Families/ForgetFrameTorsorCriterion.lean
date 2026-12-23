module

public import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleDefs
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Cover.Open

/-! # A2-W unit U5 (S2): the torsor criterion on affine points (body)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150, lem:locus l.354-360.

- `sigmaι_comp_eq_of_free` (generic): if maps `a γ : X ⟶ X` act freely on points over nonzero rings, then two
  coprojections `ι γ, ι γ' : X ⟶ ∐_Γ X` agree after any `z : Z ⟶ X` with `z ≫ a γ = z ≫ a γ'`: either `γ = γ'`, or
  `Z` has no point (a point gives a map from the spectrum of its residue field), so `Z` is initial.
- `isIso_sigmaDesc_of_free_of_locallyTransitive_of_cover`: `isIso_sigmaDesc_of_free_of_locallyTransitive_target`.
  Over each affine chart `Spec R ⟶ X ×_Y X` the two projections are a pair of points with the same image in `Y`;
  local transitivity gives `r : Fin m → R` spanning `R` and `γ_j` with `(fst = snd ≫ a γ_j)` on `Spec R_{r_j}`. These
  charts form an open cover `𝒱` of `X ×_Y X` (`Cover.bind` of the affine cover with
  `affineOpenCoverOfSpanRangeEqTop`), and on the chart `k` the map `snd ≫ ι γ_k` lifts the chart through
  `∐_Γ X ⟶ X ×_Y X`. The lifts agree on overlaps by `sigmaι_comp_eq_of_free`, so they glue
  (`Scheme.Cover.glueMorphisms`) to `ψ : X ×_Y X ⟶ ∐_Γ X`; `ψ` is inverse to the map of the statement on the cover
  (`Scheme.Cover.hom_ext`) and on each copy of `X` (`Sigma.hom_ext`, the cover pulled back along `(a γ, 𝟙)`).

Claimed: `isIso_sigmaDesc_of_free_of_locallyTransitive_target` with no proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

universe u

/-- **Free maps separate the coprojections.** If the maps `a γ : X ⟶ X` act freely on points over nonzero rings and
`z : Z ⟶ X` satisfies `z ≫ a γ = z ≫ a γ'`, then `z ≫ ι γ = z ≫ ι γ'` in `∐_Γ X`: for `γ ≠ γ'` the scheme `Z` has
no point, since a point `p` gives `Spec κ(p) ⟶ Z ⟶ X` over the nonzero ring `κ(p)`, where freeness forces `γ = γ'`.
Source: Mathlib `AlgebraicGeometry.Scheme.fromSpecResidueField` and `AlgebraicGeometry.isInitialOfIsEmpty`;
Görtz–Wedhorn, *Algebraic Geometry I* (2010), §4.1 (schemes as functors; citation not checked against the text). -/
theorem sigmaι_comp_eq_of_free {X : Scheme.{u}} {Γ : Type u} (a : Γ → (X ⟶ X))
    (hfree : ∀ (T : Type u) [CommRing T] [Nontrivial T] (x : Spec (CommRingCat.of T) ⟶ X) (γ γ' : Γ),
      x ≫ a γ = x ≫ a γ' → γ = γ')
    {Z : Scheme.{u}} (z : Z ⟶ X) (γ γ' : Γ) (h : z ≫ a γ = z ≫ a γ') :
    z ≫ Sigma.ι (fun _ : Γ ↦ X) γ = z ≫ Sigma.ι (fun _ : Γ ↦ X) γ' := by
  by_cases hγ : γ = γ'
  · rw [hγ]
  · have : IsEmpty Z := ⟨fun p ↦ hγ (hfree (Z.residueField p) (Z.fromSpecResidueField p ≫ z) γ γ'
      ((Category.assoc _ _ _).trans ((whisker_eq (Z.fromSpecResidueField p) h).trans
        (Category.assoc _ _ _).symm)))⟩
    exact isInitialOfIsEmpty.hom_ext _ _

/-- **Torsor criterion on affine points.** Maps `a γ : X ⟶ X` over `Y`, free on points over nonzero rings and
Zariski-locally transitive on pairs of points with the same image in `Y`, give the isomorphism `∐_Γ X ⟶ X ×_Y X`,
`(a γ, 𝟙)` on the `γ`-th copy: local lifts `snd ≫ ι γ_k` on a cover of `X ×_Y X` by spectra of localizations glue to
an inverse.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.glueMorphisms`, `AlgebraicGeometry.Scheme.Cover.hom_ext` and
`AlgebraicGeometry.Scheme.affineOpenCoverOfSpanRangeEqTop`; Görtz–Wedhorn, *Algebraic Geometry I* (2010), §4.1
(schemes as functors; citation not checked against the text). -/
theorem isIso_sigmaDesc_of_free_of_locallyTransitive_of_cover :
    isIso_sigmaDesc_of_free_of_locallyTransitive_target.{u} := by
  intro X Y f Γ a ha hfree htrans
  -- local lifts agree where two of them are defined
  have hglue : ∀ {Z : Scheme.{u}} (w : Z ⟶ pullback f f) (γ γ' : Γ),
      w ≫ pullback.snd f f ≫ a γ = w ≫ pullback.fst f f → w ≫ pullback.snd f f ≫ a γ' = w ≫ pullback.fst f f →
      w ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) γ = w ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) γ' := by
    intro Z w γ γ' h h'
    have := sigmaι_comp_eq_of_free a hfree (w ≫ pullback.snd f f) γ γ' (by simp only [Category.assoc, h, h'])
    simpa only [Category.assoc] using this
  -- local transitivity on the affine charts of `X ×_Y X`
  have hloc : ∀ i : (pullback f f).affineOpenCover.I₀, ∃ (m : ℕ) (r : Fin m → (pullback f f).affineOpenCover.X i),
      Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ γ : Γ,
        (Spec.map (CommRingCat.ofHom (algebraMap ((pullback f f).affineOpenCover.X i) (Localization.Away (r j)))) ≫
            (pullback f f).affineOpenCover.f i) ≫ pullback.snd f f ≫ a γ =
          (Spec.map (CommRingCat.ofHom (algebraMap ((pullback f f).affineOpenCover.X i) (Localization.Away (r j)))) ≫
            (pullback f f).affineOpenCover.f i) ≫ pullback.fst f f := by
    intro i
    obtain ⟨m, r, hr, hj⟩ := htrans ((pullback f f).affineOpenCover.X i)
      ((pullback f f).affineOpenCover.f i ≫ pullback.fst f f) ((pullback f f).affineOpenCover.f i ≫ pullback.snd f f)
      ((Category.assoc _ _ _).trans ((whisker_eq ((pullback f f).affineOpenCover.f i) pullback.condition).trans
        (Category.assoc _ _ _).symm))
    refine ⟨m, r, hr, fun j ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hj j
    exact ⟨γ, (Category.assoc _ _ _).trans ((whisker_eq _ (Category.assoc _ _ _).symm).trans
      (hγ.trans (Category.assoc _ _ _).symm))⟩
  choose m r hr γ hγ using hloc
  -- the cover of `X ×_Y X` by the localized charts
  let 𝒱 : (pullback f f).OpenCover := (pullback f f).affineOpenCover.openCover.bind fun i ↦
    (Scheme.affineOpenCoverOfSpanRangeEqTop (r i) (hr i)).openCover
  have hk : ∀ k : 𝒱.I₀, 𝒱.f k ≫ pullback.snd f f ≫ a (γ k.1 k.2) = 𝒱.f k ≫ pullback.fst f f := by
    rintro ⟨i, j⟩
    exact hγ i j
  have hψ : ∀ k k' : 𝒱.I₀, pullback.fst (𝒱.f k) (𝒱.f k') ≫
      (𝒱.f k ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k.1 k.2)) =
      pullback.snd (𝒱.f k) (𝒱.f k') ≫ (𝒱.f k' ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k'.1 k'.2)) := by
    intro k k'
    have hw : pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k = pullback.snd (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k' :=
      pullback.condition
    have h1 : (pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k) ≫ pullback.snd f f ≫ a (γ k.1 k.2) =
        (pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k) ≫ pullback.fst f f := by
      simp only [Category.assoc, hk k]
    have h2 : (pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k) ≫ pullback.snd f f ≫ a (γ k'.1 k'.2) =
        (pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k) ≫ pullback.fst f f := by
      rw [hw]
      simp only [Category.assoc, hk k']
    calc pullback.fst (𝒱.f k) (𝒱.f k') ≫ (𝒱.f k ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k.1 k.2))
        = (pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k) ≫ pullback.snd f f ≫
            Sigma.ι (fun _ : Γ ↦ X) (γ k.1 k.2) := (Category.assoc _ _ _).symm
      _ = (pullback.fst (𝒱.f k) (𝒱.f k') ≫ 𝒱.f k) ≫ pullback.snd f f ≫
            Sigma.ι (fun _ : Γ ↦ X) (γ k'.1 k'.2) := hglue _ _ _ h1 h2
      _ = pullback.snd (𝒱.f k) (𝒱.f k') ≫
            (𝒱.f k' ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k'.1 k'.2)) := by
          rw [hw, Category.assoc]
  -- the glued inverse
  let ψ : pullback f f ⟶ ∐ fun _ : Γ ↦ X := Scheme.Cover.glueMorphisms 𝒱
    (fun k ↦ 𝒱.f k ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k.1 k.2)) hψ
  have hψk : ∀ k : 𝒱.I₀, 𝒱.f k ≫ ψ = 𝒱.f k ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k.1 k.2) :=
    fun k ↦ Scheme.Cover.ι_glueMorphisms 𝒱 _ hψ k
  have hL : ∀ {Z : Scheme.{u}} (g : Z ⟶ pullback f f) (δ : Γ),
      g ≫ pullback.snd f f ≫ a δ = g ≫ pullback.fst f f →
      g ≫ ψ = g ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) δ := by
    intro Z g δ hg
    refine Scheme.Cover.hom_ext (𝒱.pullback₁ g) _ _ fun k ↦ ?_
    change pullback.fst g (𝒱.f k) ≫ g ≫ ψ =
      pullback.fst g (𝒱.f k) ≫ g ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) δ
    have hw : pullback.fst g (𝒱.f k) ≫ g = pullback.snd g (𝒱.f k) ≫ 𝒱.f k := pullback.condition
    have h1 : (pullback.fst g (𝒱.f k) ≫ g) ≫ pullback.snd f f ≫ a (γ k.1 k.2) =
        (pullback.fst g (𝒱.f k) ≫ g) ≫ pullback.fst f f := by
      rw [hw]
      simp only [Category.assoc, hk k]
    have h2 : (pullback.fst g (𝒱.f k) ≫ g) ≫ pullback.snd f f ≫ a δ =
        (pullback.fst g (𝒱.f k) ≫ g) ≫ pullback.fst f f := by
      simp only [Category.assoc, hg]
    have h3 : (pullback.fst g (𝒱.f k) ≫ g) ≫ ψ =
        (pullback.fst g (𝒱.f k) ≫ g) ≫ pullback.snd f f ≫ Sigma.ι (fun _ : Γ ↦ X) (γ k.1 k.2) := by
      rw [hw]
      simp only [Category.assoc, hψk k]
    simpa only [Category.assoc] using h3.trans (hglue _ _ _ h1 h2)
  have hψφ : ψ ≫ Sigma.desc (fun δ ↦ pullback.lift (a δ) (𝟙 X) (ha δ)) = 𝟙 (pullback f f) := by
    refine Scheme.Cover.hom_ext 𝒱 _ _ fun k ↦ ?_
    rw [← Category.assoc, hψk k, Category.comp_id]
    simp only [Category.assoc, Sigma.ι_comp_desc]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst]
      exact hk k
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  refine ⟨⟨ψ, ?_, hψφ⟩⟩
  refine Sigma.hom_ext _ _ fun δ ↦ ?_
  simp only [Sigma.ι_comp_desc_assoc, Category.comp_id]
  rw [hL _ δ (by simp only [pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]),
    pullback.lift_snd_assoc, Category.id_comp]

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
