module

public import HodgeLean.Adapters.NormalConeB3ImageCycle
public import HodgeLean.Adapters.NormalConeB3ChiLocal

@[expose] public section

/-! # Diagonal cone coefficient: the zero fibre over a point of an affine chart

The cone chart of the zero fibre of a family over an affine open `U` lies over `U` through the
structure map `R → gr_{I(U)} R`, so the zero fibre over the point of a prime `𝔭` of `R` is the set
of primes of the cone over `𝔭`. A point of `Spec R` lies in the support of an ideal sheaf exactly
when the prime contains the ideal over `U`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

/-- A point of an affine open lies in the support of an ideal sheaf exactly when its prime
contains the ideal over the open.
Source: Mathlib, `Scheme.IdealSheafData.mem_support_iff_of_mem` and
`IsAffineOpen.fromSpec_preimage_basicOpen`. -/
theorem a3b3_fromSpec_mem_support {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.Opens)
    (hU : IsAffineOpen U) (P : Spec Γ(X, U)) :
    hU.fromSpec P ∈ J.support ↔ J.ideal ⟨U, hU⟩ ≤ P.asIdeal := by
  have hmem : hU.fromSpec P ∈ U := hU.range_fromSpec.subset (Set.mem_range_self P)
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hmem, Scheme.mem_zeroLocus_iff]
  refine ⟨fun h f hf => ?_, fun h f hf hbo => ?_⟩
  · by_contra hfP
    refine h f hf ?_
    change P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f
    rw [IsAffineOpen.fromSpec_preimage_basicOpen]
    exact hfP
  · have h1 : P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := hbo
    rw [IsAffineOpen.fromSpec_preimage_basicOpen] at h1
    exact h1 (h hf)

/-- The image cycle of a closed immersion at the image of a generic point in an affine chart
`O ≅ Spec R` is the length of `R` localized at the prime of the point.
Source: theorems `a3b3_imageCycle_apply` and `a3b3_length_stalk_of_iso`. -/
theorem a3b3_imageCycle_chart {Z N : Scheme.{u}} (g : Z ⟶ N) [IsClosedImmersion g]
    (hN : IsNoetherian N) (O : Z.Opens) {R : CommRingCat.{u}} (c : O.toScheme ≅ Spec R)
    (Q : Spec R) (hgen : closure ({(O.ι (c.inv Q))} : Set Z) ∈ irreducibleComponents Z) :
    a3b3_imageCycle g hN (g (O.ι (c.inv Q))) =
      ((Module.length (Localization.AtPrime (show PrimeSpectrum R from Q).asIdeal)
        (Localization.AtPrime (show PrimeSpectrum R from Q).asIdeal)).toNat : ℚ) := by
  rw [a3b3_imageCycle_apply g hN _ hgen]
  have hl := a3b3_length_stalk_of_iso O c (c.inv Q)
  have hy : c.hom (c.inv Q) = Q := by
    change (c.inv ≫ c.hom) Q = Q
    rw [Iso.inv_hom_id]
    rfl
  rw [hy] at hl
  exact congrArg (fun n : ℕ∞ => ((n.toNat : ℕ) : ℚ)) hl

section chart
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} (D : A3b2Deformation k X p I)

/-- The cone chart of the zero fibre lies over the affine open through `R → gr_{I(U)} R`.
Source: Fulton, *Intersection Theory*, second edition, §5.1; the chart fields of
`A3b2Deformation` and theorem `a3b3_coneChart_spec`. -/
theorem a3b3_coneChart_proj (U : X.affineOpens) :
    (a3b3_coneChart D U).inv ≫ (a3b3_zeroOpen D U).ι ≫ pullback.fst D.toLine (a3b2_point k 0) ≫
        D.toX =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U)))) ≫
        U.2.fromSpec := by
  have h1 : (a3b3_zeroOpen D U).ι ≫ pullback.fst D.toLine (a3b2_point k 0) =
      a3b2_zeroFibreRestrict D U ≫ (D.toX ⁻¹ᵁ U.1).ι := (morphismRestrict_ι _ _).symm
  have h2 : (D.toX ⁻¹ᵁ U.1).ι ≫ D.toX = (D.toX ∣_ U.1) ≫ U.1.ι := (morphismRestrict_ι _ _).symm
  have h3 : D.toX ∣_ U.1 = (D.chart U).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U)))) ≫
        U.2.isoSpec.inv := by
    rw [← Category.assoc, D.chart_toX U, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h4 : (a3b3_coneChart D U).inv ≫ a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom =
      Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) := by
    rw [← a3b3_coneChart_spec, Iso.inv_hom_id_assoc]
  have h5 : Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U)))) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U)))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun r => a3b3_coneQuotient_algebraMap _ r
  rw [reassoc_of% h1, h2, h3]
  simp only [Category.assoc]
  rw [reassoc_of% h4, reassoc_of% h5]
  rfl

/-- The point of the zero fibre at a prime of the cone chart lies over the point of the
contracted prime.
Source: theorem `a3b3_coneChart_proj`. -/
theorem a3b3_coneChart_proj_apply (U : X.affineOpens)
    (P : Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U)))) :
    D.toX ((pullback.fst D.toLine (a3b2_point k 0)) ((a3b3_zeroOpen D U).ι
      ((a3b3_coneChart D U).inv P))) =
      U.2.fromSpec (PrimeSpectrum.comap
        (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U))) P) := by
  have := congrArg (fun g => g.base P) (a3b3_coneChart_proj D U)
  exact this

/-- In the cone chart over `U`, the point of an isomorphism `e` out of the zero fibre that is the
generic point `ξ` of the fibre over `x₀ = 𝔭` is the image of the least prime `P₀` of the cone
over `𝔭`.
Source: Mathlib, `PrimeSpectrum.le_iff_specializes` and `Specializes.antisymm`; theorem
`a3b3_coneChart_proj_apply`. -/
theorem a3b3_coneChart_eq_generic (U : X.affineOpens) {N : Scheme.{u}}
    (e : a3b2_zeroFibre D ⟶ N) [IsIso e] (π : N ⟶ X)
    (heπ : e ≫ π = pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX)
    (𝔭 : Spec Γ(X, U.1)) (ξ : N) (hξ : π ξ = U.2.fromSpec 𝔭)
    (hξg : ∀ η : N, π η = U.2.fromSpec 𝔭 → ξ ⤳ η)
    (P₀ : Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))))
    (hP₀ : PrimeSpectrum.comap (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U))) P₀ = 𝔭)
    (hmin : ∀ P : Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))),
      PrimeSpectrum.comap (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U))) P = 𝔭 →
        P₀.asIdeal ≤ P.asIdeal)
    (P : Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U)))) :
    e ((a3b3_zeroOpen D U).ι ((a3b3_coneChart D U).inv P)) = ξ ↔ P = P₀ := by
  set φ := (a3b3_coneChart D U).inv ≫ (a3b3_zeroOpen D U).ι
  have hφ : ∀ P, (a3b3_zeroOpen D U).ι ((a3b3_coneChart D U).inv P) = φ P := fun _ => rfl
  have hφinj : Function.Injective (φ ≫ e) := (φ ≫ e).isOpenEmbedding.injective
  have hπ : ∀ P, π (e (φ P)) = U.2.fromSpec (PrimeSpectrum.comap
      (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U))) P) := by
    intro P
    rw [← Scheme.Hom.comp_apply, heπ]
    exact a3b3_coneChart_proj_apply D U P
  have key : e (φ P₀) = ξ := by
    have h1 : ξ ⤳ e (φ P₀) := hξg _ (by rw [hπ, hP₀])
    set ζ := (inv e) ξ
    have hζ : e ζ = ξ := by
      change (inv e ≫ e) ξ = ξ
      rw [IsIso.inv_hom_id]
      rfl
    have hζU : ζ ∈ a3b3_zeroOpen D U := by
      change D.toX (pullback.fst D.toLine (a3b2_point k 0) ζ) ∈ U.1
      rw [← Scheme.Hom.comp_apply, ← heπ, Scheme.Hom.comp_apply, hζ, hξ]
      exact U.2.range_fromSpec.subset (Set.mem_range_self _)
    set P'' := (a3b3_coneChart D U).hom ⟨ζ, hζU⟩
    have hP'' : φ P'' = ζ := by
      change ((a3b3_coneChart D U).hom ≫ (a3b3_coneChart D U).inv ≫ (a3b3_zeroOpen D U).ι)
        ⟨ζ, hζU⟩ = ζ
      rw [Iso.hom_inv_id_assoc]
      rfl
    have hc : PrimeSpectrum.comap (algebraMap Γ(X, U.1) (a3cc3_normalConeRing (I.ideal U)))
        P'' = 𝔭 := by
      apply U.2.isOpenImmersion_fromSpec.base_open.injective
      refine (hπ P'').symm.trans ?_
      rw [hP'', hζ, hξ]
      rfl
    have h2 : P₀ ⤳ P'' := (PrimeSpectrum.le_iff_specializes P₀ P'').1 (hmin P'' hc)
    have h3 : e (φ P₀) ⤳ ξ := by
      rw [← hζ, ← hP'']
      exact h2.map (φ ≫ e).base.hom.continuous
    exact (h3.antisymm h1).eq
  rw [hφ]
  refine ⟨fun h => hφinj ?_, fun h => h ▸ key⟩
  change e (φ P) = e (φ P₀)
  rw [h, key]

end chart

end HodgeLean.Adapters
