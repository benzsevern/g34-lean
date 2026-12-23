module
-- shake: keep-all

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat

/-! # The scheme-theoretic image of a flat scheme over a valuation ring is flat (H-hilb U5, V1)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard sources Stacks Project Tags 0539 and 01R8, citation not checked against the
text.

* `ValuationRingImageFlat.sections_eq_zero_of_flat_of_mul`: sections of an `R`-flat scheme over
  any open are torsion-free over a domain `R`;
* `flat_ker_subschemeι_of_valuationRing`: over a valuation ring `R`, the scheme-theoretic image of
  a quasi-compact morphism from an `R`-flat scheme is `R`-flat.

The second gives flatness of the flat limit in the U5 body V1.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Hilbert

namespace ValuationRingImageFlat

/-- Sections of an `R`-flat scheme over any open are torsion-free over `R`. Source: Stacks Project
(2026 online version), Tag 00HD (flat modules over a domain are torsion-free) and Tag 01AI (a
section of a sheaf vanishing locally vanishes), neither citation checked against the text. -/
theorem sections_eq_zero_of_flat_of_mul (R : Type u) [CommRing R] [IsDomain R] {X : Scheme.{u}}
    (h : X ⟶ Spec (CommRingCat.of R)) [Flat h] (W : X.Opens) (r : R) (hr : r ≠ 0)
    (s : Γ(X, W))
    (hs : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ W le_top).hom r * s = 0) :
    s = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf W s 0
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  have hVW' : V ≤ W := hVW
  have hfl : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ V le_top).hom.Flat := by
    rw [CommRingCat.hom_comp, RingHom.RespectsIso.cancel_left_isIso RingHom.Flat.respectsIso]
    exact h.flat_appLE (isAffineOpen_top _) hV _
  letI := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ V le_top).hom.toAlgebra
  have : Module.Flat R Γ(X, V) := hfl
  have hψ : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ V le_top =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ W le_top) ≫
        X.presheaf.map (homOfLE hVW').op := by
    rw [Category.assoc]
    exact congrArg _ (Scheme.Hom.appLE_map h _ _).symm
  have h1 : r • X.presheaf.map (homOfLE hVW').op s = 0 := by
    rw [Algebra.smul_def]
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h.appLE ⊤ V le_top).hom r * _ = 0
    rw [hψ, CommRingCat.hom_comp, RingHom.comp_apply, ← map_mul, hs, map_zero]
  have hres : X.presheaf.map (homOfLE hVW').op s = 0 := (smul_eq_zero.mp h1).resolve_left hr
  change X.presheaf.germ W x hx s = X.presheaf.germ W x hx 0
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVW') x hxV s, hres, map_zero,
    map_zero]


end ValuationRingImageFlat

/-- Over a valuation ring `R`, the scheme-theoretic image of a quasi-compact morphism from an
`R`-flat scheme is flat over `R`: its sections over the preimage of an affine open inject into
sections of the source (Mathlib's `Scheme.Hom.toImage_app_injective`), so they are torsion-free over
`R`, hence flat (`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`). Source: Stacks Project (2026
online version), Tag 0539 (More on Algebra, Lemma 15.22.10: a module over a valuation ring is flat
iff it is torsion-free), checked against source, and Tag 01R8 (sections of the scheme-theoretic
image of a quasi-compact morphism), citation not checked against the text. -/
theorem flat_ker_subschemeι_of_valuationRing (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Y)
    [QuasiCompact f] (hX : Flat (f ≫ p)) : Flat (f.ker.subschemeι ≫ p) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat)
    (fun V : Y.affineOpens =>
      (⟨f.ker.subschemeι ⁻¹ᵁ V.1, V.2.preimage f.ker.subschemeι⟩ : f.ker.subscheme.affineOpens))
    ?_ fun V => ?_
  · change ⨆ V : Y.affineOpens, f.ker.subschemeι ⁻¹ᵁ V.1 = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · change ((f.ker.subschemeι ≫ p).appLE ⊤ (f.ker.subschemeι ⁻¹ᵁ V.1) le_top).hom.Flat
    rw [← RingHom.RespectsIso.cancel_left_isIso RingHom.Flat.respectsIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv]
    set ψ := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (f.ker.subschemeι ≫ p).appLE ⊤ (f.ker.subschemeι ⁻¹ᵁ V.1) le_top with hψdef
    letI := ψ.hom.toAlgebra
    change Module.Flat R Γ(f.ker.subscheme, f.ker.subschemeι ⁻¹ᵁ V.1)
    have hcomp : f.toImage ≫ f.ker.subschemeι ≫ p = f ≫ p := by
      rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    have : Flat (f.toImage ≫ f.ker.subschemeι ≫ p) := hcomp ▸ hX
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot, Module.isTorsionFree_iff_smul_eq_zero]
    intro r b hrb
    by_cases hr : r = 0
    · exact Or.inl hr
    refine Or.inr (f.toImage_app_injective V ?_)
    rw [map_zero]
    refine ValuationRingImageFlat.sections_eq_zero_of_flat_of_mul R (f.toImage ≫ f.ker.subschemeι ≫ p) _ r hr _ ?_
    have hψj : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (f.toImage ≫ f.ker.subschemeι ≫ p).appLE ⊤
          (f.toImage ⁻¹ᵁ (f.ker.subschemeι ⁻¹ᵁ V.1)) le_top =
        ψ ≫ f.toImage.app (f.ker.subschemeι ⁻¹ᵁ V.1) := by
      rw [hψdef, Category.assoc, Scheme.Hom.app_eq_appLE]
      exact congrArg _
        (Scheme.Hom.appLE_comp_appLE f.toImage (f.ker.subschemeι ≫ p) _ _ _ _ _).symm
    rw [hψj, CommRingCat.hom_comp, RingHom.comp_apply, ← map_mul]
    rw [Algebra.smul_def] at hrb
    change ψ.hom r * b = 0 at hrb
    rw [hrb, map_zero]

#print axioms ValuationRingImageFlat.sections_eq_zero_of_flat_of_mul
#print axioms flat_ker_subschemeι_of_valuationRing

end HodgeLean.Foundations.Library.Hilbert
