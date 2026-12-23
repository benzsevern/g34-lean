module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
public import HodgeLean.Foundations.Library.Families.DualNumberThickening

/-! # Sections of the dual-number thickening of a scheme over a field

For a scheme `X` over a field `k`, a section of `X ×ₖ Spec k[ε]` over the preimage of an open
`W` of `X` is `f + ε g` for unique sections `f g` of `X` over `W`. Uniqueness and the affine
case are `DualNumberThickening.eq_of_fst_app_add_epsilon_mul_eq` and
`DualNumberThickening.bijective_fst_app_add_epsilon_mul_of_isAffineOpen`; this file glues the
affine case over the affine opens inside `W`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules.GlueOfCocycle (rO rO_rO)

namespace HodgeLean.Foundations.Library.Families.DualThickeningSections

universe u

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

local notation "XT" => pullback X.hom (SquareZero.toBase k k)
local notation "pT" => pullback.fst X.hom (SquareZero.toBase k k)
local notation "sT" => pullback.snd X.hom (SquareZero.toBase k k)

/-- The dual-number generator as a global section of `Spec k[ε]`.
Source: G34 v1.5 §2.1. -/
abbrev epsTop (k : Type u) [Field k] : Γ(Spec (CommRingCat.of (TrivSqZeroExt k k)), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom (TrivSqZeroExt.inr 1)

/-- The section `f + ε g` of the thickening over the preimage of `W`.
Source: G34 v1.5 §2.1. -/
abbrev dualSection (W : X.left.Opens) (p : Γ(X.left, W) × Γ(X.left, W)) :
    Γ(XT, (pT) ⁻¹ᵁ W) :=
  ((pT).app W).hom p.1 +
    AbelianDeformPolarisation.epsilonSection X ((pT) ⁻¹ᵁ W) * ((pT).app W).hom p.2

/-- Restriction commutes with pulling back along the projection of the thickening. -/
theorem proj_app_rO {W W' : X.left.Opens} (h : W' ≤ W) (f : Γ(X.left, W)) :
    rO ((pT).preimage_mono h) (((pT).app W).hom f) = ((pT).app W').hom (rO h f) :=
  (congrArg (fun φ ↦ φ.hom f) ((pT).naturality (homOfLE h).op)).symm

/-- The affine opens contained in `W` cover `W`. -/
private theorem le_iSup_affineIn (W : X.left.Opens) :
    W ≤ ⨆ V : {V : X.left.Opens // IsAffineOpen V ∧ V ≤ W}, V.1 := by
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV, hVW⟩, hxV⟩

/-- On every open `W`, every section of the thickening over the preimage of `W` is `f + ε g`.
Source: G34 v1.5 §2.1. -/
theorem dualSection_surjective (W : X.left.Opens) : Function.Surjective (dualSection X W) := by
  intro x
  have hloc (i : {V : X.left.Opens // IsAffineOpen V ∧ V ≤ W}) :
      ∃ q, dualSection X i.1 q = rO ((pT).preimage_mono i.2.2) x :=
    (DualNumberThickening.bijective_fst_app_add_epsilon_mul_of_isAffineOpen X i.2.1).2 _
  choose p hp using hloc
  have hpair (i j : {V : X.left.Opens // IsAffineOpen V ∧ V ≤ W}) :
      ((rO (inf_le_left : i.1 ⊓ j.1 ≤ i.1) (p i).1, rO (inf_le_left : i.1 ⊓ j.1 ≤ i.1) (p i).2) :
        Γ(X.left, i.1 ⊓ j.1) × Γ(X.left, i.1 ⊓ j.1)) =
        (rO (inf_le_right : i.1 ⊓ j.1 ≤ j.1) (p j).1,
          rO (inf_le_right : i.1 ⊓ j.1 ≤ j.1) (p j).2) := by
    have hi := congrArg (rO ((pT).preimage_mono (inf_le_left : i.1 ⊓ j.1 ≤ i.1))) (hp i)
    have hj := congrArg (rO ((pT).preimage_mono (inf_le_right : i.1 ⊓ j.1 ≤ j.1))) (hp j)
    rw [DualNumberThickening.res_fst_app_add_epsilon_mul X (inf_le_left : i.1 ⊓ j.1 ≤ i.1),
      rO_rO] at hi
    rw [DualNumberThickening.res_fst_app_add_epsilon_mul X (inf_le_right : i.1 ⊓ j.1 ≤ j.1),
      rO_rO] at hj
    obtain ⟨h1, h2⟩ := DualNumberThickening.eq_of_fst_app_add_epsilon_mul_eq X (hi.trans hj.symm)
    exact Prod.ext h1 h2
  obtain ⟨f, hf, -⟩ := X.left.sheaf.existsUnique_gluing'
    (fun i : {V : X.left.Opens // IsAffineOpen V ∧ V ≤ W} ↦ i.1) W (fun i ↦ homOfLE i.2.2)
    (le_iSup_affineIn X W) (fun i ↦ (p i).1) (fun i j ↦ congrArg Prod.fst (hpair i j))
  obtain ⟨g, hg, -⟩ := X.left.sheaf.existsUnique_gluing'
    (fun i : {V : X.left.Opens // IsAffineOpen V ∧ V ≤ W} ↦ i.1) W (fun i ↦ homOfLE i.2.2)
    (le_iSup_affineIn X W) (fun i ↦ (p i).2) (fun i j ↦ congrArg Prod.snd (hpair i j))
  refine ⟨(f, g), ?_⟩
  apply (XT).sheaf.eq_of_locally_eq'
    (fun i : {V : X.left.Opens // IsAffineOpen V ∧ V ≤ W} ↦ (pT) ⁻¹ᵁ i.1) ((pT) ⁻¹ᵁ W)
    (fun i ↦ homOfLE ((pT).preimage_mono i.2.2))
    (((pT).preimage_mono (le_iSup_affineIn X W)).trans ((pT).preimage_iSup _).le)
  intro i
  change rO ((pT).preimage_mono i.2.2) (dualSection X W (f, g)) =
    rO ((pT).preimage_mono i.2.2) x
  have hfg : ((rO i.2.2 f, rO i.2.2 g) : Γ(X.left, i.1) × Γ(X.left, i.1)) = p i :=
    Prod.ext (hf i) (hg i)
  rw [DualNumberThickening.res_fst_app_add_epsilon_mul X i.2.2, ← hp i]
  exact congrArg (dualSection X i.1) hfg

#print axioms dualSection_surjective

end HodgeLean.Foundations.Library.Families.DualThickeningSections
