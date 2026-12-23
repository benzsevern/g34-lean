/-
Licensed under Apache-2.0; see HodgeLean/Ported/NYLL/LICENSE.
Source repository: https://github.com/n-yamaguchi-0729/NYLL
Source commit: 21896ca9a10770a5ae31421357b003e76d06c965
Modifications: relocated imports, removed unrelated attribute overrides, and
specialized to the universe-zero local module gluing API.
-/
/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_exists_glueOfCocycle_twist_iso.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
import Mathlib.Tactic.LinearCombination

/-! # Isomorphism for a rescaled unit cocycle -/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

namespace GlueT2

variable {X : Scheme} {M : X.Modules}

theorem map_smul' {A B : X.Opens} (hBA : B ≤ A) (r : Γ(X, A)) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE hBA).op (r • m) = X.presheaf.map (homOfLE hBA).op r • M.presheaf.map
      (homOfLE hBA).op m :=
  Scheme.Modules.map_smul M _ r m

theorem map_refl {A : X.Opens} (m : Γ(M, A)) : M.presheaf.map (homOfLE (le_refl A)).op m = m := by
  rw [Subsingleton.elim (homOfLE (le_refl A)) (𝟙 A), op_id, M.presheaf.map_id]; rfl

theorem isFrameOn_unit_smul {A : X.Opens} {s : Γ(M, A)} (hs : IsFrameOn s A) (g : Γ(X, A)) (hg :
  IsUnit g) :
    IsFrameOn (g • s) A := by
  intro W hWA _
  obtain ⟨v, hv⟩ := hg.map (X.presheaf.map (homOfLE hWA).op).hom
  have hb := hs hWA hWA
  have hcomp : (fun a : Γ(X, W) => a • M.presheaf.map (homOfLE hWA).op (g • s)) =
      (fun a : Γ(X, W) => a • M.presheaf.map (homOfLE hWA).op s) ∘ (fun a => a * ↑v) := by
    funext a
    simp only [Function.comp_apply, map_smul', smul_smul, ← hv]
  rw [hcomp]
  exact hb.comp (Units.mulRight_bijective v)

lemma iso_hom_inv_app_apply {N N' : X.Modules} (e : N ≅ N') (A : X.Opens) (x : Γ(N, A)) :
    e.inv.app A (e.hom.app A x) = x := by
  rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
    Scheme.Modules.Hom.id_app]
  rfl

end GlueT2

open GlueT2 GlueOfCocycle in
theorem exists_glueOfCocycle_twist_iso
    {X : Scheme} {ι : Type} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c :
      Scheme.Modules.UnitCocycle U)
    (h : ∀ i, Γ(X, U i)ˣ) :
    ∃ φ : Scheme.Modules.glueOfCocycle (c.twist h) ≅ Scheme.Modules.glueOfCocycle c,
      ∀ i, φ.hom.app (U i) (Scheme.Modules.glueFrame (c.twist h) i) =
        (↑(h i)⁻¹ : Γ(X, U i)) • Scheme.Modules.glueFrame c i := by
  let f : ∀ i, Γ(glueOfCocycle c, U i) := fun i => (↑(h i)⁻¹ : Γ(X, U i)) • glueFrame c i
  have hf : ∀ i, IsFrameOn (f i) (U i) :=
    fun i => isFrameOn_unit_smul (isFrameOn_glueFrame c i) _ (h i)⁻¹.isUnit
  have htrans : ∀ i j,
      (glueOfCocycle c).presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (f j) =
        (c.twist h).u i j • (glueOfCocycle c).presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U
          i)).op (f i) := by
    intro i j
    simp only [f]
    rw [map_smul', map_smul', map_glueFrame_eq_smul c i j, smul_smul, smul_smul]
    congr 1
    change rO inf_le_right (↑(h j)⁻¹ : Γ(X, U j)) * c.u i j =
      (rO inf_le_left (h i : Γ(X, U i)) * c.u i j * rO inf_le_right (↑(h j)⁻¹ : Γ(X, U j))) *
        rO inf_le_left (↑(h i)⁻¹ : Γ(X, U i))
    have hunit : rO (inf_le_left : U i ⊓ U j ≤ U i) (h i : Γ(X, U i)) * rO inf_le_left (↑(h i)⁻¹ :
      Γ(X, U i)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination (-(c.u i j * rO (inf_le_right : U i ⊓ U j ≤ U j) (↑(h j)⁻¹ : Γ(X, U j)))) *
      hunit
  obtain ⟨φ, hφ⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hU (c.twist h) f hf htrans
  refine ⟨φ.symm, fun i => ?_⟩
  change φ.inv.app (U i) (glueFrame (c.twist h) i) = f i
  rw [← hφ i]
  exact iso_hom_inv_app_apply φ (U i) (f i)

#print axioms GlueT2.map_smul'
#print axioms GlueT2.map_refl
#print axioms GlueT2.isFrameOn_unit_smul
#print axioms GlueT2.iso_hom_inv_app_apply
#print axioms exists_glueOfCocycle_twist_iso

end AlgebraicGeometry.Scheme.Modules
