module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.Frames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import HodgeLean.Foundations.Library.BaseChange.CoherentFiniteSums
import HodgeLean.Foundations.Library.BaseChange.ProjectiveCoherentFiniteness
import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTwistTools
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.GlobalGeneratingSections
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.SectionsGluing
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerFrames
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Finite twisted generators for the module defining the line completion -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

open Scheme.Modules

private theorem splitModule_isFiniteType {S : Scheme} (L : Line S) :
    (splitModule L).IsFiniteType := by
  let A := pairFunction (unit S) L.dual.module
  letI (j : WalkingPair) : (A j).IsQuasicoherent := by
    cases j
    · exact unit_isQuasicoherent S
    · exact L.dual.isQuasicoherent
  letI (j : WalkingPair) : (A j).IsFiniteType := by
    cases j
    · exact unit_isFiniteType S
    · exact L.dual.isFiniteType
  letI : HasFiniteBiproducts S.Modules := Abelian.hasFiniteBiproducts
  let e := biprod.uniqueUpToIso (unit S) L.dual.module
    ((Bicone.toBinaryBiconeIsBilimit (biproduct.bicone A)).symm (biproduct.isBilimit A))
  exact SheafOfModules.IsFiniteType.of_iso e (isFiniteType_finite_biproduct A)

private theorem exists_twisted_generatingSections_with_frames
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    (M : X.left.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (T : X.left.Modules) (r d : ℕ) (V : Fin r → X.left.Opens)
      (frame : Fin r → Γ(T, ⊤)),
      (∀ i, IsAffineOpen (V i)) ∧ (⨆ i, V i) = ⊤ ∧ (∀ i, IsFrameOn (frame i) (V i)) ∧
      ∃ G : (M ⊗ T.tensorPow d).GeneratingSections, G.IsFiniteType := by
  classical
  obtain ⟨n, j, hj, -⟩ := exists_coordinate_projective_embedding X.hom
  letI := hj
  obtain ⟨r, V, hV, hcov, w, hw1, hw2, hw3⟩ :=
    exists_affineCover_cocycle_of_isImmersion_proj ℂ j inferInstance
  obtain ⟨T, frame, hframe, hratio⟩ := exists_isFrameOn_of_ampleCocycle V hV hcov w hw1 hw2 hw3
  have hgens (i : Fin r) : ∃ q : ℕ, ∃ s : Fin q → Γ(M, V i),
      Submodule.span Γ(X.left, V i) (Set.range s) = ⊤ := by
    letI := moduleFinite_sections_of_isFiniteType M (V i) (hV i)
    exact Module.Finite.exists_fin (R := Γ(X.left, V i)) (M := Γ(M, V i))
  choose q s hs using hgens
  let I := Σ i : Fin r, Fin (q i)
  have hext (a : I) := exists_forall_eq_pow_smul_of_basicOpen_eq_inf M V
    (fun i => (hV i).isCompact) (fun i => (hV i).isQuasiSeparated) w hw1 hw2 hw3 a.1 (s a.1 a.2)
  choose bound hbound using hext
  let d := Finset.univ.sup bound
  have hd (a : I) : bound a ≤ d := Finset.le_sup (Finset.mem_univ a)
  choose τ hτ hτcompat using fun a : I => hbound a d (hd a)
  let N := M ⊗ T.tensorPow d
  let localSection (a : I) (i : Fin r) : Γ(N, V i) := tensorSections (τ a i)
    ((T.tensorPow d).presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (tensorPowSection (frame i) d))
  have hlocal (a : I) (i k : Fin r) :
      N.presheaf.map (homOfLE (inf_le_left : V i ⊓ V k ≤ V i)).op (localSection a i) =
        N.presheaf.map (homOfLE (inf_le_right : V i ⊓ V k ≤ V k)).op (localSection a k) := by
    have h := congrArg (T.presheaf.map (homOfLE (inf_le_left : V i ⊓ V k ≤ V i)).op)
      (hratio i k)
    rw [map_smul, map_homOfLE_map_le_top, map_homOfLE_map_le_top] at h
    simp only [localSection, N, map_tensorSections, map_tensorPowSection, map_homOfLE_map_le_top]
    rw [hτcompat a i k, h, tensorPowSection_smul, tensorSections_smul_left,
      tensorSections_smul_right]
  have hglobal (a : I) : ∃ g : Γ(N, ⊤), ∀ i,
      N.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op g = localSection a i :=
    (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible N V ⊤ (fun _ => le_top) hcov.ge).2
      (localSection a) (hlocal a)
  choose g hg using hglobal
  have hN : N.IsQuasicoherent := by
    letI (i : Fin r) : (N.over (V i)).IsQuasicoherent := IsFrameOn.isQuasicoherent_tensor_over M
      ((hframe i).tensorPowSection_monoidalV2 d) le_top
    exact SheafOfModules.IsQuasicoherent.of_coversTop N V ((Opens.coversTop_iff X.left V).mpr hcov)
  have hspan (i : Fin r) : Submodule.span Γ(X.left, V i)
      (Set.range (fun a : I => N.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (g a))) = ⊤ := by
    let c := (T.tensorPow d).presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op
      (tensorPowSection (frame i) d)
    let l : Γ(M, V i) →ₗ[Γ(X.left, V i)] Γ(N, V i) :=
      { toFun := fun m => tensorSections m c
        map_add' := fun m m' => tensorSections_add_left m m' c
        map_smul' := fun a m => tensorSections_smul_left a m c }
    have hl : Function.Surjective l :=
      (IsFrameOn.bijective_tensorSections M
        ((hframe i).tensorPowSection_monoidalV2 d) le_top le_rfl).2
    let P := Submodule.span Γ(X.left, V i)
      (Set.range (fun a : I => N.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (g a)))
    have hle : Submodule.span Γ(X.left, V i) (Set.range (s i)) ≤ P.comap l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change tensorSections (s i a) c ∈ P
      have heq := hg (⟨i, a⟩ : I) i
      change _ = tensorSections (τ (⟨i, a⟩ : I) i) c at heq
      rw [hτ (⟨i, a⟩ : I)] at heq
      rw [← heq]
      exact Submodule.subset_span (Set.mem_range_self (⟨i, a⟩ : I))
    rw [hs i] at hle
    apply top_unique
    intro y _
    obtain ⟨m, rfl⟩ := hl y
    exact hle (Submodule.mem_top (x := m))
  exact ⟨T, r, d, V, frame, hV, hcov, hframe,
    generatingSectionsOfAffineSpans N g V hV hcov hspan,
    generatingSectionsOfAffineSpans_isFiniteType N g V hV hcov hspan⟩

/-- The split module has a finite free quotient after twisting by a line from the projective base.
The twisting line is given with its frames on an affine cover.
Source: Stacks Project (2026), Proposition 28.27.13 and Lemma 29.44.16 (Tag 087S). Checked against source. -/
theorem exists_splitModule_twisted_generatingSections
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    ∃ (T : X.left.Modules) (r d : ℕ) (V : Fin r → X.left.Opens)
      (frame : Fin r → Γ(T, ⊤)),
      (∀ i, IsAffineOpen (V i)) ∧ (⨆ i, V i) = ⊤ ∧ (∀ i, IsFrameOn (frame i) (V i)) ∧
      ∃ G : ((splitModule L) ⊗ T.tensorPow d).GeneratingSections, G.IsFiniteType := by
  letI := splitModule_isFiniteType L
  exact exists_twisted_generatingSections_with_frames X (splitModule L)

#print axioms exists_splitModule_twisted_generatingSections

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion
