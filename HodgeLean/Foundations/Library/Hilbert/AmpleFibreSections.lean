module

public import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishing
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison

import HodgeLean.Foundations.Library.BaseChange.FiniteProjectiveSpaceCohomology
import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_eq_of_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert
namespace AmpleFibreSections

private def tensorPowMulIso {Z : Scheme.{0}} (L : Z.Modules) (a : ℕ) :
    (b : ℕ) → (L.tensorPow (a * b) ≅ (L.tensorPow a).tensorPow b)
  | 0 => Iso.refl _
  | b + 1 => (tensorPowAdd L (a * b) a).symm ≪≫
      whiskerRightIso (tensorPowMulIso L a b) (L.tensorPow a)

/-- Exponents divisible by the embedding power restrict the corresponding projective twists.
Source: Fermat's Last Theorem Lean project (2026), commit 6e837e75, tensor-power comparison
in the proof of `Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_isSymmetric_of_finite_kernelPts_of_exists_finrank_tensorPow_pos`
(checked against the port). -/
def embeddingTwistIso {k : Type} [Field k] {Z : Scheme.{0}} {n : ℕ}
    (j : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (L : Z.Modules) (a : ℕ)
    (e : L.tensorPow a ≅ (Scheme.Modules.pullback j).obj (ProjSpace.twistingSheaf k n))
    (q : ℕ) :
    L.tensorPow (a * q) ≅ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow q) :=
  tensorPowMulIso L a q ≪≫ tensorPowMapIso e q ≪≫
    (pullbackTensorPowIso j (ProjSpace.twistingSheaf k n) q).symm

/-- Every original tensor power is quasicoherent.
Source: NYLL port (2026), `Scheme.Modules.IsInvertible.isQuasicoherent_tensorPow`,
checked against the Lean source. -/
theorem tensorPow_isQuasicoherent {Z : Scheme.{0}} {L : Z.Modules}
    (hL : L.IsInvertible) (r : ℕ) : (L.tensorPow r).IsQuasicoherent := by
  letI := isQuasicoherent_unit_module Z
  let e : ((𝟙_ Z.Modules) ⊗ L.tensorPow r) ≅ L.tensorPow r := λ_ (L.tensorPow r)
  exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso e
    (hL.isQuasicoherent_tensorPow (𝟙_ Z.Modules) r)

private theorem tensorPow_isFiniteType {Z : Scheme.{0}} {L : Z.Modules}
    (hL : L.IsInvertible) (r : ℕ) : (L.tensorPow r).IsFiniteType := by
  letI := isFiniteType_unit_module Z
  letI := hL.isFiniteType_tensorPow (𝟙_ Z.Modules) r
  let e : ((𝟙_ Z.Modules) ⊗ L.tensorPow r) ≅ L.tensorPow r := λ_ (L.tensorPow r)
  exact SheafOfModules.isFiniteType_of_iso e

private theorem eventually_on_residue {k : Type} [Field k] {Z : Scheme.{0}} {n : ℕ}
    (j : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion j]
    (L : Z.Modules) (hL : L.IsInvertible) (a : ℕ)
    (e : L.tensorPow a ≅ (Scheme.Modules.pullback j).obj (ProjSpace.twistingSheaf k n))
    (r : ℕ) :
    ∃ N : ℕ, ∀ q ≥ N,
      let p := j ≫ ProjSpace.π k n
      let M := L.tensorPow (r + a * q)
      let V := sectionModuleOverBase p M ⊤
      Module.Finite k V ∧
        (Module.finrank k V : ℤ) = (OModulePresheaf.ofModules p M).eulerChar (ProjSpace.stdCoverPullback j) := by
  let F := L.tensorPow r
  letI : F.IsQuasicoherent := tensorPow_isQuasicoherent hL r
  letI : F.IsFiniteType := tensorPow_isFiniteType hL r
  obtain ⟨N, hN⟩ := finite_twist_HSucc_subsingleton j F
  refine ⟨N, fun q hq => ?_⟩
  let p := j ≫ ProjSpace.π k n
  let K := ProjSpace.stdCoverPullback j
  let M := L.tensorPow (r + a * q)
  let T := F ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow q)
  let τ : M ≅ T := (tensorPowAdd L r (a * q)).symm ≪≫ whiskerLeftIso F (embeddingTwistIso j L a e q)
  letI : T.IsQuasicoherent := ClosedSubschemeSerreVanishingProofs.twist_isQuasicoherent j F q
  letI : T.IsFiniteType := ClosedSubschemeSerreVanishingProofs.twist_isFiniteType j F q
  haveI := (ProjSpace.finite_cohomology_of_finite_map k n j T).1
  have hfin : Module.Finite k (sectionModuleOverBase p T ⊤) :=
    Module.Finite.equiv (globalSectionsEquivOrderedH0 p T K).symm
  refine ⟨(ProjectiveFibreEulerField.sectionModuleOverBase_top_of_iso p τ).1.mpr hfin, ?_⟩
  have hv (i : ℕ) : Subsingleton ((OModulePresheaf.ofModules p T).HSucc K i) := hN q hq i
  have hr := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
    p T M τ K hv
  exact hr.trans (OModulePresheaf.eulerChar_ofModules_eq_of_iso p T M τ.symm K)

end AmpleFibreSections

/-- Serre vanishing in all residues converts one Euler polynomial into eventual section ranks.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, Theorem 5.2(b) (citation not checked
against the text), applied to each residue twist under the embedding. -/
theorem ampleFibreSections_eventually {k : Type} [Field k] {Z : Scheme.{0}} {n : ℕ}
    (j : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion j]
    (L : Z.Modules) (hL : L.IsInvertible) (a : ℕ) (ha : 0 < a)
    (hEmb : Nonempty (L.tensorPow a ≅
      (Scheme.Modules.pullback j).obj (ProjSpace.twistingSheaf k n)))
    (P : Polynomial ℚ)
    (hP : ∀ m : ℕ,
      ((OModulePresheaf.ofModules (j ≫ ProjSpace.π k n) (L.tensorPow m)).eulerChar
        (ProjSpace.stdCoverPullback j) : ℚ) = P.eval (m : ℚ)) :
    ∃ N : ℕ, ∀ m ≥ N,
      let V := Scheme.Modules.sectionModuleOverBase (j ≫ ProjSpace.π k n) (L.tensorPow m) ⊤
      Module.Finite k V ∧ (Module.finrank k V : ℚ) = P.eval (m : ℚ) := by
  obtain ⟨e⟩ := hEmb
  have hres (r : Fin a) := AmpleFibreSections.eventually_on_residue j L hL a e r.val
  choose bound hbound using hres
  let B := Finset.univ.sup bound
  refine ⟨B * a, fun m hm => ?_⟩
  let r : Fin a := ⟨m % a, Nat.mod_lt m ha⟩
  have hsup : bound r ≤ B := Finset.le_sup (f := bound) (Finset.mem_univ r)
  have hb : bound r ≤ m / a := hsup.trans ((Nat.le_div_iff_mul_le ha).mpr hm)
  have hdecomp : r.val + a * (m / a) = m := Nat.mod_add_div m a
  have h := hbound r (m / a) hb
  dsimp only at h
  rw [hdecomp] at h
  refine ⟨h.1, ?_⟩
  have he := congrArg (fun x : ℤ => (x : ℚ)) h.2
  simpa only [Int.cast_natCast] using he.trans (hP m)

#print axioms AmpleFibreSections.embeddingTwistIso
#print axioms AmpleFibreSections.tensorPow_isQuasicoherent
#print axioms ampleFibreSections_eventually

end HodgeLean.Foundations.Library.Hilbert
