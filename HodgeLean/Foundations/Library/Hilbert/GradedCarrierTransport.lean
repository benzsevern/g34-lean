module

public import HodgeLean.Foundations.Library.Hilbert.CechTransport

@[expose] public section

/-! # Native cohomology transport by a graded carrier equivalence -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The native graded homomorphism from a coordinate-compatible carrier equivalence. -/
def gradedCarrierHom {n : ℕ} (D E : GradedModule ℂ n) (e : D.M ≃ₗ[ℂ] E.M)
    (hg : ∀ t a, a ∈ D.grade t ↔ e a ∈ E.grade t)
    (hx : ∀ j a, e (D.xMul j a) = E.xMul j (e a)) : GradedModule.Hom D E where
  toLinearMap := e.toLinearMap
  mem_grade t a ha := (hg t a).mp ha
  xMul_comm j := LinearMap.ext (hx j)

/-- Checked: a carrier equivalence that preserves and reflects grades and
commutes with coordinates identifies the actual localized section spaces.
Source: Hartshorne II.5, functoriality of homogeneous localization. -/
theorem gradedCarrierHom_sec_bijective {n : ℕ} (D E : GradedModule ℂ n)
    (e : D.M ≃ₗ[ℂ] E.M) (hg : ∀ t a, a ∈ D.grade t ↔ e a ∈ E.grade t)
    (hx : ∀ j a, e (D.xMul j a) = E.xMul j (e a)) (S : Finset (Fin (n + 1))) :
    Function.Bijective (GradedModule.Hom.secMap (gradedCarrierHom D E e hg hx) S) := by
  let F := gradedCarrierHom D E e hg hx
  constructor
  · rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq E S).mp hxy
    apply (GradedModule.sec_mk_eq D S).mpr
    refine ⟨c, hc, ?_⟩
    apply e.injective
    change F.toLinearMap (GradedModule.monMul D (c + y.denExp) x.num) =
      F.toLinearMap (GradedModule.monMul D (c + x.denExp) y.num)
    rw [GradedModule.Hom.map_monMul, GradedModule.Hom.map_monMul]
    exact heq
  · rintro ⟨y⟩
    let x : GradedModule.Frac D S := ⟨y.denExp, y.hden, e.symm y.num,
      (hg _ _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using y.hnum)⟩
    refine ⟨GradedModule.sec.mk D S x, ?_⟩
    apply (GradedModule.sec_mk_eq E S).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul E (0 + y.denExp) (e (e.symm y.num)) =
      GradedModule.monMul E (0 + y.denExp) y.num
    rw [LinearEquiv.apply_symm_apply]

/-- Checked: coordinate-compatible graded carrier equivalences identify all
actual native cohomology groups.
Source: Hartshorne III.4, cohomology invariance under a chain isomorphism. -/
def gradedCarrierCohomologyEquiv {n : ℕ} (D E : GradedModule ℂ n)
    (e : D.M ≃ₗ[ℂ] E.M) (hg : ∀ t a, a ∈ D.grade t ↔ e a ∈ E.grade t)
    (hx : ∀ j a, e (D.xMul j a) = E.xMul j (e a)) (i : ℕ) :
    GradedModule.H D i ≃ₗ[ℂ] GradedModule.H E i := by
  let F := gradedCarrierHom D E e hg hx
  have hc : ∀ i, Function.Bijective (GradedModule.Hom.cochainMap F i) := by
    intro i
    constructor
    · intro f g hfg
      funext s
      apply (gradedCarrierHom_sec_bijective D E e hg hx (Idx.img n s)).1
      exact congrFun hfg s
    · intro f
      choose g hg using fun s : Idx n i =>
        (gradedCarrierHom_sec_bijective D E e hg hx (Idx.img n s)).2 (f s)
      exact ⟨g, funext hg⟩
  exact LinearEquiv.ofBijective _ (gradedCech_HMap_bijective F hc i)

#print axioms gradedCarrierHom
#print axioms gradedCarrierHom_sec_bijective
#print axioms gradedCarrierCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
