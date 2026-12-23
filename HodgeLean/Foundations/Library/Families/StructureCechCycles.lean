module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs

/-! # Čech cochains and cycles of the structure sheaf from their entries

A cochain of `structureCech X K` in degree `q` is determined by its entries on the
intersections `inter K.U t`, every family of entries comes from a cochain, and a family whose
alternating restriction sums vanish comes from a cycle. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex (inter interMap)
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (structureCech structureSections)

namespace HodgeLean.Foundations.Library.Families.StructureCechCycles

universe u

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (K : X.left.OrderedAffineCover)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- Two Čech cochains of the structure sheaf with the same entries are equal.
Source: Stacks Project (2026), Tag 01FG (Čech complex), via the port `Stacks.CategoryTheory.CechComplex`. -/
private theorem cochain_ext {q : ℕ} {x y : (structureCech X K).X q}
    (h : ∀ t, (cechπ K.U (structureSections X) q t).hom x =
      (cechπ K.U (structureSections X) q t).hom y) :
    x = y := by
  let kx : ModuleCat.of k k ⟶ (structureCech X K).X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  let ky : ModuleCat.of k k ⟶ (structureCech X K).X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ y)
  have hk : kx = ky := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext K.U (structureSections X)
    intro t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change (cechπ K.U (structureSections X) q t).hom (c • x) =
      (cechπ K.U (structureSections X) q t).hom (c • y)
    rw [map_smul, map_smul, h t]
  have h1 : (1 : k) • x = (1 : k) • y := ConcreteCategory.congr_hom hk 1
  simpa only [one_smul] using h1

/-- Every family of entries on the intersections is the family of entries of a cochain.
Source: Stacks Project (2026), Tag 01FG (Čech complex), via the port `Stacks.CategoryTheory.CechComplex`. -/
private theorem exists_cochain {q : ℕ} (w : ∀ t : Fin (q + 1) → K.ι, Γ(X.left, inter K.U t)) :
    ∃ x : (structureCech X K).X q, ∀ t, (cechπ K.U (structureSections X) q t).hom x = w t := by
  let scalarMap (M : ModuleCat k) (m : M) : ModuleCat.of k k ⟶ M :=
    ConcreteCategory.ofHom (C := ModuleCat k) (LinearMap.toSpanSingleton k M m)
  let f (t : Fin (q + 1) → K.ι) :
      ModuleCat.of k k ⟶ (structureSections X).obj (op (inter K.U t)) :=
    scalarMap ((structureSections X).obj (op (inter K.U t))) (w t)
  refine ⟨(Stacks.CategoryTheory.CechComplex.lift K.U (structureSections X) f).hom 1,
    fun t ↦ ?_⟩
  have ht : (cechπ K.U (structureSections X) q t).hom
      ((Stacks.CategoryTheory.CechComplex.lift K.U (structureSections X) f).hom 1) =
        (f t).hom (1 : k) :=
    ConcreteCategory.congr_hom
      (Stacks.CategoryTheory.CechComplex.lift_comp_π K.U (structureSections X) f t) 1
  rw [ht]
  exact @one_smul k ((structureSections X).obj (op (inter K.U t))) _ _ (w t)

/-- A family of entries whose alternating restriction sums vanish on every intersection of
one more chart is the family of entries of a Čech cycle.
Source: Stacks Project (2026), Tag 01FG (Čech differential), via the port `Stacks.CategoryTheory.CechComplex`. -/
theorem exists_cycle {q : ℕ} (w : ∀ t : Fin (q + 1) → K.ι, Γ(X.left, inter K.U t))
    (hw : ∀ s : Fin (q + 2) → K.ι, ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((structureSections X).map (interMap K.U s i.succAbove).op).hom (w (s ∘ i.succAbove)) =
        0) :
    ∃ z : (structureCech X K).cycles q, ∀ t,
      (cechπ K.U (structureSections X) q t).hom (((structureCech X K).iCycles q).hom z) =
        w t := by
  obtain ⟨x, hx⟩ := exists_cochain K w
  have hd : ((structureCech X K).d q (q + 1)).hom x = 0 := by
    apply cochain_ext K
    intro s
    rw [map_zero]
    have h : (cechπ K.U (structureSections X) (q + 1) s).hom
        (((structureCech X K).d q (q + 1)).hom x) =
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
          (cechπ K.U (structureSections X) q (s ∘ i.succAbove) ≫
            (structureSections X).map (interMap K.U s i.succAbove).op)).hom x :=
      congrArg (fun f ↦ f.hom x)
        (Stacks.CategoryTheory.CechComplex.d_comp_π K.U (structureSections X) q s)
    rw [h]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, hx]
    exact hw s
  let x0 : ModuleCat.of k k ⟶ (structureCech X K).X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have hx0 : x0 ≫ (structureCech X K).d q (q + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change ((structureCech X K).d q (q + 1)).hom (c • x) = 0
    rw [map_smul, hd, smul_zero]
  have hnext : (ComplexShape.up ℕ).next q = q + 1 :=
    (ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel q (q + 1))
  refine ⟨((structureCech X K).liftCycles x0 (q + 1) hnext hx0).hom 1, fun t ↦ ?_⟩
  have h1 : ((structureCech X K).iCycles q).hom
      (((structureCech X K).liftCycles x0 (q + 1) hnext hx0).hom 1) = (1 : k) • x :=
    ConcreteCategory.congr_hom ((structureCech X K).liftCycles_i x0 (q + 1) hnext hx0) 1
  rw [h1, one_smul, hx]

/-- Two Čech cycles of the structure sheaf with the same entries are equal.
Source: Stacks Project (2026), Tag 01FG (Čech complex), via the port `Stacks.CategoryTheory.CechComplex`. -/
theorem cycles_ext {q : ℕ} {z z' : (structureCech X K).cycles q}
    (h : ∀ t, (cechπ K.U (structureSections X) q t).hom (((structureCech X K).iCycles q).hom z) =
      (cechπ K.U (structureSections X) q t).hom (((structureCech X K).iCycles q).hom z')) :
    z = z' :=
  (ModuleCat.mono_iff_injective _).1 inferInstance (cochain_ext K h)

#print axioms cochain_ext
#print axioms exists_cochain
#print axioms exists_cycle
#print axioms cycles_ext

end HodgeLean.Foundations.Library.Families.StructureCechCycles
