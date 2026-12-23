module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData
public import HodgeLean.Foundations.Program.HurwitzFamilyMarked

@[expose] public section

/-! Integral period coordinates for a supplied continuation of compact covers. -/

noncomputable section
open CategoryTheory

namespace HodgeLean.Foundations.Program.G34Native

/-- Glue the integral period lattices using the induced singular homology maps.
Source: Hatcher, Algebraic Topology, §2.1; `b6m_H1Equiv` and `b6m_period_comparison`. -/
def curvePeriodContinuation
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)) :
    b2_LatticeLocalSystem B where
  functor :=
    { obj b := AddCommGrpCat.of (b3_periodLattice ℂ (D b.as).C)
      map {b c} path := AddCommGrpCat.ofHom
        (((P b.as).symm.trans (b6m_H1Equiv (move path))).trans (P c.as)).toAddEquiv.toAddMonoidHom
      map_id b := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        change P b.as (b6m_H1Equiv (move (.refl b.as)) ((P b.as).symm x)) = x
        rw [hid, LinearEquiv.apply_symm_apply]
      map_comp {b c d} p q := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        change P d.as (b6m_H1Equiv (move (p.trans q)) ((P b.as).symm x)) =
          P d.as (b6m_H1Equiv (move q)
            ((P c.as).symm (P c.as (b6m_H1Equiv (move p) ((P b.as).symm x)))))
        rw [LinearEquiv.symm_apply_apply, hcomp] }
  finite b := b3_periodLattice_finite (C := (D b.as).C) (Module.finrank_self ℂ)
  free b := by
    letI := b3_periodLattice_finite (C := (D b.as).C) (Module.finrank_self ℂ)
    exact b3_periodLattice_free (E := ℂ) (C := (D b.as).C)

example {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    {b c : B} (p : Path.Homotopic.Quotient b c) (x : b3_periodLattice ℂ (D b).C) :
    (curvePeriodContinuation D P move hid hcomp).transport p x =
      P c (b6m_H1Equiv (move p) ((P b).symm x)) := rfl

/-- Express the retained period action in the category of integral modules.
Source: `curvePeriodAction` and `AddMonoidHom.toIntLinearMap`. -/
def curvePeriodLinearAction {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : G →* Module.End ℤ (b3_periodLattice ℂ D.C) where
  toFun g := (curvePeriodAction D g).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    change curvePeriodAction D 1 x = x
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    change curvePeriodAction D (g * k) x = curvePeriodAction D g (curvePeriodAction D k x)
    rw [map_mul]
    rfl

example {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) (g : G) (x : b3_periodLattice ℂ D.C) :
    curvePeriodLinearAction D g x = curvePeriodAction D g x := rfl

end HodgeLean.Foundations.Program.G34Native
