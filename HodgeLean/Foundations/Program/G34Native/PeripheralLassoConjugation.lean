module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso

@[expose] public section

/-! # Changing the stem of a geometric lasso -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Prefixing a stem keeps the same positive coordinate circle.
Source: Hatcher, Algebraic Topology, §1.3, change of base point. -/
def PeripheralLasso.prefix {B : Set (OnePoint ℂ)} {o p : ↥Bᶜ} {b : OnePoint ℂ}
    (L : PeripheralLasso B p b) (a : Path o p) : PeripheralLasso B o b :=
  { L with stem := a.trans L.stem }

example {B : Set (OnePoint ℂ)} {o p : ↥Bᶜ} {b : OnePoint ℂ}
    (L : PeripheralLasso B p b) (a : Path o p) :
    (L.prefix a).circle = L.circle := rfl

/-- Conjugating a peripheral class changes its stem, retaining its positive circle.
Source: Hatcher, Algebraic Topology, §1.3, change of base point. -/
theorem PeripheralLasso.conjugate {B : Set (OnePoint ℂ)} {o : ↥Bᶜ} {b : OnePoint ℂ}
    (L : PeripheralLasso B o b) (δ : FundamentalGroup ↥Bᶜ o)
    (h : IsConj (FundamentalGroup.fromPath ⟦L.loop⟧) δ) :
    ∃ M : PeripheralLasso B o b, FundamentalGroup.fromPath ⟦M.loop⟧ = δ := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  obtain ⟨a, ha⟩ := Quotient.exists_rep u.toPath
  refine ⟨L.prefix a.symm, ?_⟩
  change FundamentalGroup.fromPath
    ⟦(a.symm.trans L.stem).trans (L.circle.trans (a.symm.trans L.stem).symm)⟧ = δ
  have hclass : FundamentalGroup.fromPath
      ⟦(a.symm.trans L.stem).trans (L.circle.trans (a.symm.trans L.stem).symm)⟧ =
      u * FundamentalGroup.fromPath ⟦L.loop⟧ * u⁻¹ := by
    rw [Path.trans_symm, Path.symm_symm]
    change FundamentalGroup.fromPath
      ⟦(a.symm.trans L.stem).trans (L.circle.trans (L.stem.symm.trans a))⟧ = _
    rw [show u = FundamentalGroup.fromPath ⟦a⟧ from
      (congrArg FundamentalGroup.fromPath ha).symm]
    change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath
      ⟦a.symm.trans (L.loop.trans a)⟧
    apply congrArg FundamentalGroup.fromPath
    apply Quotient.sound
    exact (Path.Homotopic.trans_assoc a.symm L.stem
      (L.circle.trans (L.stem.symm.trans a))).trans
      ((Path.Homotopic.refl a.symm).hcomp
        ((Path.Homotopic.trans_assoc L.stem (L.circle.trans L.stem.symm) a).trans
          ((Path.Homotopic.refl L.stem).hcomp
            (Path.Homotopic.trans_assoc L.circle L.stem.symm a)))).symm
  exact hclass.trans hu

#print axioms PeripheralLasso.conjugate
end HodgeLean.Foundations.Program.G34Native
