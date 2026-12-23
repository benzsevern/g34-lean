module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSplitting
public import HodgeLean.Foundations.Program.G34Native.PeripheralUpperPathHomotopy

@[expose] public section

/-! # Replacing the upper part of an adjacent pair of paths -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A replacement between the two split endpoints gives the corresponding based
adjacent-loop homotopy, retaining its orientation. -/
theorem peripheral_split_adjacent_loop {X : Type} [TopologicalSpace X]
    {x y p q : X} (P Q : Path x y) (lP : Path x p) (uP : Path p y)
    (lQ : Path x q) (uQ : Path q y) (d : Path p q)
    (hP : (lP.trans uP).Homotopic P) (hQ : (lQ.trans uQ).Homotopic Q)
    (hd : (uP.trans uQ.symm).Homotopic d) :
    (P.trans Q.symm).Homotopic ((lP.trans d).trans lQ.symm) := by
  have H := hP.symm.hcomp hQ.symm.symm₂
  rw [Path.trans_symm] at H
  apply H.trans
  apply (Path.Homotopic.trans_assoc lP uP (uQ.symm.trans lQ.symm)).trans
  apply ((Path.Homotopic.refl lP).hcomp
    (Path.Homotopic.trans_assoc uP uQ.symm lQ.symm).symm).trans
  apply (Path.Homotopic.trans_assoc lP (uP.trans uQ.symm) lQ.symm).symm.trans
  exact ((Path.Homotopic.refl lP).hcomp hd).hcomp (Path.Homotopic.refl lQ.symm)

/-- The positive upper strip contains a connecting path with all its literal inequalities.
Source: `RiemannRochTop_punctured_cut_charts_contractible`. -/
theorem peripheral_upper_strip_path (A : Set ℂ) (hA : A.Finite) (a : ℂ) (w : ℝ)
    (hw : 0 < w) (hiso : ∀ b ∈ A, |b.re - a.re| < w → b = a)
    (p q : {z : ℂ // z ∉ A})
    (hp : |(p : ℂ).re - a.re| < w ∧ a.im < (p : ℂ).im)
    (hq : |(q : ℂ).re - a.re| < w ∧ a.im < (q : ℂ).im) :
    ∃ d : Path p q, ∀ t, |(d t : ℂ).re - a.re| < w ∧ a.im < (d t : ℂ).im := by
  let V := {z : {z : ℂ // z ∉ A} // |(z : ℂ).re - a.re| < w ∧ a.im < (z : ℂ).im}
  letI : ContractibleSpace V :=
    (RiemannRochTop_punctured_cut_charts_contractible A hA a w hw hiso).2.1
  let P := PathConnectedSpace.somePath (⟨p, hp⟩ : V) (⟨q, hq⟩ : V)
  exact ⟨P.map continuous_subtype_val, fun t => (P t).2⟩

#print axioms peripheral_split_adjacent_loop
#print axioms peripheral_upper_strip_path
end HodgeLean.Foundations.Program.G34Native
