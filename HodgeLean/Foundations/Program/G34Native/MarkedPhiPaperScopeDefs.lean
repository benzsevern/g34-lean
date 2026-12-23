module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPaperBaseDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiFullBasePieces

@[expose] public section

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScope

open MarkedPaperBase (rootPolydisc)

/-- Include the punctured polydisc of radius `r ≤ 1` in the punctured unit polydisc. The
coordinates are not rescaled, so for `r < 1` the image is a proper subset.
Source: B. Severn, weil-qsqrt3 v1.5, §8.1, Lemma 8.2 (TeX lines 475–482), plumbing coordinates
near the boundary point; `MarkedPaperBase.rootPolydisc`. -/
def rootInclusion {n : ℕ} {r : ℝ} (hr : r ≤ 1) :
    C(rootPolydisc n r, boundary_punctured n) where
  toFun w := ⟨w.val, fun k ↦
    show 0 < ‖w.val k‖ ∧ ‖w.val k‖ < 1 from ⟨(w.property k).1, (w.property k).2.trans_le hr⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

example {n : ℕ} {r : ℝ} (hr : r ≤ 1) (w : rootPolydisc n r) :
    (rootInclusion hr w).val = w.val := rfl

/-- A chart piece of the printed full-base atlas whose two endpoints lie in the punctured
polydisc of radius `r`.
Source: B. Severn, weil-qsqrt3 v1.5, §8.1, Lemma 8.2 (TeX lines 475–482);
`MarkedPhiFullBasePieces.piece`. -/
def paperPiece (r : ℝ) : MorphismProperty (FundamentalGroupoid (boundary_punctured 17)) :=
  fun {b d} q ↦ MarkedPhiFullBasePieces.piece q ∧
    b.as.val ∈ rootPolydisc 17 r ∧ d.as.val ∈ rootPolydisc 17 r

example (r : ℝ) {b d : FundamentalGroupoid (boundary_punctured 17)} (q : b ⟶ d)
    (h : paperPiece r q) : MarkedPhiFullBasePieces.piece q := h.1

end HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScope
