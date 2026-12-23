module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicParameters

@[expose] public section

/-! # The eight retained Appendix A cocycles -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Scalar values of the eight printed cocycles, in the order b₁,…,b₈.
Source: G34 v1.5, Appendix A, the paragraph "The basis" and its table. -/
def printedParabolicLambda : (Fin 4 ⊕ Fin 4) → Fin 20 → ParabolicK
  | Sum.inl k, i => if i.val / 2 = k.val then 1 else 0
  | Sum.inr k, i =>
    let w := g34b_ω
    ![![1,0,0,0,0,0,0,0,0,1+w,0,1,0,0,0,-1-w,0,0,0,-1+w],
      ![0,0,1,0,0,0,0,0,0,1+w,0,2/3-2/3*w,0,-1,0,-2/3-1/3*w,0,0,0,1+2*w],
      ![0,0,0,0,1,0,0,0,0,-1/3-2/3*w,0,-2/3-1/3*w,0,1+w,0,0,0,1+w,0,-w],
      ![0,0,0,0,0,0,1,0,0,1+w,0,1,0,-2-w,0,-1-w,0,0,0,3*w]] k i

/-- The signed values Qᵢuᵢ for this paired tuple.
Source: G34 v1.5, Lemma 7.2 and Appendix A, Q₂ₖ₋₁=1, Q₂ₖ=sₖ. -/
def parabolicSignedValues (a : Fin 20 → ParabolicK) (i : Fin 20) : Fin 6 → ParabolicK :=
  (if i.val % 2 = 0 then a i else -a i) • parabolicRootAt i

/-- Prefix transport is exactly the alternating root-line value.
Source: G34 v1.5, Lemma 7.2 and the paired tuple in Appendix A. -/
theorem parabolicParameters_Qc (a : Fin 20 → ParabolicK) (i : Fin 20) :
    pc_Q printedParabolicTuple i *ᵥ pc_c printedParabolicTuple (parabolicParameters a) i =
      parabolicSignedValues a i := by
  rw [parabolicParameters_c, printedParabolicTuple_prefix]
  unfold parabolicSignedValues parabolicValues
  split_ifs with hi
  · rw [Matrix.one_mulVec]
  · change g34h_refl g34b_ω _ *ᵥ (a i • g34h_root g34b_ω _) = _
    rw [Matrix.mulVec_smul, parabolic_reflection_root]
    simp only [smul_neg, neg_smul]
    rfl

/-- The sphere relation for scalar parameters agrees with the cocycle relation.
Source: G34 v1.5, Lemma 7.2, Σ Qᵢcᵢ=0. -/
theorem parabolicParameters_relation (a : Fin 20 → ParabolicK) :
    pc_relation printedParabolicTuple (parabolicParameters a) =
      ∑ i, parabolicSignedValues a i := by
  change (∑ i, pc_Q printedParabolicTuple i *ᵥ
    pc_c printedParabolicTuple (parabolicParameters a) i) = _
  simp only [parabolicParameters_Qc]

/-- Each printed cocycle satisfies the sphere relation, in root-line coordinates.
Source: G34 v1.5, Appendix A, immediately following the basis table. -/
theorem printedParabolicLambda_relation (k : Fin 4 ⊕ Fin 4) :
    ∑ i, parabolicSignedValues (printedParabolicLambda k) i = 0 := by
  revert k
  decide +kernel

/-- The actual parameter representative of each printed cocycle belongs to Z.
Source: G34 v1.5, Appendix A; `printedParabolicLambda_relation`. -/
theorem printedParabolicParameters_mem (k : Fin 4 ⊕ Fin 4) :
    parabolicParameters (printedParabolicLambda k) ∈ pc_Z printedParabolicTuple := by
  rw [pc_Z, LinearMap.mem_ker, parabolicParameters_relation,
    printedParabolicLambda_relation]

/-- The eight classes in the existing parabolic quotient, with the printed representatives.
Source: G34 v1.5, Appendix A, b₁,…,b₈. -/
def printedParabolicCocycle (k : Fin 4 ⊕ Fin 4) : pc_Vpar printedParabolicTuple :=
  Submodule.Quotient.mk ⟨_, printedParabolicParameters_mem k⟩

#print axioms parabolicParameters_Qc
#print axioms parabolicParameters_relation
#print axioms printedParabolicParameters_mem
#print axioms printedParabolicLambda_relation
end HodgeLean.Foundations.Program.G34Native
