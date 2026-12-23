module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffInclusion

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual natural cutoff inclusion is an isomorphism in every retained degree. -/
theorem naturalCochainCutoffInclusion_f_isIso {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ)
    (p n : ℕ) (hn : p ≤ n) : IsIso ((naturalCochainCutoffInclusion K p).f n) := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsTruncGE := deRhamUpNatCutoffIsTruncGE p
  change IsIso ((HomologicalComplex.stupidTruncInclusion K e).f n)
  have h : e.f (n - p) = n := by change n - p + p = n; omega
  rw [HomologicalComplex.stupidTruncInclusion_f K e h]
  infer_instance

end HodgeLean.Foundations.Motives
