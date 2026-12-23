module

public import HodgeLean.Papers.PapersSupplyDefs

/-! Traces on finite products of vector spaces. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] Classical.decEq

/-- The trace on a finite product is the sum of the traces of its diagonal components.
Source: Mathlib, LinearMap.trace_comp_comm' and LinearMap.sum_single_apply. -/
theorem supplier_trace_pi {k ι : Type*} [Field k] [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)]
    (T : Module.End k (∀ i, M i)) :
    LinearMap.trace k (∀ i, M i) T =
      ∑ i, LinearMap.trace k (M i) ((LinearMap.proj i).comp (T.comp (LinearMap.single k M i))) := by
  classical
  have hid : (∑ i, (LinearMap.single k M i).comp (LinearMap.proj i)) =
      (LinearMap.id : Module.End k (∀ i, M i)) := by
    ext v j
    simp
  calc
    _ = LinearMap.trace k (∀ i, M i)
        (T.comp (∑ i, (LinearMap.single k M i).comp (LinearMap.proj i))) := by
      rw [hid, LinearMap.comp_id]
    _ = ∑ i, LinearMap.trace k (∀ i, M i)
        ((T.comp (LinearMap.single k M i)).comp (LinearMap.proj i)) := by
      change LinearMap.trace k (∀ i, M i)
        (T * (∑ i, (LinearMap.single k M i).comp (LinearMap.proj i))) = _
      rw [Finset.mul_sum, map_sum]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact LinearMap.trace_comp_comm' _ _

end HodgeLean.Foundations.Program.G34Native
