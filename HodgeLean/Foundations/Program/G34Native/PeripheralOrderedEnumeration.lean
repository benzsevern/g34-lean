module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort

@[expose] public section

/-! # Uniqueness of a finite increasing coordinate enumeration -/
set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- Two increasing enumerations of the same finite coordinate set agree at every index. -/
theorem peripheral_ordered_enumeration_unique {ι α : Type} [LinearOrder α] {m : ℕ}
    (f g : Fin m ≃ ι) (k : ι → α) (hk : Function.Injective k)
    (hf : StrictMono (fun i => k (f i))) (hg : StrictMono (fun i => k (g i))) : f = g := by
  classical
  have hp : (List.ofFn f).Perm (List.ofFn g) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr f.injective)
      (List.nodup_ofFn.mpr g.injective)).mpr
    intro x
    constructor
    · intro _
      exact List.mem_ofFn.mpr ⟨g.symm x, g.apply_symm_apply x⟩
    · intro _
      exact List.mem_ofFn.mpr ⟨f.symm x, f.apply_symm_apply x⟩
  have hp' : (List.ofFn (fun i => k (f i))).Perm (List.ofFn (fun i => k (g i))) := by
    simpa only [List.map_ofFn, Function.comp_def] using hp.map k
  have hpf : (List.ofFn (fun i => k (f i))).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr (fun _ _ h => (hf h).le)
  have hpg : (List.ofFn (fun i => k (g i))).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr (fun _ _ h => (hg h).le)
  have heq := List.Perm.eq_of_pairwise' hpf hpg hp'
  have hfun := List.ofFn_injective heq
  ext i
  exact hk (congrFun hfun i)

#print axioms peripheral_ordered_enumeration_unique
end HodgeLean.Foundations.Program.G34Native
