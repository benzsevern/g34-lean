module

public import HodgeLean.Papers.PapersSupplyDefs

/-! The common-eigenvector construction for commuting action operators. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

universe u v w

/-- A commuting family of endomorphisms on a nonzero finite-dimensional space over an
 algebraically closed field has a common eigenvector.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(simultaneous weight vectors); induction on the dimension of an invariant eigenspace. -/
theorem supplier_common_eigenvector {k : Type u} [Field k] [IsAlgClosed k]
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    {ι : Type w} (f : ι → Module.End k V) (hcomm : ∀ i j, Commute (f i) (f j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : k, f i v = c • v := by
  classical
  have step : ∀ n : ℕ, ∀ (W : Type v) [AddCommGroup W] [Module k W]
      [FiniteDimensional k W] [Nontrivial W], Module.finrank k W = n →
      ∀ (fs : ι → Module.End k W), (∀ i j, Commute (fs i) (fs j)) →
        ∃ v : W, v ≠ 0 ∧ ∀ i, ∃ c : k, fs i v = c • v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ _ _ _ hdim fs hc
      by_cases hs : ∀ i, ∃ c : k, fs i = c • LinearMap.id
      · obtain ⟨v, hv⟩ := exists_ne (0 : W)
        refine ⟨v, hv, ?_⟩
        intro i
        obtain ⟨c, hci⟩ := hs i
        refine ⟨c, ?_⟩
        rw [hci]
        rfl
      · obtain ⟨i, hi⟩ := not_forall.mp hs
        obtain ⟨μ, hμ⟩ := (fs i).exists_eigenvalue
        let E : Submodule k W := (fs i).eigenspace μ
        have hEn : E ≠ ⊥ := hμ
        have hEt : E ≠ ⊤ := by
          intro ht
          apply hi
          refine ⟨μ, ?_⟩
          ext v
          apply Module.End.mem_eigenspace_iff.mp
          change v ∈ E
          rw [ht]
          trivial
        let _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hEn
        have hlt : Module.finrank k E < n := by
          rw [← hdim]
          exact Submodule.finrank_lt hEt
        have hpres (j : ι) : ∀ v ∈ E, fs j v ∈ E := by
          intro v hv
          apply Module.End.mem_eigenspace_iff.mpr
          have hev := Module.End.mem_eigenspace_iff.mp hv
          calc
            fs i (fs j v) = fs j (fs i v) := congrArg (fun T : Module.End k W => T v) (hc i j).eq
            _ = μ • fs j v := by rw [hev, map_smul]
        let fs' : ι → Module.End k E := fun j => (fs j).restrict (hpres j)
        have hc' : ∀ j l, Commute (fs' j) (fs' l) := by
          intro j l
          apply LinearMap.ext
          intro v
          apply Subtype.ext
          exact congrArg (fun T : Module.End k W => T v.val) (hc j l).eq
        obtain ⟨v, hv, hvec⟩ := ih (Module.finrank k E) hlt E rfl fs' hc'
        refine ⟨v.val, ?_, ?_⟩
        · intro hz
          exact hv (Subtype.ext hz)
        · intro j
          obtain ⟨c, hcv⟩ := hvec j
          exact ⟨c, congrArg Subtype.val hcv⟩
  exact step (Module.finrank k V) V rfl f hcomm

end HodgeLean.Foundations.Program.G34Native
