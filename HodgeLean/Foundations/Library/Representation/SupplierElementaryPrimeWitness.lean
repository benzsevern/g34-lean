module

public import HodgeLean.Foundations.Library.Representation.SupplierElementaryCharacterLattice
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import HodgeLean.Foundations.Library.Representation.SupplierCentralizerSection

@[expose] public section

/-! Prime-local elementary subgroup witnesses in the cyclotomic coefficient span. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- For each prime the elementary induced span over the cyclotomic integers contains a
 natural-valued function all of whose values are prime to that prime.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18
(the p-section indicator construction); Isaacs, Character Theory of Finite Groups, Chapter 8. -/
theorem supplier_elementary_prime_witness_aux {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (ζ : k) (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (p : ℕ) (hp : p.Prime) :
    ∃ f : G → ℕ, (∀ g, ¬ p ∣ f g) ∧
      (fun g => (f g : k)) ∈ Submodule.span (Algebra.adjoin ℤ ({ζ} : Set k)).toSubring
        (supplierElementaryCharacterLattice k G : Set (G → k)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let I := {c : ConjClasses G // ∃ s : G, ¬ p ∣ orderOf s ∧ ConjClasses.mk s = c}
  letI : Fintype I := Fintype.ofFinite I
  let s : I → G := fun i => Classical.choose i.property
  have hs (i : I) : ¬ p ∣ orderOf (s i) := (Classical.choose_spec i.property).1
  have hmk (i : I) : ConjClasses.mk (s i) = i.val :=
    (Classical.choose_spec i.property).2
  let P (i : I) : Sylow p (Subgroup.centralizer ({s i} : Set G)) :=
    Classical.choice inferInstance
  let F (i : I) : G → ℕ := supplierCentralizerSectionNat p hp (s i) (hs i) (P i)
  let r (g : G) : I := ⟨ConjClasses.mk (supplierPrimeFreePart p hp g),
    supplierPrimeFreePart p hp g, supplier_primeFreePart_not_dvd_order p hp g, rfl⟩
  refine ⟨fun g => ∑ i : I, F i g, ?_, ?_⟩
  · intro g
    change ¬ p ∣ ∑ i : I, F i g
    have hz (i : I) (hi : i ≠ r g) : F i g = 0 := by
      apply supplier_centralizerSectionNat_eq_zero
      intro hc
      apply hi
      apply Subtype.ext
      exact (hmk i).symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr hc).symm
    have he : (∑ i : I, F i g) = F (r g) g := by
      apply Finset.sum_eq_single (r g)
      · intro i _ hi
        exact hz i hi
      · simp
    rw [he]
    have hc : IsConj (supplierPrimeFreePart p hp g) (s (r g)) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (hmk (r g)).symm
    obtain ⟨y, hy⟩ := isConj_iff.mp hc
    have hn := supplier_centralizerSectionNat_not_dvd p hp (s (r g)) (hs (r g))
      (P (r g)) (y * g * y⁻¹) (by
        rw [(supplier_primeParts_conjugate p hp y g).1]
        exact hy)
    rw [supplier_centralizerSectionNat_conjugate] at hn
    exact hn
  · have he : (fun g => ((∑ i : I, F i g : ℕ) : k)) =
        ∑ i : I, (fun g => (F i g : k)) := by
      funext g
      simp only [Nat.cast_sum, Finset.sum_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact supplier_centralizerSectionNat_mem ζ hζ p hp (s i) (hs i) (P i)

end HodgeLean.Foundations.Program.G34Native
