module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.GeneralChevalleyWeil
public import HodgeLean.Foundations.Library.Representation.CoinducedMultiplicity
public import HodgeLean.Foundations.Library.Representation.CoinducedFixedCount
public import HodgeLean.Foundations.Library.Representation.SupplierStandardCyclicMarking
public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsDefs
public import HodgeLean.Foundations.Program.PrymSelectedRealizationCharactersInterfaces
public import HodgeLean.Papers.PapersSupplyDefs

@[expose] public section

noncomputable section

open CategoryTheory HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native
open scoped Manifold ContDiff

namespace HodgeLean.Papers

set_option maxHeartbeats 400000 in
theorem papersExps_card_add_trivial_returns_aux {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (papersExps H (supplierStandardCyclicMarking H χ) g).card +
      Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        χ (papersLocalMonodromy H g q) = 1} =
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) := by
  classical
  let : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
    Fintype.ofFinite _
  have key : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)),
      Multiplicative.toAdd (supplierStandardCyclicMarking H χ (papersLocalMonodromy H g q)) ≠ 0 ↔
        ¬ χ (papersLocalMonodromy H g q) = 1 := by
    intro q
    rw [not_iff_not, toAdd_eq_zero, ← MonoidHom.mem_ker, supplierStandardCyclicMarking_kernel,
      MonoidHom.mem_ker]
  have hcard : (papersExps H (supplierStandardCyclicMarking H χ) g).card =
      (Finset.univ.filter fun q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) =>
        ¬ χ (papersLocalMonodromy H g q) = 1).card := by
    rw [papersExps, Multiset.filter_map, Multiset.card_map]
    rw [← Finset.filter_val, Finset.card_val]
    exact congrArg Finset.card (Finset.filter_congr fun q _ => key q)
  rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm]
  exact Finset.card_filter_add_card_filter_not _

end HodgeLean.Papers

namespace HodgeLean.Papers.G34

open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace MarkedLocalCountProofs

/-- The exponent list of a tuple has one block per entry. -/
theorem papersExpsTuple_card {G : Type*} [Group G] [Finite G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (gs : List G) :
    ((papersExpsTuple H χ gs).card : ℤ) = (gs.map fun g => ((papersExps H χ g).card : ℤ)).sum := by
  induction gs with
  | nil => simp [papersExpsTuple]
  | cons g gs ih =>
    simp only [papersExpsTuple, List.map_cons, List.sum_cons, Multiset.card_add,
      Nat.cast_add] at ih ⊢
    rw [ih]

set_option maxHeartbeats 400000 in
/-- Statement 1 of `CoinducedFixedCount` with the trivial returns counted by the exponents. -/
theorem finrank_range_coind_line_sub_one_eq_exps {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (Module.finrank ℂ (LinearMap.range (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)) : ℤ) =
      (Nat.card (G ⧸ H) : ℤ) -
        (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) : ℤ) +
        ((papersExps H (supplierStandardCyclicMarking H χ) g).card : ℤ) := by
  rw [finrank_range_coind_line_sub_one]
  have h := papersExps_card_add_trivial_returns_aux H χ g
  have h' : ((papersExps H (supplierStandardCyclicMarking H χ) g).card : ℤ) +
      (Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        χ (papersLocalMonodromy H g q) = 1} : ℤ) =
      (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) : ℤ) := by
    exact_mod_cast h
  change _ - (Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
    χ (papersLocalMonodromy H g q) = 1} : ℤ) = _
  omega

/-- The length of the exponent list of a tuple `List.ofFn f` is the sum of the block sizes. -/
theorem papersExpsList_ofFn_length {G : Type*} [Group G] [Finite G] {m n : ℕ}
    (H : Subgroup G) (χ : H →* Multiplicative (ZMod m)) (f : Fin n → G) :
    ((papersExpsList H χ (List.ofFn f)).length : ℤ) = ∑ i, ((papersExps H χ (f i)).card : ℤ) := by
  rw [papersExpsList, Multiset.length_toList, Multiset.card_map, papersExpsTuple_card,
    List.map_ofFn, List.sum_ofFn]
  rfl

set_option maxHeartbeats 400000 in
/-- Unit 6 at a marked cover: the multiplicity is the dimension of the `G`-maps out of `Ind χ`. -/
theorem rank_eq_finrank_intertwining_coind (s : PrintedCoverIndex) (b : Fin expansion.size) :
    rank s b = Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.coind (expansion.subgroup b).subtype
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (expansion.character b))))
      (markedPeriodFDRep s).ρ) :=
  (rfd_finrank_eigen_eq_papersMult (markedPeriodFDRep s) (expansion.subgroup b)
    (expansion.character b)).symm.trans
    ((rfd_linIntertwiningEquiv (markedPeriodFDRep s) (expansion.subgroup b)
      (expansion.character b)).finrank_eq.symm.trans
      (finrank_intertwining_res_line_eq_coind (expansion.subgroup b) (expansion.character b)
        (markedPeriodFDRep s).ρ))

set_option maxHeartbeats 400000 in
/-- `G`-maps into the marked period representation are the `b4_HomG` maps into the period
space of the cover. -/
theorem finrank_intertwining_markedPeriod (s : PrintedCoverIndex) {V : Type} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ PrintedReflectionGroup V) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ (markedPeriodFDRep s).ρ) =
      Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ
        (C := (markedPrintedGeometricPrymFamily.cover s).C) g) ⊤) := by
  apply LinearEquiv.finrank_eq
  exact
    { toFun := fun f ↦ ⟨f.toLinearMap, fun _ ↦ Submodule.mem_top, fun g v ↦
      (Representation.IntertwiningMap.isIntertwining ρ (markedPeriodFDRep s).ρ f g v :)⟩
      invFun := fun f ↦ ⟨f.val, fun g ↦ LinearMap.ext (f.property.2 g)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

set_option maxHeartbeats 400000 in
/-- Chevalley–Weil for `Ind χ` at a marked cover, with `dim Ind χ = [G : H]` and
`(Ind χ)^G = 0` for `χ ≠ 1`. -/
theorem rank_eq_sum_coind_ranks (s : PrintedCoverIndex) (b : support) :
    (rank s b : ℤ) =
      (∑ i, (Module.finrank ℂ (LinearMap.range
        (Representation.coind (expansion.subgroup b).subtype
          ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp (expansion.character b)))
            ((markedPrintedGeometricPrymFamily.cover s).root i) - LinearMap.id)) : ℤ)) -
        2 * (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) := by
  have hχ : expansion.character b ≠ 1 := by
    intro h1
    have h3 : 3 ≤ orderOf (expansion.character b) := ((Finset.mem_filter.mp b.property).2).2.1
    rw [h1, orderOf_one] at h3
    omega
  have hinv : Module.finrank ℂ (Representation.coind (expansion.subgroup b).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (expansion.character b)))).invariants = 0 := by
    rw [coind_line_invariants_eq_bot _ _ hχ, finrank_bot]
  have hdim := finrank_coindV_line (expansion.subgroup b) (expansion.character b)
  have hr := (rank_eq_finrank_intertwining_coind s b).trans
    (finrank_intertwining_markedPeriod s _)
  have h := GaloisCurveCover.top_multiplicity_general (markedPrintedGeometricPrymFamily.cover s)
    (Representation.coind (expansion.subgroup b).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (expansion.character b))))
  have hr' : (rank s b : ℤ) = _ := congrArg (Nat.cast : ℕ → ℤ) hr
  have hinv' := congrArg (Nat.cast : ℕ → ℤ) hinv
  have hdim' := congrArg (Nat.cast : ℕ → ℤ) hdim
  omega

end MarkedLocalCountProofs

set_option maxHeartbeats 400000 in
theorem marked_hLocal_aux (s : PrintedCoverIndex) (b : support) :
    (rank s b : ℤ) + 2 * (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) =
      ((List.ofFn (markedPrintedGeometricPrymFamily.cover s).root).length : ℤ) *
          (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) -
        ((List.ofFn (markedPrintedGeometricPrymFamily.cover s).root).map fun g =>
          (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g)
            (PrintedReflectionGroup ⧸ expansion.subgroup b))) : ℤ)).sum +
        (papersExpsList (expansion.subgroup b)
          (supplierStandardCyclicMarking (expansion.subgroup b) (expansion.character b))
          (List.ofFn (markedPrintedGeometricPrymFamily.cover s).root)).length := by
  rw [MarkedLocalCountProofs.papersExpsList_ofFn_length, List.length_ofFn, List.map_ofFn,
    List.sum_ofFn, MarkedLocalCountProofs.rank_eq_sum_coind_ranks]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin _))) rfl fun i _ =>
    MarkedLocalCountProofs.finrank_range_coind_line_sub_one_eq_exps (expansion.subgroup b)
      (expansion.character b) ((markedPrintedGeometricPrymFamily.cover s).root i)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Function.comp_apply]
  ring

end HodgeLean.Papers.G34
