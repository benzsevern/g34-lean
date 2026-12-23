module

public import HodgeLean.Foundations.Library.Representation.OccurringDeterminant
public import HodgeLean.Foundations.Library.Representation.OccurringBrauerCoordinates
public import HodgeLean.Foundations.Library.Representation.InvolutionProducts
public import HodgeLean.Foundations.Library.Representation.SupplierDeterminant

@[expose] public section

/-! # The determinant formula in the actual occurring pair orientation -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations
open Program.G34Native
attribute [local instance] Classical.decEq Fintype.ofFinite
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The subgroup determinant uses the occurring nonreal pairs in their retained orientation
and every occurring quaternionic coordinate. Absent constituents contribute exactly one.
Source: G34 v1.5, §4.2; Serre, §§2.6, 7.1, 13.2; `occurring_eigen_determinant`. -/
theorem occurringCharacter_induced_determinant
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hωalt : ω.IsAlt)
    (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (s : OccurringCharacterIndex ρ)
    (H : Subgroup G) (χ : H →* ℂˣ)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) :
    LinearMap.det (rfd_eigenAct ρ H χ u hu) =
      supplierCharacterValue (occurringPairRep ρ ω hω hωG s)
        (occurringQuaternionicRep ρ) ρ u hu
        (papersA (occurringPairRep ρ ω hω hωG s)
          (occurringPairConjugateRep ρ ω hω hωG s)
          (occurringQuaternionicRep ρ) H χ) := by
  classical
  let c := occurringCharacterConjugate ρ ω hω hωG
  let τ := occurringPairRep ρ ω hω hωG s
  let τbar := occurringPairConjugateRep ρ ω hω hωG s
  let η := occurringQuaternionicRep ρ
  let f : OccurringCharacterIndex ρ → ℂ := fun i =>
    rfd_det (simpleCharacterRep G i.val) ρ u hu ^ papersMult H (simpleCharacterRep G i.val) χ
  have hp (i : OccurringNonrealIndex ρ ω hω hωG s) :
      rfd_det (τbar i) ρ u hu * rfd_det (τ i) ρ u hu = 1 := by
    apply rfd_det_mul_dual ρ ω hω hωG _ _ (inferInstanceAs (Simple (simpleCharacterRep G i.val.val))) _ u hu huω
    intro g
    change (simpleCharacterRep G (simpleCharacterConjugate G i.val.val)).character g =
      star ((simpleCharacterRep G i.val.val).character g)
    rw [simpleCharacterRep_character, simpleCharacterRep_character]
    rfl
  have hqfixed (i : OccurringQuaternionicIndex ρ) : c i.val = i.val := by
    apply Subtype.ext
    apply (simpleCharacterConjugate_fixed_iff G i.val.val).mpr
    rw [i.property]
    norm_num
  let e : OccurringQuaternionicIndex ρ → {i : OccurringCharacterIndex ρ // c i = i} :=
    fun i => ⟨i.val, hqfixed i⟩
  have he : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    exact congrArg (fun x : {i : OccurringCharacterIndex ρ // c i = i} => x.val) h
  have hq (i : OccurringQuaternionicIndex ρ) : rfd_det (η i) ρ u hu ^ 2 = 1 := by
    rw [sq]
    apply rfd_det_mul_dual ρ ω hω hωG _ _ (inferInstanceAs (Simple (simpleCharacterRep G i.val.val))) _ u hu huω
    intro g
    have h := congrFun (congrArg Subtype.val (congrArg Subtype.val (hqfixed i))) g
    change star (i.val.val.val g) = i.val.val.val g at h
    simpa only [η, occurringQuaternionicRep, simpleCharacterRep_character] using h.symm
  have hfixed :
      (∏ i : {i : OccurringCharacterIndex ρ // c i = i}, f i.val) =
      ∏ i : OccurringQuaternionicIndex ρ,
        rfd_det (η i) ρ u hu ^ (papersMult H (η i) χ : ZMod 2).val := by
    symm
    refine Fintype.prod_of_injective e he _ _ ?_ ?_
    · intro i hi
      have hi' : rfd_indicator (simpleCharacterRep G i.val.val) ≠ -1 := by
        intro hh
        exact hi ⟨⟨i.val, hh⟩, Subtype.ext rfl⟩
      have hself : simpleCharacterConjugate G i.val.val = i.val.val :=
        congrArg Subtype.val i.property
      have horth := (simpleCharacter_fixed_types G i.val.val hself).resolve_left hi'
      change rfd_det (simpleCharacterRep G i.val.val) ρ u hu ^
        papersMult H (simpleCharacterRep G i.val.val) χ = 1
      rw [rfd_det_orthogonal ρ ω hω hωalt hωG _ inferInstance horth u hu huω, one_pow]
    · intro i
      change rfd_det (η i) ρ u hu ^ (papersMult H (η i) χ : ZMod 2).val =
        rfd_det (η i) ρ u hu ^ papersMult H (η i) χ
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.mod_add_div (papersMult H (η i) χ) 2,
        pow_add, pow_mul, hq i, one_pow, mul_one]
  rw [occurring_eigen_determinant]
  change (∏ i, f i) = _
  rw [involution_oriented_product c (occurringCharacterConjugate_involutive ρ ω hω hωG) s]
  rw [hfixed]
  change ((∏ i, rfd_det (τ i) ρ u hu ^ papersMult H (τ i) χ) *
    ∏ i, rfd_det (τbar i) ρ u hu ^ papersMult H (τbar i) χ) * _ = _
  unfold supplierCharacterValue
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change rfd_det (τ i) ρ u hu ^ papersMult H (τ i) χ *
    rfd_det (τbar i) ρ u hu ^ papersMult H (τbar i) χ =
    rfd_det (τ i) ρ u hu ^ ((papersMult H (τ i) χ : ℤ) - papersMult H (τbar i) χ)
  rw [zpow_sub₀ (right_ne_zero_of_mul_eq_one (hp i)), zpow_natCast,
    zpow_natCast, div_eq_mul_inv, eq_inv_of_mul_eq_one_left (hp i), inv_pow]

end HodgeLean.Foundations
