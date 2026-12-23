module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SignedIdentity
public import HodgeLean.Papers.G34.Assembly.Prop46TailWeightsProofs
public import HodgeLean.Foundations.Library.Representation.OccurringSignedDeterminant

/-! # The head determinant balance (h46 unit HF-4.10)

HF-4.10 is `Prop46.headDet_balance_conj`, the balance on the line `W.Vs = det M_σ̄` (character
`-e_σ`): for `u` in Milne's group of the actual marked Jacobian, the determinant of `u` on the
multiplicity space of the conjugate `σ̄` of the printed constituent `σ` of `ρ_J s` is the
product, over the ordered tails `j`, of the determinants of `u` on the eigenspaces of the
copies' subgroups at the exponent `-sign (weight j) ∈ (ℤ/m)ˣ` (the exponent of HF-4.8,
`Prop46.tailWeight`, at the flipped frame).

`Prop46.headDet_balance` and `Prop46.tailDet_ne_zero` are σ-line helpers: the same balance on
the other line `det M_σ = W.Vsbar` (character `+e_σ`, exponent `sign (weight j)`). They are a
step in the proof of `headDet_balance_conj` and are not tied to HF-4.8 or HF-4.10.

Route: `occurring_signed_eigen_determinant_certificate` with the signed identity HF-4.9
(`Prop46.signedIdentity`), the form `ω s` of HF-4.6 and its deck invariance HF-4.6a, gives the
determinant as a product over `SignedCopies support weight` with inverses at negative weights. The
ordering `markedOrderedComplementEquiv` reindexes it over the tails (the σ-line helper
`headDet_balance`). At a negative weight, where the σ-line sign is `-1`, the exponent
`(-1 : (ℤ/m)ˣ).val` is `m - 1`, and `χ^{m-1} χ = 1`, so the invariant form pairs `E_{χ^{m-1}}`
perfectly with `E_χ` and `det(u | E_{χ^{m-1}}) = det(u | E_χ)⁻¹`
(`Prop46HeadBalance.det_eigenAct_mul_eq_one`, by `rfd_det_mul_of_pairing`). The pair determinant
`det(u | M_σ) det(u | M_σ̄) = 1` and `neg_signed_eigen_det` then give the balance on `W.Vs`
(`headDet_balance_conj`).

Scope: the balance only. Nothing about the head weight (HF-4.7c) is claimed; HF-4.11 combines
the three. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46HeadBalance

set_option maxHeartbeats 400000 in
/-- For characters `χ₁`, `χ₂` of a finite subgroup with `χ₁ χ₂ = 1`, a nondegenerate invariant form
pairs the eigenspaces `E_{χ₁}` and `E_{χ₂}` perfectly, so a centralizing form-preserving `u` has
`det(u | E_{χ₁}) det(u | E_{χ₂}) = 1`. Source: Serre, *Linear Representations of Finite Groups*
(1977), §1.3 (invariant forms) and §2.6 (projection onto an isotypic component), citation not
checked against the text; `rfd_det_mul_of_pairing`, `Prop46TailWeightsProofs.eigen_pairing_left`. -/
public theorem det_eigenAct_mul_eq_one {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (H : Subgroup G) [Fintype H] (χ₁ χ₂ : H →* ℂˣ)
    (hχ : ∀ h, ((χ₁ h : ℂˣ) : ℂ) * ((χ₂ h : ℂˣ) : ℂ) = 1)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) :
    LinearMap.det (rfd_eigenAct ρ H χ₁ u hu) * LinearMap.det (rfd_eigenAct ρ H χ₂ u hu) = 1 := by
  refine rfd_det_mul_of_pairing (ω.domRestrict₁₂ (rfd_eigen ρ H χ₁) (rfd_eigen ρ H χ₂))
    (fun a ha => ?_) (fun b hb => ?_) _ _ (fun a b => huω a b)
  · exact Subtype.ext (Prop46TailWeightsProofs.eigen_pairing_left ρ ω hω.1 hinv H χ₁ χ₂ hχ a.2
      fun y hy => ha ⟨y, hy⟩)
  · refine Subtype.ext (Prop46TailWeightsProofs.eigen_pairing_left ρ ω.flip hω.2
      (fun g x y => hinv g y x) H χ₂ χ₁ (fun h => by rw [mul_comm]; exact hχ h) b.2
      fun y hy => ?_)
    exact hb ⟨y, hy⟩

set_option maxHeartbeats 400000 in
/-- A centralizing form-preserving `u` has nonzero determinant on every eigenspace `E_χ` of a finite
subgroup: pair `E_χ` with `E_{χ⁻¹}`. Source: Serre, *Linear Representations of Finite Groups*
(1977), §1.3, citation not checked against the text; `det_eigenAct_mul_eq_one`. -/
public theorem det_eigenAct_ne_zero {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) :
    LinearMap.det (rfd_eigenAct ρ H χ u hu) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (det_eigenAct_mul_eq_one ρ ω hω hinv H χ χ⁻¹ (fun h => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _)])
    u hu huω)

set_option maxHeartbeats 400000 in
/-- The σ-line signed exponent `sign w` on one copy: at a nonnegative weight the exponent `1` gives
`det(u | E_χ)`; at a negative weight the exponent `(-1 : (ℤ/m)ˣ).val` gives `det(u | E_χ)⁻¹`,
since `χ^{(-1).val} χ = χ^m = 1` and the invariant form pairs the two eigenspaces.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`Z_i` has character
`-a(χ_i^{t_i})`), TeX line 298 of weil-qsqrt3-v1.5.tex (checked
against source); `det_eigenAct_mul_eq_one`. -/
public theorem signed_eigen_det {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) {m : ℕ} (hm : 1 < m)
    (hχm : ∀ h, ((χ h : ℂˣ) : ℂ) ^ m = 1)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) (w : ℤ) :
    LinearMap.det (rfd_eigenAct ρ H
        (χ ^ ((if 0 ≤ w then 1 else -1 : (ZMod m)ˣ) : ZMod m).val) u hu) =
      if 0 ≤ w then LinearMap.det (rfd_eigenAct ρ H χ u hu) else
        (LinearMap.det (rfd_eigenAct ρ H χ u hu))⁻¹ := by
  haveI : Fact (1 < m) := ⟨hm⟩
  haveI : NeZero m := ⟨by omega⟩
  by_cases hw : 0 ≤ w
  · have e1 : ((if 0 ≤ w then 1 else -1 : (ZMod m)ˣ) : ZMod m).val = 1 := by
      rw [if_pos hw, Units.val_one, ZMod.val_one]
    rw [e1, pow_one, if_pos hw]
  · have e1 : ((if 0 ≤ w then 1 else -1 : (ZMod m)ˣ) : ZMod m).val =
        ((-1 : (ZMod m)ˣ) : ZMod m).val := by
      rw [if_neg hw]
    rw [e1, if_neg hw]
    refine eq_inv_of_mul_eq_one_left ?_
    refine det_eigenAct_mul_eq_one ρ ω hω hinv H _ χ (fun h => ?_) u hu huω
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← pow_succ]
    have hdvd : m ∣ ((-1 : (ZMod m)ˣ) : ZMod m).val + 1 := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, Nat.cast_one,
        neg_add_cancel]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, hχm, one_pow]

set_option maxHeartbeats 400000 in
/-- The opposite signed exponent: `det(u | E_{χ^{(-t).val}})` is the inverse of
`det(u | E_{χ^{t.val}})` for the sign `t = sign w ∈ (ℤ/m)ˣ`, by `signed_eigen_det` at both signs.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, proof (`t_i = sign n_i` for the
eigenline of character `ξ = Σ n_i a(χ_i)`, applied to `-e_σ = Σ (-n_i) a(χ_i)`), TeX lines 288 and
298 of weil-qsqrt3-v1.5.tex (checked against source); `signed_eigen_det`. -/
public theorem neg_signed_eigen_det {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) {m : ℕ} (hm : 1 < m)
    (hχm : ∀ h, ((χ h : ℂˣ) : ℂ) ^ m = 1)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) (w : ℤ) :
    LinearMap.det (rfd_eigenAct ρ H
        (χ ^ ((if 0 ≤ w then -1 else 1 : (ZMod m)ˣ) : ZMod m).val) u hu) =
      (LinearMap.det (rfd_eigenAct ρ H
        (χ ^ ((if 0 ≤ w then 1 else -1 : (ZMod m)ˣ) : ZMod m).val) u hu))⁻¹ := by
  haveI : Fact (1 < m) := ⟨hm⟩
  have key := signed_eigen_det ρ ω hω hinv H χ hm hχm u hu huω (-1)
  have hn : ¬ (0 : ℤ) ≤ -1 := by norm_num
  have e0 : ((if (0 : ℤ) ≤ -1 then 1 else -1 : (ZMod m)ˣ) : ZMod m).val =
      ((-1 : (ZMod m)ˣ) : ZMod m).val := by
    rw [if_neg hn]
  rw [e0, if_neg hn] at key
  have e1 : ((1 : (ZMod m)ˣ) : ZMod m).val = 1 := by
    rw [Units.val_one, ZMod.val_one]
  by_cases hw : 0 ≤ w
  · have ea : ((if 0 ≤ w then -1 else 1 : (ZMod m)ˣ) : ZMod m).val =
        ((-1 : (ZMod m)ˣ) : ZMod m).val := by
      rw [if_pos hw]
    have eb : ((if 0 ≤ w then 1 else -1 : (ZMod m)ˣ) : ZMod m).val = 1 := by
      rw [if_pos hw, e1]
    rw [ea, eb, pow_one]
    exact key
  · have ea : ((if 0 ≤ w then -1 else 1 : (ZMod m)ˣ) : ZMod m).val = 1 := by
      rw [if_neg hw, e1]
    have eb : ((if 0 ≤ w then 1 else -1 : (ZMod m)ˣ) : ZMod m).val =
        ((-1 : (ZMod m)ˣ) : ZMod m).val := by
      rw [if_neg hw]
    rw [ea, eb, pow_one, key, inv_inv]

set_option maxHeartbeats 400000 in
/-- The two members of an occurring non-self-dual pair have inverse determinant characters on the
multiplicity spaces of a centralizing form-preserving `u`. Source: Serre, *Linear Representations of
Finite Groups* (1977), §2.6, citation not checked against the text; `rfd_det_mul_dual`,
`simpleCharacterRep_character`. -/
public theorem conjPair_det_mul {G V : Type} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (ω : LinearMap.BilinForm ℂ V) (hω : ω.Nondegenerate)
    (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (σ : OccurringCharacterIndex ρ)
    (hs : occurringCharacterConjugate ρ ω hω hωG σ ≠ σ)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) :
    rfd_det (occurringPairConjugateRep ρ ω hω hωG σ ⟨σ, hs, Or.inl rfl⟩) ρ u hu *
      rfd_det (occurringPairRep ρ ω hω hωG σ ⟨σ, hs, Or.inl rfl⟩) ρ u hu = 1 := by
  have hsimple : Simple (occurringPairRep ρ ω hω hωG σ ⟨σ, hs, Or.inl rfl⟩) := by
    unfold occurringPairRep
    infer_instance
  refine rfd_det_mul_dual ρ ω hω hωG _ _ hsimple (fun g => ?_) u hu huω
  unfold occurringPairConjugateRep occurringPairRep
  rw [simpleCharacterRep_character, simpleCharacterRep_character]
  rfl

end Prop46HeadBalance

namespace Prop46

attribute [local instance] Classical.decEq Fintype.ofFinite

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **σ-line helper: the head determinant balance on `det M_σ = W.Vsbar`** (character `+e_σ`). For
the printed constituent `σ` of `ρ_J s` (not self-dual) and `u` in Milne's group of the actual marked
Jacobian, the determinant of `u` on the multiplicity space of `σ` is the product over the ordered
tails `j` of `det(u | E_{χ_j^{t_j}})`, the determinant of `u` on the `χ_j^{t_j}`-eigenspace of the
copy's subgroup in `ℂ ⊗ H¹(J(s))`, with the σ-line exponent `t_j = sign (weight j)`. It is a step in
the proof of `headDet_balance_conj`, the balance on the other line `W.Vs`. Source: G34 v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`e_σ = Σ n_j a(H_j, χ_j)` on the character
lattice, hence `e_σ(u) = ∏ det(u | V_{j,t_j})`), TeX line 298 of weil-qsqrt3-v1.5.tex (checked
against source); `occurring_signed_eigen_determinant_certificate`, `Prop46.signedIdentity`. -/
public theorem headDet_balance (s : PrintedCoverIndex)
    (σ : OccurringCharacterIndex (markedJacobianRep s))
    (hσ : σ.val.val = (FDRep.of printedRepresentation).character)
    (hs : occurringCharacterConjugate (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
      (fun g x y => milneForm_deck_invariant s g x y) σ ≠ σ)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    rfd_det (occurringPairRep (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
        (fun g x y => milneForm_deck_invariant s g x y) σ ⟨σ, hs, Or.inl rfl⟩)
        (markedJacobianRep s) u ((milneForm_spec s).2.2 u hu).1 =
      ∏ j : Fin markedOrderedComplementCount,
        LinearMap.det (rfd_eigenAct (markedJacobianRep s) (expansion.subgroup (row(j)))
          (expansion.character (row(j)) ^
            ((if 0 ≤ expansion.weight (row(j)).val then 1 else -1 : (ZMod (order(j)))ˣ) :
              ZMod (order(j))).val)
          u ((milneForm_spec s).2.2 u hu).1) := by
  have hspec := milneForm_spec s
  refine (occurring_signed_eigen_determinant_certificate (markedJacobianRep s) (milneForm s)
    hspec.1 hspec.2.1 (fun g x y => milneForm_deck_invariant s g x y) σ ⟨σ, hs, Or.inl rfl⟩
    expansion.subgroup expansion.character support expansion.weight
    (signedIdentity s (markedJacobianRep s) (fun _ => rfl) (milneForm s) hspec.1
      (fun g x y => milneForm_deck_invariant s g x y) σ hσ hs)
    u (hspec.2.2 u hu).1 (hspec.2.2 u hu).2).trans ?_
  refine (Fintype.prod_equiv markedOrderedComplementEquiv _ _ fun j => ?_).symm
  have hχm : ∀ h : expansion.subgroup (row(j)),
      ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^ order(j) = 1 := by
    intro h
    show ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^
      orderOf (expansion.character (row(j))) = 1
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  have hm : 1 < order(j) := by
    have := (OrderedSupplierRank.chart (row(j))).three_le
    omega
  exact Prop46HeadBalance.signed_eigen_det (markedJacobianRep s) (milneForm s) hspec.1
    (fun g x y => milneForm_deck_invariant s g x y) (expansion.subgroup (row(j)))
    (expansion.character (row(j))) hm hχm u (hspec.2.2 u hu).1 (hspec.2.2 u hu).2
    (expansion.weight (row(j)).val)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- σ-line helper: the tail determinants at the σ-line exponent `t_j = sign (weight j)` are nonzero,
`det(u | E_{χ_j^{t_j}}) ≠ 0` for `u` in Milne's group (the opposite exponent is
`tailDet_conj_ne_zero`), by pairing the eigenspace with its dual under `ω s`. Source: Serre, *Linear
Representations of Finite Groups* (1977), §1.3, citation not checked against the text;
`Prop46HeadBalance.det_eigenAct_ne_zero`. -/
public theorem tailDet_ne_zero (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    LinearMap.det (rfd_eigenAct (markedJacobianRep s) (expansion.subgroup (row(j)))
        (expansion.character (row(j)) ^
          ((if 0 ≤ expansion.weight (row(j)).val then 1 else -1 : (ZMod (order(j)))ˣ) :
            ZMod (order(j))).val)
        u ((milneForm_spec s).2.2 u hu).1) ≠ 0 :=
  Prop46HeadBalance.det_eigenAct_ne_zero (markedJacobianRep s) (milneForm s)
    (milneForm_spec s).1 (fun g x y => milneForm_deck_invariant s g x y)
    (expansion.subgroup (row(j)))
    (expansion.character (row(j)) ^
      ((if 0 ≤ expansion.weight (row(j)).val then 1 else -1 : (ZMod (order(j)))ˣ) :
        ZMod (order(j))).val)
    u ((milneForm_spec s).2.2 u hu).1 ((milneForm_spec s).2.2 u hu).2

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.10, the head determinant balance on `W.Vs`.** For the printed constituent `σ` of
`ρ_J s` (not self-dual), its conjugate `σ̄` and `u` in Milne's group of the actual marked
Jacobian, the determinant of `u` on the multiplicity space of `σ̄` is the product over the
ordered tails `j` of `det(u | E_{χ_j^{-sign (weight j)}})`: the expansion of `-e_σ`, whose signs
are `-sign (weight j)`, the exponent of HF-4.8 (`Prop46.tailWeight`) at the flipped frame.
This is the orientation of the head line `W.Vs` (HF-4.7c: `W.Vs` carries `σ̄`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, proof and Step 1 (for an eigenline
of character `ξ = Σ n_i a(χ_i)` put `t_i = sign n_i`), TeX lines 288 and 298, and the proof of
Corollary 4.7 (`det M_σ ⊕ det M_σ̄`, characters `± e_σ`), TeX line 318, of
weil-qsqrt3-v1.5.tex (checked against source); the σ-line helper
`headDet_balance`,
`rfd_det_mul_dual`, `Prop46HeadBalance.neg_signed_eigen_det`. -/
public theorem headDet_balance_conj (s : PrintedCoverIndex)
    (σ : OccurringCharacterIndex (markedJacobianRep s))
    (hσ : σ.val.val = (FDRep.of printedRepresentation).character)
    (hs : occurringCharacterConjugate (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
      (fun g x y => milneForm_deck_invariant s g x y) σ ≠ σ)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    rfd_det (occurringPairConjugateRep (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
        (fun g x y => milneForm_deck_invariant s g x y) σ ⟨σ, hs, Or.inl rfl⟩)
        (markedJacobianRep s) u ((milneForm_spec s).2.2 u hu).1 =
      ∏ j : Fin markedOrderedComplementCount,
        LinearMap.det (rfd_eigenAct (markedJacobianRep s) (expansion.subgroup (row(j)))
          (expansion.character (row(j)) ^
            ((if 0 ≤ expansion.weight (row(j)).val then -1 else 1 : (ZMod (order(j)))ˣ) :
              ZMod (order(j))).val)
          u ((milneForm_spec s).2.2 u hu).1) := by
  have hspec := milneForm_spec s
  have hdual := Prop46HeadBalance.conjPair_det_mul (markedJacobianRep s) (milneForm s)
    (milneForm_spec s).1 (fun g x y => milneForm_deck_invariant s g x y) σ hs u
    ((milneForm_spec s).2.2 u hu).1 ((milneForm_spec s).2.2 u hu).2
  refine (eq_inv_of_mul_eq_one_left hdual).trans ?_
  rw [headDet_balance s σ hσ hs hu, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hχm : ∀ h : expansion.subgroup (row(j)),
      ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^ order(j) = 1 := by
    intro h
    show ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^
      orderOf (expansion.character (row(j))) = 1
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  have hm : 1 < order(j) := by
    have := (OrderedSupplierRank.chart (row(j))).three_le
    omega
  exact (Prop46HeadBalance.neg_signed_eigen_det (markedJacobianRep s) (milneForm s) hspec.1
    (fun g x y => milneForm_deck_invariant s g x y) (expansion.subgroup (row(j)))
    (expansion.character (row(j))) hm hχm u (hspec.2.2 u hu).1 (hspec.2.2 u hu).2
    (expansion.weight (row(j)).val)).symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The opposite-sign tail determinants are nonzero: `det(u | E_{χ_j^{-t_j}}) ≠ 0` for `u` in
Milne's group, by pairing the eigenspace with its dual under `ω s`. Source: Serre, *Linear
Representations of Finite Groups* (1977), §1.3, citation not checked against the text;
`Prop46HeadBalance.det_eigenAct_ne_zero`. -/
public theorem tailDet_conj_ne_zero (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    LinearMap.det (rfd_eigenAct (markedJacobianRep s) (expansion.subgroup (row(j)))
        (expansion.character (row(j)) ^
          ((if 0 ≤ expansion.weight (row(j)).val then -1 else 1 : (ZMod (order(j)))ˣ) :
            ZMod (order(j))).val)
        u ((milneForm_spec s).2.2 u hu).1) ≠ 0 :=
  Prop46HeadBalance.det_eigenAct_ne_zero (markedJacobianRep s) (milneForm s)
    (milneForm_spec s).1 (fun g x y => milneForm_deck_invariant s g x y)
    (expansion.subgroup (row(j)))
    (expansion.character (row(j)) ^
      ((if 0 ≤ expansion.weight (row(j)).val then -1 else 1 : (ZMod (order(j)))ˣ) :
        ZMod (order(j))).val)
    u ((milneForm_spec s).2.2 u hu).1 ((milneForm_spec s).2.2 u hu).2

end Prop46

#print axioms Prop46HeadBalance.det_eigenAct_mul_eq_one
#print axioms Prop46HeadBalance.det_eigenAct_ne_zero
#print axioms Prop46HeadBalance.signed_eigen_det
#print axioms Prop46HeadBalance.neg_signed_eigen_det
#print axioms Prop46HeadBalance.conjPair_det_mul
#print axioms Prop46.headDet_balance
#print axioms Prop46.tailDet_ne_zero
#print axioms Prop46.headDet_balance_conj
#print axioms Prop46.tailDet_conj_ne_zero

end HodgeLean.Foundations.Program.G34Native
