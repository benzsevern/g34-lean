module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishingDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.Tactic.LinearCombination

/-! # `H¹(ℙ¹_ℚ, 𝒪(-2))` on the standard cover is nonzero

The sheaf is glued from the reversed square of the `𝒪(1)` cocycle. Sections are evaluated at the
generic point of `ℙ¹_ℚ` (the zero homogeneous ideal), in the localization of `ℚ[X₀, X₁]` at its
nonzero elements. A section of the structure sheaf over `D₊(Xᵢ)` evaluates to `p / Xᵢˡ`, and the
chart-`0` component of a section of the glued sheaf over `D₊(X₁)` evaluates to
`(X₀/X₁)² · q / X₁ᵏ`. The Čech `1`-cochain with chart-`0` component `X₀/X₁` is a cocycle, and
`X₀/X₁ = p / X₀ˡ + (X₀/X₁)² q / X₁ᵏ` has no solution: clearing denominators, the coefficient of
`X₀^{l+1} X₁^{k+2}` differs on the two sides (Hartshorne III.5.1(c), `n = 1`). -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.ProjectiveLineTwistNegTwoH1

open GlueOfCocycle

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The polynomial identity -/

/-- `p X₁^{k+3} + q X₀^{l+2} X₁ ≠ X₀^{l+1} X₁^{k+2}`: compare the coefficients of
`X₀^{l+1} X₁^{k+2}`. -/
theorem polynomial_ne (p q : MvPolynomial (Fin (1 + 1)) ℚ) (l k : ℕ) :
    p * MvPolynomial.X 1 ^ (k + 3) + q * (MvPolynomial.X 0 ^ (l + 2) * MvPolynomial.X 1 ^ 1) ≠
      MvPolynomial.X 0 ^ (l + 1) * MvPolynomial.X 1 ^ (k + 2) := by
  intro H
  have h1 : ¬ Finsupp.single (1 : Fin (1 + 1)) (k + 3) ≤
      Finsupp.single 0 (l + 1) + Finsupp.single 1 (k + 2) := by
    intro h
    have := (Finsupp.le_def.1 h) 1
    simp [Finsupp.single_apply] at this
  have h2 : ¬ Finsupp.single (0 : Fin (1 + 1)) (l + 2) + Finsupp.single 1 1 ≤
      Finsupp.single 0 (l + 1) + Finsupp.single 1 (k + 2) := by
    intro h
    have := (Finsupp.le_def.1 h) 0
    simp [Finsupp.single_apply] at this
  have a1 : (p * MvPolynomial.X 1 ^ (k + 3)).coeff
      (Finsupp.single (0 : Fin (1 + 1)) (l + 1) + Finsupp.single 1 (k + 2)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', if_neg h1]
  have a2 : (q * (MvPolynomial.X 0 ^ (l + 2) * MvPolynomial.X 1 ^ 1)).coeff
      (Finsupp.single (0 : Fin (1 + 1)) (l + 1) + Finsupp.single 1 (k + 2)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_mul_monomial', if_neg h2]
  have a3 : (MvPolynomial.X 0 ^ (l + 1) * MvPolynomial.X 1 ^ (k + 2) :
      MvPolynomial (Fin (1 + 1)) ℚ).coeff
      (Finsupp.single (0 : Fin (1 + 1)) (l + 1) + Finsupp.single 1 (k + 2)) = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_pos rfl]
  have hc : (p * MvPolynomial.X 1 ^ (k + 3) +
      q * (MvPolynomial.X 0 ^ (l + 2) * MvPolynomial.X 1 ^ 1)).coeff
      (Finsupp.single (0 : Fin (1 + 1)) (l + 1) + Finsupp.single 1 (k + 2)) =
      (MvPolynomial.X 0 ^ (l + 1) * MvPolynomial.X 1 ^ (k + 2) :
        MvPolynomial (Fin (1 + 1)) ℚ).coeff
      (Finsupp.single (0 : Fin (1 + 1)) (l + 1) + Finsupp.single 1 (k + 2)) := by
    rw [H]
  rw [MvPolynomial.coeff_add, a1, a2, a3, add_zero] at hc
  exact zero_ne_one hc

/-! ### The generic point and evaluation -/

/-- The zero homogeneous ideal does not contain a coordinate. -/
theorem X_not_mem_bot (i : Fin (1 + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℚ) ∉
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).toIdeal := by
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
  exact MvPolynomial.X_ne_zero i

/-- The generic point of `ℙ¹_ℚ`: the zero homogeneous ideal. -/
def genericPoint : Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ) :=
  (⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance, fun h => X_not_mem_bot 0
    (h (by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℚ 0))
          one_ne_zero]))⟩ :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ))

/-- The ideal of the generic point is prime. -/
instance genericPoint_isPrime : genericPoint.asHomogeneousIdeal.toIdeal.IsPrime :=
  ProjectiveSpectrum.isPrime (genericPoint : ProjectiveSpectrum _)

/-- The ideal of the generic point is zero. -/
theorem genericPoint_ideal :
    genericPoint.asHomogeneousIdeal.toIdeal = ⊥ := HomogeneousIdeal.toIdeal_bot

/-- Every coordinate is a unit at the generic point. -/
theorem X_mem_primeCompl (i : Fin (1 + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℚ) ∈
      genericPoint.asHomogeneousIdeal.toIdeal.primeCompl :=
  X_not_mem_bot i

/-- The generic point lies in every standard chart. -/
theorem genericPoint_mem (i : Fin (1 + 1)) : genericPoint ∈ ProjSpace.standardOpen ℚ 1 i :=
  X_not_mem_bot i

/-- The overlap of the two standard charts. -/
abbrev overlap : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens :=
  ProjSpace.standardOpen ℚ 1 0 ⊓ ProjSpace.standardOpen ℚ 1 1

theorem overlap_le (i : Fin (1 + 1)) : overlap ≤ ProjSpace.standardOpen ℚ 1 i := by
  have key : ∀ i : Fin (1 + 1), i = 0 ∨ i = 1 := by decide
  rcases key i with rfl | rfl
  · exact inf_le_left
  · exact inf_le_right

theorem genericPoint_mem_of_le {W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens}
    (h : overlap ≤ W) : genericPoint ∈ W :=
  h ⟨genericPoint_mem 0, genericPoint_mem 1⟩

/-- The local ring at the generic point (the localization at the nonzero polynomials). -/
abbrev L : Type := Localization.AtPrime genericPoint.asHomogeneousIdeal.toIdeal

/-- Evaluation of a regular function at the generic point. -/
def ev {W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens}
    (hW : genericPoint ∈ W) :
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ), W) →+* L where
  toFun y := (y.1 ⟨genericPoint, hW⟩).val
  map_one' := HomogeneousLocalization.val_one
  map_mul' x y := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' x y := HomogeneousLocalization.val_add _ _

theorem ev_rO {A B : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens}
    (h : B ≤ A) (hB : genericPoint ∈ B) (hA : genericPoint ∈ A)
    (y : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ), A)) :
    ev hB (rO h y) = ev hA y := rfl

/-- The localization map from `ℚ[X₀, X₁][Xᵢ⁻¹]` to the local ring at the generic point. -/
def φ (i : Fin (1 + 1)) :
    Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℚ) →+* L :=
  IsLocalization.map (M := Submonoid.powers (MvPolynomial.X i))
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℚ))
    (T := genericPoint.asHomogeneousIdeal.toIdeal.primeCompl) L (RingHom.id _)
    (Submonoid.powers_le.mpr (X_mem_primeCompl i))

/-- A regular function on `D₊(Xᵢ)` evaluates at the generic point to some `p / Xᵢˡ`. -/
theorem ev_mem_range {W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens}
    (i : Fin (1 + 1)) (hWi : W = ProjSpace.standardOpen ℚ 1 i) (hW : genericPoint ∈ W)
    (y : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ), W)) :
    ev hW y ∈ (φ i).range := by
  subst hWi
  have hdeg : (MvPolynomial.X i : MvPolynomial (Fin (1 + 1)) ℚ) ∈
      MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℚ i)
  obtain ⟨a, rfl⟩ : ∃ a, Proj.awayToSection _ (MvPolynomial.X i) a = y := by
    refine ⟨(Proj.basicOpenIsoAway _ (MvPolynomial.X i) hdeg one_pos).inv y, ?_⟩
    rw [← Proj.basicOpenIsoAway_hom _ (MvPolynomial.X i) hdeg one_pos]
    exact Iso.inv_hom_id_apply (Proj.basicOpenIsoAway _ (MvPolynomial.X i) hdeg one_pos) y
  exact ⟨a.val, (ProjectiveSpectrum.Proj.awayToSection_apply _ (MvPolynomial.X i) a
    ⟨genericPoint, hW⟩).symm⟩

/-- `X₀/X₁` at the generic point. -/
def r : L := Localization.mk (MvPolynomial.X 0)
  ⟨MvPolynomial.X 1 ^ 1, pow_mem (X_mem_primeCompl 1) 1⟩

theorem ev_coordinateRatioSection {W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens}
    (h : W ≤ ProjSpace.standardOpen ℚ 1 1) (hW : genericPoint ∈ W) :
    ev hW (rO h (ProjSpace.coordinateRatioSection ℚ 1 1 0)) = r := rfl

/-- The local ring at the generic point embeds the polynomials. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) L) :=
  IsLocalization.injective (M := genericPoint.asHomogeneousIdeal.toIdeal.primeCompl) L
    (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ zero_mem _)))

/-- The algebraic core: `X₀/X₁ ≠ p / X₀ˡ + (X₀/X₁)² q / X₁ᵏ` at the generic point. -/
theorem r_ne (y w : L) (hy : y ∈ (φ 0).range) (hw : w ∈ (φ 1).range) : y + r * r * w ≠ r := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨p, ⟨_, l, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers
    (MvPolynomial.X 0 : MvPolynomial (Fin (1 + 1)) ℚ)) u
  obtain ⟨q, ⟨_, k, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers
    (MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) ℚ)) v
  intro H
  simp only [φ, IsLocalization.map_mk', RingHom.id_apply, r, Localization.mk_eq_mk',
    ← IsLocalization.mk'_mul, ← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq] at H
  have H' := algebraMap_injective H
  simp only [Submonoid.coe_mul] at H'
  exact polynomial_ne p q l k (by linear_combination H')

/-! ### The Čech complex on the standard cover -/

/-- The witness cocycle: the reversed square of the `𝒪(1)` cocycle. -/
abbrev witnessCocycle : UnitCocycle (ProjSpace.twistingCover ℚ 1) :=
  ((ProjSpace.twistingCocycle ℚ 1).mul (ProjSpace.twistingCocycle ℚ 1)).reversed

/-- Its `(0, 1)` entry evaluates to `(X₀/X₁)²`. -/
theorem ev_witnessCocycle {W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).Opens}
    (h : W ≤ ProjSpace.twistingCover ℚ 1 ⟨0⟩ ⊓ ProjSpace.twistingCover ℚ 1 ⟨1⟩)
    (hW : genericPoint ∈ W) :
    ev hW (rO h (witnessCocycle.u ⟨0⟩ ⟨1⟩)) = r * r := by
  change ev hW (rO (h.trans (le_of_eq (inf_comm _ _)))
    (rO inf_le_left (ProjSpace.coordinateRatioSection ℚ 1 1 0) *
      rO inf_le_left (ProjSpace.coordinateRatioSection ℚ 1 1 0))) = r * r
  rw [map_mul, map_mul, rO_rO, ev_coordinateRatioSection]

/-- The Čech presheaf of the witness sheaf. -/
abbrev F : OModulePresheaf (ProjSpace.π ℚ 1) :=
  toOModulePresheaf (ProjSpace.π ℚ 1) (glueOfCocycle witnessCocycle)

/-- The standard cover of `ℙ¹_ℚ`. -/
abbrev K : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)).OrderedAffineCover :=
  ProjSpace.stdCover ℚ 1

theorem overlap_le_inter {q : ℕ} (s : K.Idx q) : overlap ≤ K.inter s :=
  le_iInf fun j => overlap_le (s.1 j).down

/-- There are no strictly increasing triples of two chart indices. -/
theorem idx_two_false (s : K.Idx 2) : False := by
  have key : ∀ a b c : Fin (1 + 1), a < b → b < c → False := by decide
  exact key (s.1 0).down (s.1 1).down (s.1 2).down (s.2 (by decide)) (s.2 (by decide))

/-- Every pair of indices is `(0, 1)`, so every `1`-simplex lies in the overlap. -/
theorem inter_le_overlap (s : K.Idx 1) : K.inter s ≤ overlap := by
  have key : ∀ a b : Fin (1 + 1), a < b → a = 0 ∧ b = 1 := by decide
  obtain ⟨h0, h1⟩ := key (s.1 0).down (s.1 1).down (s.2 (by decide))
  refine le_inf ((K.inter_le s 0).trans ?_) ((K.inter_le s 1).trans ?_)
  · exact le_of_eq (congrArg (ProjSpace.standardOpen ℚ 1) h0)
  · exact le_of_eq (congrArg (ProjSpace.standardOpen ℚ 1) h1)

/-- The generator section over the overlap: `X₀/X₁` on chart `0`, `X₁/X₀` on chart `1`. -/
def generator : Γ(glueOfCocycle witnessCocycle, overlap) :=
  glueMk _ _
    (fun i => if i.down = 0 then
        GlueOfCocycle.rO (inf_le_left.trans inf_le_right) (ProjSpace.coordinateRatioSection ℚ 1 1 0)
      else
        GlueOfCocycle.rO (inf_le_left.trans inf_le_left) (ProjSpace.coordinateRatioSection ℚ 1 0 1))
    (by
      have key : ∀ (a b : Fin (1 + 1)) {V} (ha : V ≤ ProjSpace.standardOpen ℚ 1 a)
          (hb : V ≤ ProjSpace.standardOpen ℚ 1 b),
          GlueOfCocycle.rO ha (ProjSpace.coordinateRatioSection ℚ 1 a b) *
            GlueOfCocycle.rO hb (ProjSpace.coordinateRatioSection ℚ 1 b a) = 1 := by
        intro a b V ha hb
        rw [ProjSpace.coordinateRatioSection_mul ℚ 1 a b a ha hb,
          ProjSpace.coordinateRatioSection_self, map_one]
      have e0 : ((0 : Fin (1 + 1)) = 0) = True := eq_true rfl
      have e1 : ((1 : Fin (1 + 1)) = 0) = False := eq_false (by decide)
      have h01 : ∀ k : Fin (1 + 1), k = 0 ∨ k = 1 := by decide
      rintro ⟨i⟩ ⟨j⟩
      rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
        simp only [e0, e1, ↓reduceIte, UnitCocycle.reversed, UnitCocycle.mul,
          ProjSpace.twistingCocycle, ProjSpace.coordinateRatioSection_self, map_mul, map_one,
          mul_one, one_mul, GlueOfCocycle.rO_rO]
      · rw [mul_assoc, key 1 0, mul_one]
      · rw [mul_assoc, key 0 1, mul_one])

/-- The generator `1`-cochain: the generator restricted to every `1`-simplex. -/
def z : F.cochain K 1 := fun s => F.res (inter_le_overlap s) generator

theorem z_mem_ker : z ∈ LinearMap.ker (F.d K 1) := by
  rw [LinearMap.mem_ker]
  funext s
  exact (idx_two_false s).elim

/-- The span of `p / X₀ˡ` and `(X₀/X₁)² q / X₁ᵏ` at the generic point. -/
def S : AddSubgroup L :=
  (φ 0).range.toAddSubgroup ⊔ AddSubgroup.map (AddMonoidHom.mulLeft (r * r))
    (φ 1).range.toAddSubgroup

/-- On every vertex, the chart-`0` component of a section evaluates into `S`. -/
theorem ev_component_mem (v : K.Idx 0) (p : Γ(glueOfCocycle witnessCocycle, K.inter v)) :
    ev (genericPoint_mem_of_le (le_inf (overlap_le_inter v) (overlap_le 0)))
      (glueComponent witnessCocycle (K.inter v) ⟨0⟩ p) ∈ S := by
  have key : ∀ a : Fin (1 + 1), a = 0 ∨ a = 1 := by decide
  have hinter : ∀ a : Fin (1 + 1), (v.1 0).down = a →
      K.inter v = ProjSpace.standardOpen ℚ 1 a := by
    intro a ha
    refine le_antisymm ((K.inter_le v 0).trans ?_) (le_iInf fun j => ?_)
    · exact le_of_eq (congrArg (ProjSpace.standardOpen ℚ 1) ha)
    · rw [Fin.fin_one_eq_zero j]
      exact le_of_eq (congrArg (ProjSpace.standardOpen ℚ 1) ha).symm
  rcases key (v.1 0).down with h | h
  · refine AddSubgroup.mem_sup_left (ev_mem_range 0 ?_ _ _)
    rw [hinter 0 h]
    exact inf_idem _
  · have hm : genericPoint ∈ K.inter v ⊓ (ProjSpace.twistingCover ℚ 1 ⟨0⟩ ⊓
        ProjSpace.twistingCover ℚ 1 ⟨1⟩) :=
      genericPoint_mem_of_le (le_inf (overlap_le_inter v) (le_inf (overlap_le 0) (overlap_le 1)))
    have ht := congrArg (ev hm) (glueComponent_transition witnessCocycle (K.inter v) ⟨0⟩ ⟨1⟩ p)
    rw [map_mul, ev_witnessCocycle] at ht
    refine AddSubgroup.mem_sup_right (AddSubgroup.mem_map.2 ⟨_, ev_mem_range 1 ?_
      (genericPoint_mem_of_le (le_inf (overlap_le_inter v) (overlap_le 1)))
      (glueComponent witnessCocycle (K.inter v) ⟨1⟩ p), ht.symm⟩)
    rw [hinter 1 h]
    exact inf_idem _

/-- `H¹(ℙ¹_ℚ, 𝒪(-2))` on the standard cover is not a subsingleton. -/
theorem not_subsingleton : ¬ Subsingleton ((toOModulePresheaf (ProjSpace.π ℚ 1)
    (glueOfCocycle ((ProjSpace.twistingCocycle ℚ 1).mul
      (ProjSpace.twistingCocycle ℚ 1)).reversed)).HSucc (ProjSpace.stdCover ℚ 1) 0) := by
  intro hsub
  have h0 := hsub.elim (Submodule.Quotient.mk ⟨z, z_mem_ker⟩) 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨b, hb⟩ := h0
  let s01 : K.Idx 1 := ⟨fun k => ⟨k⟩, fun _ _ hab => hab⟩
  have hm : genericPoint ∈ K.inter s01 ⊓ ProjSpace.twistingCover ℚ 1 ⟨0⟩ :=
    genericPoint_mem_of_le (le_inf (overlap_le_inter s01) (overlap_le 0))
  let Φ : F.obj (K.inter s01) →+ L :=
    (ev hm).toAddMonoidHom.comp (glueComponent witnessCocycle (K.inter s01) ⟨0⟩)
  have e : Φ (F.d K 0 b s01) = Φ (z s01) := by rw [hb]; rfl
  have hr : Φ (z s01) = r := rfl
  have hS : Φ (F.d K 0 b s01) ∈ S := by
    rw [OModulePresheaf.d_apply, map_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _ (ev_component_mem _ (b (K.face s01 j))) _
  rw [e, hr] at hS
  obtain ⟨y, hy, w', hw', hyw⟩ := AddSubgroup.mem_sup.1 hS
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.1 hw'
  exact r_ne y w hy hw hyw

end AlgebraicGeometry.Scheme.Modules.ProjectiveLineTwistNegTwoH1

#print axioms AlgebraicGeometry.Scheme.Modules.ProjectiveLineTwistNegTwoH1.not_subsingleton
