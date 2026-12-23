module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ImageSubvariety
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Papers.PapersMoreDefs
import HodgeLean.Adapters.TorusCohomology
import HodgeLean.Foundations.AbelianQuotient.Basic
import HodgeLean.Foundations.AbelianQuotient.Injectivity
import HodgeLean.Foundations.Program.CyclotomicWeilLinear
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers HodgeLean.RealDefs
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

theorem signed_support_embedded_images_aux
    {I B L : Type*} [AddCommGroup L] (value : B → L) (target : L)
    (hspan : target ∈ Submodule.span ℤ (Set.range value))
    (J : I → AbelianQuotient.Variety)
    (f : ∀ s, B → AbelianQuotient.Hom (J s) (J s)) :
    ∃ (coeff : B →₀ ℤ) (S : ∀ s, coeff.support → AbelianQuotient.Subvariety (J s)),
      (∑ b ∈ coeff.support, coeff b • value b) = target ∧
      (∀ s b, S s b = AbelianQuotient.imageSubvariety (f s b)) ∧
      (∀ s b, LinearMap.ker (homPullback (S s b).inclusion.hom 1) =
        LinearMap.ker (homPullback (f s b).hom 1)) := by
  classical
  obtain ⟨coeff, hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨coeff, fun s b => AbelianQuotient.imageSubvariety (f s b), hcoeff, fun _ _ => rfl, ?_⟩
  intro s b
  let F := f s b
  let S := AbelianQuotient.imageSubvariety F
  have himage := Classical.choose_spec (AbelianQuotient.canonical_image_abelian F)
  let p : AbelianQuotient.Hom (J s) S.B :=
    ⟨AbelianQuotient.imageFactor F, himage.2.2.2.2.1⟩
  have hp : Function.Injective (homPullback p.hom 1) :=
    AbelianQuotient.injective_pullback_of_surjective p himage.2.2.2.2.2.2
  have hcomp : p.hom ≫ S.inclusion.hom = F.hom := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.toImage_imageι F.hom.left
  change LinearMap.ker (homPullback S.inclusion.hom 1) = LinearMap.ker (homPullback F.hom 1)
  rw [← hcomp, spec_homPullback_comp,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hp)]

theorem complement_quotient_dim_of_cyclotomic_coords_aux
    {A : AbelianQuotient.Variety} {S N : AbelianQuotient.Subvariety A}
    (q : AbelianQuotient.Projection N)
    (hadd : ccm2_IsogenyOnPoints (AbelianQuotient.additionMap S N))
    (hq : Function.Surjective (Point.map q.map.hom))
    (hk : {x : ComplexPoint A.X | Point.map q.map.hom x = 1} =
      Set.range (Point.map N.inclusion.hom))
    (order rank : ℕ) [NeZero order]
    (coords : HQ S.B.X 1 ≃ₗ[ℚ] (Fin rank → cyc_Field order)) :
    2 * TopologicalSpace.dim q.Q.X.left = order.totient * rank := by
  let r : AbelianQuotient.Hom S.B q.Q := ⟨S.inclusion.hom ≫ q.map.hom, inferInstance⟩
  let P := S.B.X ⊗ N.B.X
  let pr₁ := fst S.B.X N.B.X
  let pr₂ := snd S.B.X N.B.X
  have hsum (z : ComplexPoint P) : Point.map (AbelianQuotient.additionMap S N) z =
      Point.map S.inclusion.hom (Point.map pr₁ z) *
        Point.map N.inclusion.hom (Point.map pr₂ z) := by
    change z ≫ ((pr₁ ≫ S.inclusion.hom) * (pr₂ ≫ N.inclusion.hom)) =
      ((z ≫ pr₁) ≫ S.inclusion.hom) * ((z ≫ pr₂) ≫ N.inclusion.hom)
    rw [MonObj.comp_mul]
    simp only [Category.assoc]
  have hkernel (y : ComplexPoint N.B.X) :
      Point.map q.map.hom (Point.map N.inclusion.hom y) = 1 := by
    have hy : Point.map N.inclusion.hom y ∈ Set.range (Point.map N.inclusion.hom) := ⟨y, rfl⟩
    rw [← hk] at hy
    exact hy
  have hi : ccm2_IsogenyOnPoints r.hom := by
    constructor
    · let K := {x : ComplexPoint S.B.X | Point.map r.hom x = 1}
      let T := {z : ComplexPoint P | Point.map (AbelianQuotient.additionMap S N) z = 1}
      haveI : Finite T := Set.finite_coe_iff.mpr hadd.1
      have hlift (x : K) : ∃ y : ComplexPoint N.B.X,
          Point.map N.inclusion.hom y = (Point.map S.inclusion.hom x.val)⁻¹ := by
        have hx : Point.map q.map.hom (Point.map S.inclusion.hom x.val) = 1 := x.property
        have hy : (Point.map S.inclusion.hom x.val)⁻¹ ∈
            {a : ComplexPoint A.X | Point.map q.map.hom a = 1} := by
          change Point.map q.map.hom (Point.map S.inclusion.hom x.val)⁻¹ = 1
          rw [show Point.map q.map.hom (Point.map S.inclusion.hom x.val)⁻¹ =
            (Point.map q.map.hom (Point.map S.inclusion.hom x.val))⁻¹ from GrpObj.inv_comp _ _, hx, inv_one]
        rw [hk] at hy
        exact hy
      choose y hy using hlift
      let liftKernel (x : K) : T := ⟨lift x.val (y x), by
        change Point.map (AbelianQuotient.additionMap S N) (lift x.val (y x)) = 1
        rw [hsum]
        change Point.map S.inclusion.hom (lift x.val (y x) ≫ pr₁) *
          Point.map N.inclusion.hom (lift x.val (y x) ≫ pr₂) = 1
        rw [lift_fst, lift_snd, hy, mul_inv_cancel]⟩
      apply Set.finite_coe_iff.mp
      apply Finite.of_injective liftKernel
      intro x x' he
      apply Subtype.ext
      have hfst := congrArg (fun z : T => Point.map pr₁ z.val) he
      change lift x.val (y x) ≫ pr₁ = lift x'.val (y x') ≫ pr₁ at hfst
      rw [lift_fst, lift_fst] at hfst
      exact hfst
    · intro z
      obtain ⟨a, rfl⟩ := hq z
      obtain ⟨w, rfl⟩ := hadd.2 a
      refine ⟨Point.map pr₁ w, ?_⟩
      rw [hsum]
      change Point.map q.map.hom (Point.map S.inclusion.hom (Point.map pr₁ w)) =
        (Point.map S.inclusion.hom (Point.map pr₁ w) *
          Point.map N.inclusion.hom (Point.map pr₂ w)) ≫ q.map.hom
      rw [MonObj.mul_comp]
      change Point.map q.map.hom (Point.map S.inclusion.hom (Point.map pr₁ w)) =
        Point.map q.map.hom (Point.map S.inclusion.hom (Point.map pr₁ w)) *
          Point.map q.map.hom (Point.map N.inclusion.hom (Point.map pr₂ w))
      rw [hkernel, mul_one]
  obtain ⟨g, _, _, hright, hleft⟩ := AbelianQuotient.rational_inverse r hi
  let e : HQ q.Q.X 1 ≃ₗ[ℚ] HQ S.B.X 1 :=
    LinearEquiv.ofLinearMap (homPullback r.hom 1) (AbelianQuotient.rationalPullback g) hright hleft
  rw [← (torusCohomology_cupProductOf q.Q.X).finrank_eq, e.finrank_eq, coords.finrank_eq,
    Module.finrank_pi_fintype]
  rw [cyc_finrank_field, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  exact Nat.mul_comm rank order.totient

theorem supplier_rank_mod_two_of_admissible_aux
    {order genus rank : ℕ} {exps : List ℕ}
    (hadm : SupplierAdmissible order genus exps)
    (hrank : (rank : ℤ) = (2 * genus - 2 + exps.length : ℤ)) :
    rank % 2 = 0 := by
  have he := hadm.2.1
  rw [← hrank] at he
  exact Nat.even_iff.mp ((Int.even_natCast rank).mp he)

end HodgeLean.Foundations.Program.G34Native
