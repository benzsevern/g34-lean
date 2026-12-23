module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorZero

@[expose] public section

/-! # Maps from actual tensors of constant degree-zero complexes
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Maps out of the actual tensor of two constant degree-zero complexes are determined on its zero summand. -/
theorem constantPresheafTensor_hom_ext (Y : TopCat.{0}) (A B : AddCommGrpCat.{0})
    {N : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    {f g : additiveTensorPresheafComplex Y (constantAdditivePresheafComplex Y A)
      (constantAdditivePresheafComplex Y B) ⟶ N}
    (h : additiveTensorPresheafComplexInclusion Y (constantAdditivePresheafComplex Y A)
        (constantAdditivePresheafComplex Y B) 0 0 0 rfl ≫ f.f 0 =
      additiveTensorPresheafComplexInclusion Y (constantAdditivePresheafComplex Y A)
        (constantAdditivePresheafComplex Y B) 0 0 0 rfl ≫ g.f 0) : f = g := by
  let K := constantAdditivePresheafComplex Y A
  let L := constantAdditivePresheafComplex Y B
  let F := additiveTensorPresheafBifunctor (Opens Y)
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := K) (K₂ := L) (F := F) (c := .up ℕ)
  intro p q hpq
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      have hn : n = 0 := by change 0 + 0 = n at hpq; omega
      subst n
      exact h
    · have hz := HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (TopCat.Presheaf.const Y B) q hq
      have hs := (F.obj (K.X 0)).map_isZero hz
      exact hs.eq_of_src _ _
  · have hz := HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (TopCat.Presheaf.const Y A) p hp
    have hf := F.map_isZero hz
    have hs : IsZero ((F.obj (K.X p)).obj (L.X q)) := by
      rw [IsZero.iff_id_eq_zero] at hf ⊢
      exact congrArg (fun u => u.app (L.X q)) hf
    exact hs.eq_of_src _ _

end HodgeLean.Foundations.Motives
