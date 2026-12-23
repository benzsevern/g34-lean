module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
import Mathlib.Data.Fintype.EquivFin

/-! # Ordered affine refinement of matching frames -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroOrderedMatchingFrames

open WeilModuliSmallLiftLineObstruction
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback
  (res_eta)

public theorem exists_orderedAffineCover_refining_matchingFrames_aux
    {X X₀ : Scheme.{u}} [CompactSpace X] (r : X₀ ⟶ X)
    {I : Type u} {U : I → X.Opens} (hU : iSup U = ⊤)
    {M N : X.Modules} {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    (e₀ : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)
    (he₀ : ∀ i, e₀.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) = pullbackSection r (n i)) :
    ∃ (K : X.OrderedAffineCover) (chart : K.ι → I) (h : ∀ a, K.U a ≤ U (chart a)),
      let m' (a : K.ι) := M.presheaf.map (homOfLE (h a)).op (m (chart a))
      let n' (a : K.ι) := N.presheaf.map (homOfLE (h a)).op (n (chart a))
      (∀ a, Scheme.Modules.IsFrameOn (m' a) (K.U a)) ∧
      (∀ a, Scheme.Modules.IsFrameOn (n' a) (K.U a)) ∧
      (∀ a, e₀.hom.app (r ⁻¹ᵁ K.U a) (pullbackSection r (m' a)) =
        pullbackSection r (n' a)) := by
  classical
  have chartAt (x : X) : ∃ (i : I) (W : X.Opens), IsAffineOpen W ∧ x ∈ W ∧ W ≤ U i := by
    have hx : x ∈ iSup U := hU.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hi (U i).isOpen
    exact ⟨i, W, hW, hxW, hsub⟩
  choose index W hAffine hMem hSub using chartAt
  have hcover : Set.univ ⊆ ⋃ x, (W x : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hMem x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen) hcover
  let order : ULift.{u} (Fin (Fintype.card ↥s)) ≃ ↥s :=
    Equiv.ulift.trans (Fintype.equivFin ↥s).symm
  let K : X.OrderedAffineCover :=
    { ι := ULift.{u} (Fin (Fintype.card ↥s))
      U := fun a => W (order a)
      isAffineOpen := fun a => hAffine (order a)
      iSup_eq_top := by
        apply top_unique
        intro x _
        obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
        obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
        obtain ⟨a, ha⟩ := order.surjective ⟨y, hys⟩
        exact Opens.mem_iSup.mpr ⟨a, by rw [ha]; exact hxy⟩ }
  let chart (a : K.ι) := index (order a)
  let h (a : K.ι) : K.U a ≤ U (chart a) := hSub (order a)
  refine ⟨K, chart, h, fun a => ((hm (chart a)).map (homOfLE (h a))).mono (h a),
    fun a => ((hn (chart a)).map (homOfLE (h a))).mono (h a), ?_⟩
  intro a
  let f := homOfLE (r.preimage_mono (h a))
  have hnat := ConcreteCategory.congr_hom (e₀.hom.mapPresheaf.naturality f.op)
    (pullbackSection r (m (chart a)))
  have hmRes : pullbackSection r (M.presheaf.map (homOfLE (h a)).op (m (chart a))) =
      ((Scheme.Modules.pullback r).obj M).presheaf.map f.op (pullbackSection r (m (chart a))) :=
    (res_eta r M (h a) (m (chart a))).symm
  have hnRes : pullbackSection r (N.presheaf.map (homOfLE (h a)).op (n (chart a))) =
      ((Scheme.Modules.pullback r).obj N).presheaf.map f.op (pullbackSection r (n (chart a))) :=
    (res_eta r N (h a) (n (chart a))).symm
  change e₀.hom.app _ (pullbackSection r (M.presheaf.map (homOfLE (h a)).op (m (chart a)))) =
    pullbackSection r (N.presheaf.map (homOfLE (h a)).op (n (chart a)))
  rw [hmRes, hnRes]
  exact hnat.trans (congrArg (fun t => ((Scheme.Modules.pullback r).obj N).presheaf.map f.op t)
    (he₀ (chart a)))

#print axioms exists_orderedAffineCover_refining_matchingFrames_aux

end HodgeLean.Foundations.Library.Families.SquareZeroOrderedMatchingFrames
