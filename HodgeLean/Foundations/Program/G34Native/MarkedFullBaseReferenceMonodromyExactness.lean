module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyDefs

import HodgeLean.Foundations.Program.RadialTransportSquare

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

private theorem parameterProjection_section :
    (FundamentalGroup.map referenceParameterProjection referenceConfiguration).comp
      (FundamentalGroup.map infinitySection referenceParameter) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro g
  obtain ⟨p, hp⟩ := Quotient.exists_rep g.asHom
  have hg : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    congrArg FundamentalGroup.fromPath hp.symm
  subst g
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((p.map infinitySection.continuous).map referenceParameterProjection.continuous)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  apply congrArg (fun q : Path referenceParameter referenceParameter ↦
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  exact Path.ext rfl

private theorem position_continuous :
    Continuous (fun b : boundary_punctured 17 ↦ MarkedFullBaseChart.position b) := by
  have hpower : Continuous (fun b : boundary_punctured 17 ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).pow _
  exact continuous_pi fun j ↦ (MarkedPlumbingAtlasDefs.plumbingPosition_continuous
    j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower

private theorem referenceFibre_path
    (p : Path referenceConfiguration referenceConfiguration)
    (H : (p.map referenceParameterProjection.continuous).Homotopy (Path.refl referenceParameter)) :
    ∃ a : Path (centreInfinity referenceParameter) (centreInfinity referenceParameter),
      p.Homotopic (a.map (includeCentre referenceParameter).continuous) := by
  let Q : unitInterval × unitInterval → Fin 20 → ℂ :=
    fun q ↦ MarkedFullBaseChart.position (H (q.2, q.1))
  have hQ : Continuous Q :=
    position_continuous.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hinj (q : unitInterval × unitInterval) : Function.Injective (Q q) :=
    fun _ _ h ↦ position_injective (H (q.2, q.1)) (congrArg OnePoint.some h)
  obtain ⟨F, hbij, hzero, hbranch, hinfty⟩ := rtc_square_sphere Q hQ hinj
  let z : unitInterval × unitInterval → OnePoint ℂ :=
    fun q ↦ F ((q.2, q.1), (p q.2).val.2)
  have hz : Continuous z :=
    F.continuous.comp ((continuous_snd.prodMk continuous_fst).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd))))
  have hstart (u : unitInterval) : H (0, u) = (p u).val.1 := H.apply_zero u
  have hend (u : unitInterval) : H (1, u) = referenceParameter := H.apply_one u
  have havoid (q : unitInterval × unitInterval) :
      z q ∉ Set.range (fun j : Fin 20 ↦ (MarkedFullBaseChart.position (H q) j : OnePoint ℂ)) := by
    rcases q with ⟨t, u⟩
    rintro ⟨j, hj⟩
    have hm := hbranch u t j
    change (F ((u, t), (Q (u, 0) j : OnePoint ℂ))) =
      (MarkedFullBaseChart.position (H (t, u)) j : OnePoint ℂ) at hm
    have he := (hbij u t).1 (hm.trans hj)
    change (MarkedFullBaseChart.position (H (0, u)) j : OnePoint ℂ) = (p u).val.2 at he
    rw [hstart] at he
    exact (p u).property ⟨j, he⟩
  have hz0 (t : unitInterval) : z (t, 0) = OnePoint.infty := by
    change F ((0, t), (p 0).val.2) = _
    rw [p.source]
    exact hinfty 0 t
  have hz1 (t : unitInterval) : z (t, 1) = OnePoint.infty := by
    change F ((1, t), (p 1).val.2) = _
    rw [p.target]
    exact hinfty 1 t
  have hafibre (u : unitInterval) :
      z (1, u) ∉ Set.range (centreCover referenceParameter).branch := by
    rw [centre_branch, ← hend u]
    exact havoid (1, u)
  let a : Path (centreInfinity referenceParameter) (centreInfinity referenceParameter) :=
    { toFun := fun u ↦ ⟨z (1, u), hafibre u⟩
      continuous_toFun := (hz.comp (continuous_const.prodMk continuous_id)).subtype_mk hafibre
      source' := Subtype.ext (hz0 1)
      target' := Subtype.ext (hz1 1) }
  let lift : C(unitInterval × unitInterval, Configuration) :=
    ⟨fun q ↦ ⟨(H q, z q), havoid q⟩, (H.continuous.prodMk hz).subtype_mk havoid⟩
  refine ⟨a, ⟨{
    toContinuousMap := lift
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro u
    exact Subtype.ext (Prod.ext (hstart u) (hzero u (p u).val.2))
  · intro u
    exact Subtype.ext (Prod.ext (hend u) rfl)
  · intro t u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact (Subtype.ext (Prod.ext (H.source t) (hz0 t))).trans p.source.symm
    · have he : u = 1 := Set.mem_singleton_iff.mp hu
      subst u
      exact (Subtype.ext (Prod.ext (H.target t) (hz1 t))).trans p.target.symm

/-- Degree-one exactness for the projection of the full moving complement.
Source: Hatcher, Algebraic Topology, §4.2, Theorem 4.41 and Proposition 4.48. -/
private theorem referenceFibre_range_eq_ker :
    (FundamentalGroup.map (includeCentre referenceParameter)
      (centreInfinity referenceParameter)).range =
    (FundamentalGroup.map referenceParameterProjection referenceConfiguration).ker := by
  apply le_antisymm
  · rintro g ⟨a, rfl⟩
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.asHom
    have ha : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
      congrArg FundamentalGroup.fromPath hp.symm
    subst a
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p.map (includeCentre referenceParameter).continuous).map referenceParameterProjection.continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl referenceParameter))
    apply congrArg (fun q : Path referenceParameter referenceParameter ↦
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    exact Path.ext rfl
  · intro g hg
    obtain ⟨p, hp⟩ := Quotient.exists_rep g.asHom
    have he : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
      congrArg FundamentalGroup.fromPath hp.symm
    subst g
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (p.map referenceParameterProjection.continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl referenceParameter)) at hg
    obtain ⟨H⟩ := Quotient.exact (congrArg FundamentalGroup.toPath hg)
    obtain ⟨a, ha⟩ := referenceFibre_path p H
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a),
      congrArg FundamentalGroup.fromPath (Quotient.sound ha.symm)⟩

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
