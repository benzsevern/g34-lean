module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionDefs
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPositiveChartProofs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
theorem markedPlumbingTransportedAmbientMove_aux
    (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i)
    (t : marked_smoothing_domain (markedRootPlumbingChart e))
    (z : (markedPlumbingTransportedFamily e he
      (markedPlumbingSlitReference e he)).puncturedBase) :
    ((markedPlumbingTransportedChart e he).move t z).val =
      MarkedReferencePrymMotion.move e t z.val := by
  let b₀ := markedPlumbingSlitReference e he
  let M := markedPlumbingTransportedFamily_marking e he
  let hb := M.2.2.choose
  have hret := M.2.2.choose_spec.choose_spec.1 t z
  let S := markedPlumbingSelectedCover e he
  let y : (S b₀).puncturedBase := Homeomorph.setCongr
    (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) (hb b₀).symm) z
  have hc : (fun parameter ↦ (S parameter).branch) = markedPlumbingBaseBranches e :=
    funext fun parameter ↦ (markedPrintedCover_marking (markedPlumbingSlitIndex e he parameter)).2
  let q : ↥(Set.range (markedPlumbingBaseBranches e b₀))ᶜ :=
    ⟨y.val, (congrFun hc b₀) ▸ y.property⟩
  calc
    _ = ((markedPlumbingPositiveChart e he).move t y).val := hret
    _ = ((markedPlumbingBaseChart e).move t q).val :=
      MarkedPlumbingPositiveChartProofs.sharedChart_move_val e he t y q rfl
    _ = _ := MarkedReferencePrymMotion.baseChart_move_val e t q

end HodgeLean.Foundations.Program.G34Native
