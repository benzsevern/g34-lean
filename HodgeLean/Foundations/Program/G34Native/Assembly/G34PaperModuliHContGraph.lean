module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliHContProperGraph
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliHContTorus

@[expose] public section

open Topology
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont

local notation "T" => (Fin 16 → UnitAddCircle)

/-- A lift through a proper map is continuous when its graph is the locus of one degree-one
pullback in a continuous torus family over the possible lifts.
Source: G34 v1.5, §2.1 `subsec:moduli` (TeX lines 149–151) and §6 `lem:locus`
(checked against source). -/
theorem continuous_of_degreeOnePullback_recognizes_lift
    {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : IsProperMap p) (q : B → Y) (hq : Continuous q)
    (r : B → X) (hr : ∀ b, p (r b) = q b)
    (F : C({z : B × X // p z.2 = q z.1} × T, T)) (u : C(T, T))
    (h : ∀ z : {z : B × X // p z.2 = q z.1},
      sheafPullback (TopCat.ofHom
          (F.comp ((ContinuousMap.const T z).prodMk (ContinuousMap.id T)))) 1 =
        sheafPullback (TopCat.ofHom u) 1 ↔ z.1.2 = r z.1.1) :
    Continuous r := by
  let S := {z : B × X | p z.2 = q z.1}
  have hS : IsClosed S := isClosed_eq (hp.continuous.comp continuous_snd)
    (hq.comp continuous_fst)
  let Good : Set S := {z | sheafPullback (TopCat.ofHom
    (F.comp ((ContinuousMap.const T z).prodMk (ContinuousMap.id T)))) 1 =
      sheafPullback (TopCat.ofHom u) 1}
  have hGood : IsClosed Good := isClosed_degreeOnePullback_eq_torus F u
  have he : Subtype.val '' Good = {z : B × X | z.2 = r z.1} := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (h v).mp hv
    · intro hz
      have hbase : z ∈ S := (congrArg p hz).trans (hr z.1)
      exact ⟨⟨z, hbase⟩, (h ⟨z, hbase⟩).mpr hz, rfl⟩
  exact continuous_of_isClosed_graph_over_proper p hp q hq r hr
    (he ▸ hS.isClosedEmbedding_subtypeVal.isClosedMap Good hGood)

#print axioms continuous_of_degreeOnePullback_recognizes_lift

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont
