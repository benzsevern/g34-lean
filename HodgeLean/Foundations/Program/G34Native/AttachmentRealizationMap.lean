module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealization

@[expose] public section

/-! # The continuous map induced by labelled characteristic maps -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every compatible family of characteristic maps induces a continuous map from the quotient.
Source: Hatcher, Algebraic Topology, §2.1, universal property of the realization. -/
def attachmentRealizationMap {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] (F : hg8_DeltaMap g T) :
    C(AttachmentRealization g, T) := by
  let f : AttachmentPieces g → T := Sum.elim (fun z => F.vert z.1)
    (Sum.elim (fun z => F.edge z.1 z.2) (fun z => F.tri z.1 z.2))
  have hc₀ : Continuous (fun z : Σ _ : hg2_Vert g, Unit => F.vert z.1) :=
    continuous_sigma (fun v => (continuous_const : Continuous (fun _ : Unit => F.vert v)))
  have hc₁ : Continuous (fun z : Σ _ : hg2_Edge G r, unitInterval => F.edge z.1 z.2) :=
    continuous_sigma (fun ε => (F.edge ε).continuous)
  have hc₂ : Continuous (fun z : Σ _ : hg2_Tri G r, Convexity.StdSimplex ℝ (Fin 3) => F.tri z.1 z.2) :=
    continuous_sigma (fun τ => (F.tri τ).continuous)
  have hc : Continuous f := continuous_sum_dom.mpr
    ⟨hc₀, continuous_sum_dom.mpr ⟨hc₁, hc₂⟩⟩
  have hr : ∀ p q, (attachmentSetoid g).r p q → f p = f q := by
    intro p q h
    induction h with
    | rel p q h =>
        rcases h with ⟨ε, rfl, rfl⟩ | ⟨ε, rfl, rfl⟩ | ⟨τ, k, t, rfl, rfl⟩
        · exact (F.ends ε).1
        · exact (F.ends ε).2
        · have hf : hg5_face (F.tri τ) k = F.edge (attachmentFace g τ k) := by
            fin_cases k
            · simpa [attachmentFace] using (F.faces τ).1
            · simpa [attachmentFace] using (F.faces τ).2.1
            · simpa [attachmentFace] using (F.faces τ).2.2
          exact congrArg (fun e : C(unitInterval, T) => e t) hf
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ⟨Quotient.lift f hr, hc.quotient_lift hr⟩

#print axioms attachmentRealizationMap

/-- The universal map of the quotient's own characteristic maps is the identity.
Source: Hatcher, Algebraic Topology, §2.1; universal property of the quotient realization. -/
theorem attachment_realization_map_self {G : Type} [Group G] {r : ℕ} (g : Fin r → G) :
    attachmentRealizationMap (attachmentDelta g) = ContinuousMap.id (AttachmentRealization g) := by
  ext z
  refine Quotient.inductionOn z ?_
  intro p
  rcases p with ⟨v, u⟩ | ⟨ε, t⟩ | ⟨τ, a⟩
  · cases u
    rfl
  · rfl
  · rfl

#print axioms attachment_realization_map_self
end HodgeLean.Foundations.Program.G34Native
