module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit

/-! Implication from marked monodromy agreement to local endpoint comparisons.
Scope is a fixed vertical fibre. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17

namespace MarkedCompactFibreLocalGraphProofs

/-- The local graph interface for `printed_centre_square_disc_aux`.
Source: the centred affine square chart. -/
theorem printed_centre_square_disc
    (b : B) (j : Fin 20) (x : (centreCover b).C)
    (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc)),
      f ⟨0, by norm_num⟩ = x ∧ d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      (∀ z, z.val ≠ 0 → (d z).val ≠ 0) ∧
      ∀ z, (centreCover b).map (f z) =
        ((MarkedFullBaseChart.position b j +
          (MarkedFullBaseGlobalSheet.radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ) :=
  printed_centre_square_disc_aux b j x hx

/-- The local graph interface for `printed_square_disc_match_patch_aux`.
Source: the based regular cover comparison. -/
theorem printed_square_disc_match_patch
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc))
    (hd₀ : d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩)
    (hd : ∀ z, z.val ≠ 0 → (d z).val ≠ 0)
    (hf : ∀ z, (centreCover b).map (f z) =
        ((MarkedFullBaseChart.position b j +
          (MarkedFullBaseGlobalSheet.radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ)) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b)
      (g : C(PowerDisc.Disc, PowerDisc.Disc)),
      a.label = j ∧ g ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      ∀ z, z.val ≠ 0 →
        (g z).val ≠ 0 ∧ (f z, attachedFibreDisc a u hu (g z)) ∈ printedFibrePathGraph h b :=
  printed_square_disc_match_patch_aux hcover h b j f d hd₀ hd hf

end MarkedCompactFibreLocalGraphProofs

/-- The local graph interface for `printed_centre_graph_sequence_aux`.
Source: the centred square-chart sequence. -/
theorem printed_centre_graph_sequence
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
      a.label = j ∧ ∃ q : ℕ → (centreCover b).C × PowerDisc.Disc,
        Filter.Tendsto q Filter.atTop (𝓝 (x, (⟨0, by norm_num⟩ : PowerDisc.Disc))) ∧
        ∀ n, (q n).2.val ≠ 0 ∧ ((q n).1, attachedFibreDisc a u hu (q n).2) ∈
          printedFibrePathGraph h b :=
  printed_centre_graph_sequence_aux hcover h b j x hx

/-- Match a printed branch point with the punctured endpoint graph in one attached disc.
Source: Forster, Lectures on Riemann Surfaces, §2.1, and the based power-disc comparison. -/
theorem printed_centre_mem_local_graph_closure
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
      a.label = j ∧
      (x, (⟨0, by norm_num⟩ : PowerDisc.Disc)) ∈
        closure {p : (centreCover b).C × PowerDisc.Disc |
          p.2.val ≠ 0 ∧ (p.1, attachedFibreDisc a u hu p.2) ∈ printedFibrePathGraph h b} :=
  printed_centre_mem_local_graph_closure_aux hcover h b j x hx

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
      a.label = j ∧
      (x, (⟨0, by norm_num⟩ : PowerDisc.Disc)) ∈
        closure {p : (centreCover b).C × PowerDisc.Disc |
          p.2.val ≠ 0 ∧ (p.1, attachedFibreDisc a u hu p.2) ∈ printedFibrePathGraph h b} :=
  printed_centre_mem_local_graph_closure hcover h b j x hx

/-- Read the two endpoints of the based path comparison on the regular fibres.
Source: Hatcher, Algebraic Topology, §1.3, and vertical_orbit_exhaustion_aux. -/
theorem punctured_fibre_path_graph_unique
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x : (centreCover b).C, (centreCover b).map x ∉ Set.range (centreCover b).branch →
      ∃! y : CompactFibre b, (x, y) ∈ printedFibrePathGraph h b) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 ∉ Set.range (centreCover b).branch →
      ∃! x : (centreCover b).C, (x, y) ∈ printedFibrePathGraph h b) :=
  punctured_fibre_path_graph_unique_aux hcover h b

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x : (centreCover b).C, (centreCover b).map x ∉ Set.range (centreCover b).branch →
      ∃! y : CompactFibre b, (x, y) ∈ printedFibrePathGraph h b) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 ∉ Set.range (centreCover b).branch →
      ∃! x : (centreCover b).C, (x, y) ∈ printedFibrePathGraph h b) :=
  punctured_fibre_path_graph_unique hcover h b

/-- Restrict the closure of the path graph to the regular covering charts.
Source: Hatcher, Algebraic Topology, §1.3, Proposition 1.37, and closedness of a continuous graph. -/
theorem punctured_fibre_mem_closure_iff_path_graph
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (x : (centreCover b).C) (y : CompactFibre b)
    (hregular : ((centreCover b).map x ∉ Set.range (centreCover b).branch) ∨
      ((baseMap y.val).2 ∉ Set.range (centreCover b).branch)) :
    (x, y) ∈ closure (printedFibrePathGraph h b) ↔ (x, y) ∈ printedFibrePathGraph h b :=
  punctured_fibre_mem_closure_iff_path_graph_aux hcover h b x y hregular

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (x : (centreCover b).C) (y : CompactFibre b)
    (hregular : ((centreCover b).map x ∉ Set.range (centreCover b).branch) ∨
      ((baseMap y.val).2 ∉ Set.range (centreCover b).branch)) :
    (x, y) ∈ closure (printedFibrePathGraph h b) ↔ (x, y) ∈ printedFibrePathGraph h b :=
  punctured_fibre_mem_closure_iff_path_graph hcover h b x y hregular


section

open MarkedFullBaseGlobalSheet (centre_branch includeCentre referenceParameter radius powered_positions_separated)
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (centredSphereMove)
open MarkedMovingDiscFill (discModelPoint discSheetProjection movingDiscChart)

-- The based seam selects the positive root over the positive real quarter.
example (a : Patch) (hq : a.sheet.val.1.2.val = (1 / 4 : ℂ)) :
    let half : PowerDisc.Punctured := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
    seam a (a.sheet.val.1.1, half) = a.sheet.val.2 := by
  dsimp only
  have hroot : (discModelPoint a.sheet).2.val = (1 / 2 : ℂ) := by
    change Complex.exp (Complex.log a.sheet.val.1.2.val / 2) = (1 / 2 : ℂ)
    rw [hq]
    let q : ℂ := (Real.log (1 / 2) : ℝ)
    have hexp : Complex.exp q = (1 / 2 : ℂ) := by
      change Complex.exp (↑(Real.log (1 / 2 : ℝ))) = _
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] <;> norm_num
    have hquarter : Complex.exp (q + q) = (1 / 4 : ℂ) := by
      rw [Complex.exp_add, hexp]
      norm_num
    have him : (q + q).im = 0 := by simp only [q, Complex.add_im, Complex.ofReal_im, add_zero]
    have hlog : Complex.log (1 / 4 : ℂ) = q + q := by
      rw [← hquarter]
      exact Complex.log_exp (by rw [him]; linarith [Real.pi_pos])
        (by rw [him]; exact Real.pi_pos.le)
    rw [hlog, show (q + q) / 2 = q by ring, hexp]
  have hpoint : discModelPoint a.sheet =
      (a.sheet.val.1.1, ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩) :=
    Prod.ext rfl (Subtype.ext hroot)
  rw [← hpoint, seam, a.based]

-- Compute the printed lift and the attached seam over the same nonzero coordinate.
set_option maxHeartbeats 400000 in
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = referenceParameter) :
    let plus : PowerDisc.Punctured := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
    let minus : PowerDisc.Punctured := ⟨-(1 / 2), by norm_num [norm_div, Complex.norm_two]⟩
    let fill := fun z : PowerDisc.Punctured ↦ (⟨z.val, z.property.2⟩ : PowerDisc.Disc)
    let yPlus := attachedFibreDisc a u hu (fill plus)
    let yMinus := attachedFibreDisc a u hu (fill minus)
    let t := centredSphereMove a.centre u.val
      ((position a.centre a.label + (radius a.centre : ℂ) * (1 / 4) : ℂ) : OnePoint ℂ)
    ∃ xPlus xMinus, (xPlus, yPlus) ∈ printedFibrePathGraph h referenceParameter ∧
      (xMinus, yMinus) ∈ printedFibrePathGraph h referenceParameter ∧
      (centreCover referenceParameter).map xPlus = t ∧
      (centreCover referenceParameter).map xMinus = t ∧
      (baseMap yPlus.val).2 = t ∧ (baseMap yMinus.val).2 = t ∧ yPlus ≠ yMinus := by
  dsimp only
  let plus : PowerDisc.Punctured := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
  let minus : PowerDisc.Punctured := ⟨-(1 / 2), by norm_num [norm_div, Complex.norm_two]⟩
  let fill := fun z : PowerDisc.Punctured ↦ (⟨z.val, z.property.2⟩ : PowerDisc.Disc)
  let y := fun z ↦ attachedFibreDisc a u hu (fill z)
  let t := centredSphereMove a.centre u.val
    ((position a.centre a.label + (radius a.centre : ℂ) * (1 / 4) : ℂ) : OnePoint ℂ)
  change ∃ xPlus xMinus, (xPlus, y plus) ∈ printedFibrePathGraph h referenceParameter ∧
    (xMinus, y minus) ∈ printedFibrePathGraph h referenceParameter ∧
    (centreCover referenceParameter).map xPlus = t ∧
    (centreCover referenceParameter).map xMinus = t ∧
    (baseMap (y plus).val).2 = t ∧ (baseMap (y minus).val).2 = t ∧ y plus ≠ y minus
  have hatt (z : PowerDisc.Punctured) : (y z).val = attach (.inl (seam a (u, z))) := by
    apply Quotient.sound
    change pointLabel (.inr ⟨a, u, fill z⟩) = pointLabel (.inl (seam a (u, z)))
    have hz : (fill z).val ≠ 0 := z.property.1
    simp only [pointLabel, dif_neg hz] <;> rfl
  have hproj (z : PowerDisc.Punctured) (hz : z.val ^ 2 = (1 / 4 : ℂ)) :
      (baseMap (y z).val).2 = t := by
    have hp := congrArg Prod.snd (MarkedCompactTotalProofs.baseMap_patchMap a (u, fill z))
    change (baseMap (y z).val).2 =
      centredSphereMove a.centre u.val
        ((position a.centre a.label + (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ) at hp
    rw [hz] at hp
    exact hp
  have hmatch (z : PowerDisc.Punctured) (hz : z.val ^ 2 = (1 / 4 : ℂ)) :
      ∃ x, (x, y z) ∈ printedFibrePathGraph h referenceParameter ∧
        (centreCover referenceParameter).map x = t := by
    let w := seam a (u, z)
    let q := MarkedFullBaseGlobalSheet.projection w
    have hparam : q.val.1 = referenceParameter :=
      (congrArg (fun v ↦ (baseMap v).1) (hatt z).symm).trans (y z).property
    have hregular : q.val.2 ∉ range (centreCover referenceParameter).branch := by
      rintro ⟨j, hj⟩
      exact q.property ⟨j, by rw [hparam, ← centre_branch]; exact hj⟩
    let s : (centreCover referenceParameter).puncturedBase := ⟨q.val.2, hregular⟩
    obtain ⟨p, hp⟩ := vertical_orbit_exhaustion_aux hcover referenceParameter s w
      (Subtype.ext (Prod.ext hparam rfl))
    let lift := (centreCover referenceParameter).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      p (Classical.choose (h referenceParameter))
    have hprinted : (centreCover referenceParameter).map lift.val.val = s.val :=
      congrArg Subtype.val (show (centreCover referenceParameter).puncturedMap lift.val = s from lift.property)
    have hseam := (a.comparison (u, z)).val.property
    change q = movingDiscChart a.centre (powered_positions_separated a.centre).1
      (powered_positions_separated a.centre).2 a.parameter a.label
        (discSheetProjection a.sheet (a.comparison (u, z))) at hseam
    rw [a.over_base] at hseam
    have hprintedCoord := congrArg (fun v : MarkedFullBaseDescent.Configuration ↦ v.val.2) hseam
    change s.val = centredSphereMove a.centre u.val
      ((position a.centre a.label + (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ)
      at hprintedCoord
    rw [hz] at hprintedCoord
    exact ⟨lift.val.val, ⟨s, p, rfl, (hatt z).trans (congrArg (fun v ↦ attach (.inl v)) hp.symm)⟩,
      hprinted.trans hprintedCoord⟩
  have hsPlus : plus.val ^ 2 = (1 / 4 : ℂ) := by
    change (1 / 2 : ℂ) ^ 2 = 1 / 4
    norm_num
  have hsMinus : minus.val ^ 2 = (1 / 4 : ℂ) := by
    change (-(1 / 2) : ℂ) ^ 2 = 1 / 4
    norm_num
  obtain ⟨xp, hxp, hpp⟩ := hmatch plus hsPlus
  obtain ⟨xm, hxm, hpm⟩ := hmatch minus hsMinus
  refine ⟨xp, xm, hxp, hxm, hpp, hpm, hproj plus hsPlus, hproj minus hsMinus, ?_⟩
  intro he
  have hs : seam a (u, plus) = seam a (u, minus) := by
    have hq := (hatt plus).symm.trans ((congrArg Subtype.val he).trans (hatt minus))
    have hl : pointLabel (.inl (seam a (u, plus))) =
        pointLabel (.inl (seam a (u, minus))) := Quotient.exact hq
    exact Sum.inl.inj hl
  have hbase : discSheetProjection a.sheet (a.comparison (u, plus)) =
      discSheetProjection a.sheet (a.comparison (u, minus)) := by
    rw [a.over_base, a.over_base]
    exact Prod.ext rfl (Subtype.ext (hsPlus.trans hsMinus.symm))
  have hc : a.comparison (u, plus) = a.comparison (u, minus) :=
    Subtype.ext (Subtype.ext (Prod.ext hbase hs))
  have hn := congrArg (fun z : pathComponent a.parameter × PowerDisc.Punctured ↦ z.2.val)
    (a.comparison.injective hc)
  change (1 / 2 : ℂ) = -(1 / 2) at hn
  norm_num at hn

end

-- Work in two real coordinates with displayed centres 2 and 5.
private def reflectedRegularGraph : Set (ℝ × ℝ) :=
  {p | p.1 ≠ 2 ∧ p.2 = 7 - p.1}

private theorem reflectedRegularGraph_subset_closed :
    closure reflectedRegularGraph ⊆ {p : ℝ × ℝ | p.2 = 7 - p.1} := by
  apply closure_minimal
  · intro p hp
    exact (show p.1 ≠ 2 ∧ p.2 = 7 - p.1 from hp).2
  · exact isClosed_eq continuous_snd (continuous_const.sub continuous_fst)

-- A nonzero disc coordinate pairs 5/2 with 9/2; the opposite sign would give 11/2.
example :
    ((2 : ℝ), (0 : ℝ)) ∈ closure {p : ℝ × ℝ |
      p.2 ≠ 0 ∧ (p.1, 5 + p.2) ∈ reflectedRegularGraph} ∧
      ((5 / 2 : ℝ), 5 + (-1 / 2 : ℝ)) ∈ reflectedRegularGraph ∧
      ((5 / 2 : ℝ), 5 + (1 / 2 : ℝ)) ∉ reflectedRegularGraph ∧
      11 + ((5 / 2 : ℝ) - 2) ^ 2 = 45 / 4 ∧
      11 + ((-1 / 2 : ℝ)) ^ 2 = 45 / 4 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · let f : ℝ → ℝ × ℝ := fun t ↦ (2 - t, t)
    have hf : Continuous f := (continuous_const.sub continuous_id).prodMk continuous_id
    have hm : MapsTo f ({0}ᶜ : Set ℝ) {p : ℝ × ℝ |
        p.2 ≠ 0 ∧ (p.1, 5 + p.2) ∈ reflectedRegularGraph} := by
      intro t ht
      change t ≠ 0 at ht
      change t ≠ 0 ∧ (2 - t ≠ 2 ∧ 5 + t = 7 - (2 - t))
      exact ⟨ht, fun he ↦ ht (by linarith), by ring⟩
    have hc := hm.closure hf (dense_compl_singleton (0 : ℝ) 0)
    simpa only [f, sub_zero] using hc
  · change (5 / 2 : ℝ) ≠ 2 ∧ 5 + (-1 / 2) = 7 - 5 / 2
    norm_num
  · intro h
    have he : 5 + (1 / 2 : ℝ) = 7 - 5 / 2 :=
      (show (5 / 2 : ℝ) ≠ 2 ∧ 5 + (1 / 2 : ℝ) = 7 - 5 / 2 from h).2
    norm_num at he

-- Compute the forward and inverse regular partners independently.
example :
    (∃! y : ℝ, ((5 / 2 : ℝ), y) ∈ reflectedRegularGraph) ∧
    (∃! x : ℝ, (x, (9 / 2 : ℝ)) ∈ reflectedRegularGraph) := by
  constructor
  · refine ⟨9 / 2, ?_, ?_⟩
    · change (5 / 2 : ℝ) ≠ 2 ∧ 9 / 2 = 7 - 5 / 2
      norm_num
    · intro y hy
      have he := (show (5 / 2 : ℝ) ≠ 2 ∧ y = 7 - 5 / 2 from hy).2
      linarith
  · refine ⟨5 / 2, ?_, ?_⟩
    · change (5 / 2 : ℝ) ≠ 2 ∧ 9 / 2 = 7 - 5 / 2
      norm_num
    · intro x hx
      have he := (show x ≠ 2 ∧ (9 / 2 : ℝ) = 7 - x from hx).2
      linarith

private theorem reflected_pair_mem_closure (t : ℝ) :
    (t, 7 - t) ∈ closure reflectedRegularGraph := by
  let f : ℝ → ℝ × ℝ := fun x ↦ (x, 7 - x)
  have hf : Continuous f := continuous_id.prodMk (continuous_const.sub continuous_id)
  have hm : MapsTo f ({2}ᶜ : Set ℝ) reflectedRegularGraph := by
    intro x hx
    change x ≠ 2 ∧ 7 - x = 7 - x
    exact ⟨hx, rfl⟩
  exact hm.closure hf (dense_compl_singleton (2 : ℝ) t)

-- The regular pair lies in both relations, and the crossed pair lies in neither.
example :
    ((5 / 2 : ℝ), (9 / 2 : ℝ)) ∈ reflectedRegularGraph ∧
    ((5 / 2 : ℝ), (9 / 2 : ℝ)) ∈ closure reflectedRegularGraph ∧
    ((5 / 2 : ℝ), (11 / 2 : ℝ)) ∉ reflectedRegularGraph ∧
    ((5 / 2 : ℝ), (11 / 2 : ℝ)) ∉ closure reflectedRegularGraph := by
  have hp : ((5 / 2 : ℝ), (9 / 2 : ℝ)) ∈ reflectedRegularGraph := by
    change (5 / 2 : ℝ) ≠ 2 ∧ 9 / 2 = 7 - 5 / 2
    norm_num
  have hn : (11 / 2 : ℝ) ≠ 7 - 5 / 2 := by norm_num
  have hc : ((5 / 2 : ℝ), (9 / 2 : ℝ)) ∈ closure reflectedRegularGraph := by
    have he : (9 / 2 : ℝ) = 7 - 5 / 2 := by norm_num
    rw [he]
    exact reflected_pair_mem_closure (5 / 2)
  exact ⟨hp, hc, fun h ↦ hn ((show (5 / 2 : ℝ) ≠ 2 ∧
    (11 / 2 : ℝ) = 7 - 5 / 2 from h).2),
    fun h ↦ hn (reflectedRegularGraph_subset_closed h)⟩

-- At the centre, closure adds a pair, so the regularity guard is necessary.
example :
    ((2 : ℝ), (5 : ℝ)) ∈ closure reflectedRegularGraph ∧
    ((2 : ℝ), (5 : ℝ)) ∉ reflectedRegularGraph := by
  constructor
  · have he : (5 : ℝ) = 7 - 2 := by norm_num
    rw [he]
    exact reflected_pair_mem_closure 2
  · intro h
    exact (show (2 : ℝ) ≠ 2 ∧ (5 : ℝ) = 7 - 2 from h).1 rfl

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
