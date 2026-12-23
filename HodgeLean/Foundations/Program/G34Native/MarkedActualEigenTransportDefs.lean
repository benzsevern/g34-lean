module
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityAction
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportChecksProofs
public import HodgeLean.Foundations.Program.G34Native.CompactMovePairingChecks

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport

open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedPrintedUnitSlit (point select)

local notation "B" => boundary_punctured 17
local notation "o" => FundamentalGroupoid.mk
local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "H" => periods hcover hmono walks
local notation "Fil" => filtration hcover hmono walks
local notation "Q" => form hcover hmono walks
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H Fil Q)

set_option hygiene false in
local notation "VHS" => b2b_vhs (Fin 17 → ℂ) H Fil Q hT1_12

variable
    (hT2 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re),
      ((VHS).F 1 b).map (((integralAssembly hcover hmono walks hT1_12).choose b hb).toLinearMap.baseChange ℂ) =
        b60c_F ((Prym).fiber (select (point b hb))))
    (hT3 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (VHS).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))

local notation "data" => integralData hcover hmono walks hT1_12 hT2 hT3
local notation "D" => Subtype.val data
local notation "T" => MarkedPhiSlitTransportChecksProofs.complexTransportFunctor
  (d1_PolarizedVHS.L (MarkedDiagonalIntegralDataOf.variation D))
local notation "lambda" => (2 * hp_embed g34b_ω + 1)
local notation "ref" => boundary_cover 17 (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D)

open MarkedFullBasePlaneStability
  (exists_flat_prym_lattice_action assembly_flat_operator_of_lattice_action
   integralData_variation_compare exists_flat_compare_of_assembly)

set_option maxHeartbeats 400000 in
/-- The rational dual action on the assembled VHS is flat and agrees with the printed
Prym action in the period-evaluation comparison on the positive slit.
Source: G34 v1.5, §3.2, proof of Lemma 3.5. -/
theorem actualRationalAction_exists :
    ∃ A : ∀ b, Module.End ℚ ((D).variation.L.fiber b),
      (∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        (D).variation.L.transport p (A b x) = A d ((D).variation.L.transport p x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (D).compare b hb (A b x) =
          ((Prym).fiber (select ⟨_, (D).chart_mem b hb⟩)).W.J ((D).compare b hb x) := by
  obtain ⟨τ, -, hτ, hadj⟩ := exists_flat_prym_lattice_action hcover hmono walks
  obtain ⟨A, hA, hmark⟩ :=
    assembly_flat_operator_of_lattice_action hcover hmono walks hT1_12 τ hτ hadj
  obtain ⟨hv, hc⟩ := integralData_variation_compare hcover hmono walks hT1_12 hT2 hT3
  exact exists_flat_compare_of_assembly D VHS
    (integralAssembly hcover hmono walks hT1_12).choose (Subtype.property data) hv hc A hA hmark

/-- The scalar extension of the flat rational dual action on the actual saturated Prym periods.
Source: G34 v1.5, §3.2, Lemmas 3.3 and 3.5. -/
def actualComplexAction (b : B) : Module.End ℂ ((T).obj (o b)) :=
  ((actualRationalAction_exists hT1_12 hT2 hT3).choose b).baseChange ℂ

example :
    ∃ A : ∀ b, Module.End ℚ ((D).variation.L.fiber b),
      ∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        (D).variation.L.transport p (A b x) = A d ((D).variation.L.transport p x) := by
  obtain ⟨A, hflat, -⟩ := actualRationalAction_exists hT1_12 hT2 hT3
  exact ⟨A, hflat⟩

example (b : B) : actualComplexAction hT1_12 hT2 hT3 b 0 = 0 := map_zero _

set_option maxHeartbeats 400000 in
private theorem complexAction_comm (b d : B) (p : o b ⟶ o d) :
    ((T).map p).hom ∘ₗ actualComplexAction hT1_12 hT2 hT3 b =
      actualComplexAction hT1_12 hT2 hT3 d ∘ₗ ((T).map p).hom := by
  let L := (D).variation.L
  let A := (actualRationalAction_exists hT1_12 hT2 hT3).choose
  have ha : (L.functor.map p).hom ∘ₗ A b = A d ∘ₗ (L.functor.map p).hom :=
    LinearMap.ext fun x ↦ (actualRationalAction_exists hT1_12 hT2 hT3).choose_spec.1 p x
  change ((L.functor.map p).hom.baseChange ℂ) ∘ₗ (A b).baseChange ℂ =
    (A d).baseChange ℂ ∘ₗ (L.functor.map p).hom.baseChange ℂ
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ha]

set_option maxHeartbeats 400000 in
/-- Restrict actual complex transport to the eigenspaces for a specified scalar.
Source: G34 v1.5, §3.2, proof of Lemma 3.5, and §8.2, proof of Lemma 8.3. -/
def actualEigenTransportAt (μ : ℂ) : FundamentalGroupoid B ⥤ ModuleCat ℂ where
  obj b := ModuleCat.of ℂ ((actualComplexAction hT1_12 hT2 hT3 b.as).eigenspace μ)
  map {b d} p := ModuleCat.ofHom (((T).map p).hom.restrict fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc
      actualComplexAction hT1_12 hT2 hT3 d.as (((T).map p).hom x) =
          ((T).map p).hom (actualComplexAction hT1_12 hT2 hT3 b.as x) :=
        (LinearMap.congr_fun (complexAction_comm hT1_12 hT2 hT3 b.as d.as p) x).symm
      _ = μ • ((T).map p).hom x := by rw [hx, map_smul])
  map_id b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((T).map (𝟙 b)).hom x.val = x.val
    rw [CategoryTheory.Functor.map_id] <;> rfl
  map_comp p q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((T).map (p ≫ q)).hom x.val = ((T).map q).hom (((T).map p).hom x.val)
    rw [CategoryTheory.Functor.map_comp] <;> rfl

example (μ : ℂ) (b : B) :
    (actualEigenTransportAt hT1_12 hT2 hT3 μ).obj (o b) =
      ModuleCat.of ℂ ((actualComplexAction hT1_12 hT2 hT3 b).eigenspace μ) := rfl

/-- Actual complex transport on the selected eigenspace of the printed Prym action.
Source: G34 v1.5, §8.2, proof of Lemma 8.3, and §9 for the G34 family. -/
def actualEigenTransport : FundamentalGroupoid B ⥤ ModuleCat ℂ :=
  actualEigenTransportAt hT1_12 hT2 hT3 lambda

example (b d : B) (p : o b ⟶ o d)
    (x : (actualEigenTransport hT1_12 hT2 hT3).obj (o b)) :
    (((actualEigenTransport hT1_12 hT2 hT3).map p).hom x).val = ((T).map p).hom x.val := rfl

set_option maxHeartbeats 400000 in
/-- The fibrewise subtype maps include the selected eigenspaces in the actual VHS transport.
Source: G34 v1.5, §3.2, proof of Lemma 3.5, and §8.2, proof of Lemma 8.3. -/
def actualEigenInclusion : actualEigenTransport hT1_12 hT2 hT3 ⟶ T where
  app b := ModuleCat.ofHom ((actualComplexAction hT1_12 hT2 hT3 b.as).eigenspace lambda).subtype
  naturality _ _ _ := rfl

example (b : B) :
    ((actualEigenInclusion hT1_12 hT2 hT3).app (o b)).hom =
      ((actualComplexAction hT1_12 hT2 hT3 b).eigenspace lambda).subtype := rfl

#print axioms actualComplexAction
#print axioms actualEigenTransportAt
#print axioms actualEigenTransport
#print axioms actualEigenInclusion

end HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
