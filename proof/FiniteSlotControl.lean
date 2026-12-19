import FiniteSlotOrdinary

/-!
# Common compact support for finite ordinary chains
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Interior
open Rapid Set Metric
open Placement.Linear (Model ordinary conjugate)
open Placement.Linear.Model Refinement
open AffinePlot (Point corner)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U V K : Set E} {g : Diff E} {x : AffinePlot.Plot E n}

def supported (K : Set E) (x : AffinePlot.Plot E n) := ∀ t, ∀ z ∉ K, x.val t • z = z

lemma supported.push (h : supported K x) (g : Diff E) :
    supported (Rapid.act g '' K) ((conjugate g).f x) := by
  intro t z hz
  change (AffinePlot.Stairs.transport g x).val t • z = z
  rw [AffinePlot.Stairs.transport_apply,mul_smul,mul_smul]
  have he : g⁻¹ • z ∉ K := fun e => hz ⟨_,e,smul_inv_smul g z⟩
  rw [h _ _ he,smul_inv_smul]

lemma supported.fixed (h : supported K x) (e : ∀ z ∈ K, g • z = z) :
    (conjugate g).f x = x := by
  apply AffinePlot.Plot.ext_smul
  intro t z
  change (AffinePlot.Stairs.transport g x).val t • z = _
  rw [AffinePlot.Stairs.transport_apply,mul_smul,mul_smul]
  by_cases hz : z ∈ K
  · have hg : g⁻¹ • z = z := by rw [← e z hz,inv_smul_smul,e z hz]
    have hm : x.val t • z ∈ K := by
      by_contra hn
      have eq : x.val t • z = z := (x.val t).val.injective (h t _ hn)
      exact hn (eq.symm ▸ hz)
    rw [hg,e _ hm]
  have he : g⁻¹ • z ∉ K := by
    intro hm
    have eq := e _ hm
    rw [smul_inv_smul] at eq
    exact hz (eq.symm ▸ hm)
  rw [h _ _ he,h _ _ hz,smul_inv_smul]

lemma fixed_chain {z : (ordinary E).A} (h : z ∈ span (ordinary E) n (supported K))
    (e : ∀ z ∈ K, g • z = z) : (conjugate g).linear z = z := by
  apply eq_of_span (f:=(conjugate g).linear) (g:=AddMonoidHom.id _) _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [Map.linear_gen,hx.fixed e,AddMonoidHom.id_apply]

variable [FiniteDimensional ℝ E]

lemma common_read {z : (space U).A} (h : z ∈ (space U).block n) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      (read U).linear z ∈ span (ordinary E) n (supported K) := by
  obtain ⟨F,hF,he⟩ := block_finite h
  have : Finite F := hF.to_subtype
  have hg (x : F) : Inner U (ofCompact ((read U).f x.val)) := by
    rw [read_spec]
    exact x.val.property
  choose K hk hs hp using hg
  refine ⟨_,isCompact_iUnion hk,iUnion_subset hs,?_⟩
  apply map_of_span _ he
  rintro _ ⟨x,hx,rfl⟩
  rw [Map.linear_gen]
  apply span_gen
  exact fun t z hz => hp ⟨x,hx⟩ t z (fun he => hz (mem_iUnion.mpr ⟨_,he⟩))

lemma common_all {z : (ordinary E).A} (h : z ∈ (ordinary E).block n) :
    ∃ K : Set E, IsCompact K ∧ z ∈ span (ordinary E) n (supported K) := by
  obtain ⟨F,hF,he⟩ := block_finite h
  have : Finite F := hF.to_subtype
  choose r hr using fun x : F => x.val.support
  let K := fun x : F => closedBall (0:E) (r x)
  refine ⟨⋃ x, K x,isCompact_iUnion (fun _ => isCompact_closedBall ..),?_⟩
  apply span_mono _ he
  intro x hx t z hz
  exact hr ⟨x,hx⟩ t z (lt_of_not_ge fun e => hz (mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_closedBall_zero_iff.mpr e⟩))

lemma lift_conjugate {z : (ordinary E).A} (h : z ∈ (ordinary E).grade n)
    (hz : z ∈ span (ordinary E) n (supported K)) (hk : IsCompact K)
    (e : MapsTo (Rapid.act g) K U) :
    ∃ w ∈ (space U).grade n, (read U).linear w = (conjugate g).linear z := by
  apply lift_on_span (P:=supported (Rapid.act g '' K)) _ ((conjugate g).grade h)
  · apply map_of_span _ hz
    rintro _ ⟨x,hx,rfl⟩
    rw [Map.linear_gen]
    exact span_gen (hx.push g)
  intro x hx
  have hi : Inner U (ofCompact x) :=
    ⟨_,hk.image (smooth g).continuous,e.image_subset,hx⟩
  exact ⟨⟨_,hi⟩,of_injective (read_spec _)⟩

end HaefligerThurston.FiniteSlot.Interior
