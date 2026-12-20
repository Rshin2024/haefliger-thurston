import AffinePlotBarEmbedding
import AffinePlotBox
import AffinePlotPeriodicSize
import AffinePlotDescend

/-!
# The normalized bar input after passage to the torus

The same statements hold both for the actual action on the unit torus
and for the group of smooth lifts, where one also has displacement norms.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Stairs Real

variable {ι H : Type} [Fintype ι] [Group H]
  {n p r N : ℕ} {A W T δ : ℝ}

def Placed (φ : Pieces ι →* H) (r : ℕ) (δ : ℝ) (u : Fin (n+1) → H) :=
  ∃ v : Fin (n+1) → Pieces ι,
    LocalInput (supportBall ι) r δ (fun i => (v i).val) ∧ u = φ ∘ v

structure PlacedCycle (φ : Pieces ι →* H) (p r : ℕ) (A W T : ℝ) (z : Bar H) : Prop where
  small : exp (-A*T) ≤ 1/4
  cycle : barBoundary z = 0
  count : ∃ N : ℕ, (N : ℝ) ≤ exp (W*T) ∧
    Built (bar (n:=p)) (Placed φ r (exp (-A*T))) N z

def lower (v : Fin (n+1) → Diff (Space ι)) (h : LocalInput (supportBall ι) r δ v) :
    Fin (n+1) → Pieces ι := fun i => ⟨v i,h.2 i⟩

lemma place_terms (φ : Pieces ι →* H) {z : Bar (Diff (Space ι))}
    (h : Built (bar (n:=n)) (LocalInput (supportBall ι) r δ) N z) :
    Built (bar (n:=n)) (Placed φ r δ) N (send (offGroup φ) z) := by
  apply h.map
  intro v hv
  rw [show send (offGroup φ) (bar v) = bar (φ ∘ lower v hv) from
    send_restricted _ φ (offGroup_on _) (lower v hv)]
  exact .atom ⟨_,hv,rfl⟩

lemma place_boundary (φ : Pieces ι →* H) {z : Bar (Diff (Space ι))}
    (h : Built (bar (n:=n+1)) (LocalInput (supportBall ι) r δ) N z) :
    barBoundary (send (offGroup φ) z) = send (offGroup φ) (barBoundary z) := by
  induction h with
  | zero => simp
  | @atom v hv => exact send_restricted_boundary _ φ (offGroup_on _) (lower v hv)
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | le _ _ ih => exact ih

lemma placed (φ : Pieces ι →* H) {z : Bar (Diff (Space ι))}
    (h : LocalInitial (supportBall ι) (n+1) r A W T z) :
    PlacedCycle φ (n+1) r A W T (send (offGroup φ) z) := by
  obtain ⟨N,hN,he⟩ := h.count
  exact ⟨h.small,by rw [place_boundary φ he,h.cycle,map_zero],N,hN,place_terms φ he⟩

variable {φ : Pieces ι →* H}

lemma restore_terms (hf : Function.Injective φ) {z : Bar H}
    (h : Built (bar (n:=n)) (Placed φ r δ) N z) :
    Built (bar (n:=n)) (LocalInput (supportBall ι) r δ) N (send (undo φ) z) := by
  apply h.map
  rintro _ ⟨v,hv,rfl⟩
  rw [send_inverse _ φ (undo_on _ hf)]
  exact .atom hv

lemma restore_boundary (hf : Function.Injective φ) {z : Bar H}
    (h : Built (bar (n:=n+1)) (Placed φ r δ) N z) :
    barBoundary (send (undo φ) z) = send (undo φ) (barBoundary z) := by
  induction h with
  | zero => simp
  | atom hv =>
    obtain ⟨v,_,rfl⟩ := hv
    exact send_inverse_boundary _ φ (undo_on _ hf) v
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | le _ _ ih => exact ih

lemma restored (hf : Function.Injective φ) {z : Bar H}
    (h : PlacedCycle φ (n+1) r A W T z) :
    LocalInitial (supportBall ι) (n+1) r A W T (send (undo φ) z) := by
  obtain ⟨N,hN,he⟩ := h.count
  exact ⟨h.small,by rw [restore_boundary hf he,h.cycle,map_zero],N,hN,restore_terms hf he⟩

lemma round_trip (hf : Function.Injective φ) {z : Bar (Diff (Space ι))}
    (h : Built (bar (n:=n)) (LocalInput (supportBall ι) r δ) N z) :
    send (undo φ) (send (offGroup φ) z) = z := by
  induction h with
  | zero => simp
  | @atom v hv =>
    rw [show send (offGroup φ) (bar v) = bar (φ ∘ lower v hv) from
      send_restricted _ φ (offGroup_on _) (lower v hv),send_inverse _ φ (undo_on _ hf)]
    rfl
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | le _ _ ih => exact ih

lemma Placed.based {u : Fin (n+1) → H} (h : Placed φ r δ u) :
    u (Fin.last n) = 1 := by
  obtain ⟨v,hv,rfl⟩ := h
  have e : v (Fin.last n) = 1 := Subtype.ext hv.1.1
  rw [Function.comp_apply,e,map_one]

lemma Placed.size {u : Fin (n+1) → Lifts ι} (h : Placed extend r δ u) (i j) :
    torusGauge (u i * (u j)⁻¹) (max r 1) ≤ δ := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [Function.comp_apply,Function.comp_apply,extension_ratio]
  exact hv.1.2.2 i j

lemma Placed.initial {u : Fin (n+1) → Lifts ι} (h : Placed extend r δ u) (hd : δ ≤ 1/4) :
    u (Fin.last n) = 1 ∧ (∀ i j, torusGauge (u i * (u j)⁻¹) 1 ≤ δ) ∧
      (∀ i, torusGauge (u i) r ≤ 1) := by
  refine ⟨h.based,?_⟩
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨_,_,ha,hb⟩ := hv.1.initial hd
  simp only [Function.comp_apply,extension_ratio,extension_gauge]
  exact ⟨ha,hb⟩

end HaefligerThurston.AffinePlot.Sheets
