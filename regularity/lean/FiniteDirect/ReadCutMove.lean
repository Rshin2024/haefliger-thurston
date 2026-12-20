import FiniteDirect.Order
import FiniteDirect.ReadCutBlend
import FiniteDirect.ReadCutProduct

/-!
# Reweighting a germ point with a fixed finite list of live cuts

The initial frame is supplied at the first cut. The result varies
continuously in the point, the frame, the time, and the final weights.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval Classical
open Hur (S insert)
open Filter

variable {n m k : ℕ} {r s : IX m → ℝ} {t : S k} {p : IX m → IX k}

def Ready (r : IX m → ℝ) (z : BGamma n) : Prop :=
  ∀ i, Live (gamma (Model n)) (r i) z

lemma ready_open (r : IX m → ℝ) (n : ℕ) : IsOpen {z : BGamma n | Ready r z} := by
  unfold Ready
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun _ => isOpen_live _ _)

lemma ready_cell (r : IX m → ℝ) (t : S k) (a : Strings (Model n) k) :
    Ready r ((gamma _).cell t a) ↔ ∀ i, ∃ j, At t (r i) j := Iff.rfl

def piece (r : IX m → ℝ) (t : S k) (a : Strings (Model n) k)
    (g : Axes n) (u : I) (w : S m) : Framed n :=
  if ∀ i, ∃ j, At t (r i) j then blend (pick t ∘ r) t a g u w else basepoint n

lemma piece_at (a : Strings (Model n) k) (g : Axes n) (u : I) (w : S m)
    (e : ∀ i, At t (r i) (p i)) :
    piece r t a g u w = blend p t a g u w := by
  have h : ∀ i, ∃ j, At t (r i) j := fun i => ⟨_,e i⟩
  have eq : pick t ∘ r = p := funext (fun i => pick_eq (e i))
  rw [piece,ite_eq_left h,eq]

lemma piece_face (i : IX (k+1)) (r : IX m → ℝ) (t : S k)
    (a : Strings (Model n) (k+1)) (g : Axes n) (u : I) (w : S m) :
    piece r (insert i t) a g u w = piece r t (restrictΓ _ i.succAbove a) g u w := by
  by_cases h : ∀ l, ∃ j, At t (r l) j
  · choose p hp using h
    have e : ∀ l, At (insert i t) (r l) ((i.succAbove ∘ p) l) :=
      fun l => (at_insert i).mpr (hp l)
    rw [piece_at _ _ _ _ e,piece_at _ _ _ _ hp,blend_face]
  · simp only [piece,exists_insert,ite_eq_right h]

def move (r : IX m → ℝ) (z : BGamma n) (g : Axes n) (u : I) (w : S m) : Framed n :=
  Quot.lift (fun x : (gamma (Model n)).Pieces => piece r x.2.1 x.2.2 g u w)
    (by rintro _ _ e; cases e; exact piece_face _ _ _ _ _ _ _) z

lemma move_cell (a : Strings (Model n) k) (g : Axes n) (u : I) (w : S m)
    (e : ∀ i, At t (r i) (p i)) :
    move r ((gamma _).cell t a) g u w = blend p t a g u w := piece_at _ _ _ _ e

lemma move_continuous {z : BGamma n} (h : Ready r z) (a : Params n m) :
    ContinuousAt (fun x : BGamma n × Params n m =>
      move r x.1 x.2.1 x.2.2.1 x.2.2.2) (z,a) := by
  apply continuousAt_prod_cells (D := gamma (Model n))
    ((ready_open r n).preimage continuous_fst) _ h
  intro k y hy
  have hh := (ready_cell r y.1.1 y.1.2).mp hy
  choose p hp using hh
  apply (blend_continuous n p).continuousAt.congr_of_eventuallyEq
  have hc : Continuous (fun x : (S k × Strings (Model n) k) × Params n m => x.1.1) :=
    continuous_fst.comp continuous_fst
  have hh' : ∀ᶠ x in 𝓝 y, ∀ i, At x.1.1 (r i) (p i) :=
    eventually_all.mpr fun i => ((at_open (r i) (p i)).preimage hc).mem_nhds (hp i)
  filter_upwards [hh'] with x hx
  exact move_cell _ _ _ _ hx

lemma move_congr {z : BGamma n} (hr : Ready r z) (hs : Ready s z)
    {g h : Axes n} (u : I) {w : S m} (e : ∀ j, w.val j ≠ 0 → r j = s j)
    (d : derivative (arrow (Model n) (r 0) (s 0) z) * g = h) :
    move r z g u w = move s z h u w := by
  induction z using Quot.ind with
  | mk v =>
    obtain ⟨k,t,a⟩ := v
    choose p hp using (ready_cell r t a).mp hr
    choose q hq using (ready_cell s t a).mp hs
    change move r ((gamma _).cell t a) g u w = move s ((gamma _).cell t a) h u w
    rw [move_cell a g u w hp,move_cell a h u w hq]
    apply blend_congr
    · intro j hj
      apply at_unique (hp j)
      rw [e j hj]
      exact hq j
    · rw [← arrow_cell a (hp 0) (hq 0)]
      exact d

end FiniteOrderTools.FiniteGerms.ReadCut
