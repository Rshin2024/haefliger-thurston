import FourierInitialPaths
import PairedBuild
/-!
# Iterated paired graphs before the first local scope
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Initial
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Mix

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m L r : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b c d : Actual ι} {f : Bool} {z : Profile} {P : Wall.Price}
  {h : I → ℕ} {x : I →₀ Normal (Actual ι)} {δ ε : ℝ}

open Wall.Tuples.Paired
open scoped Classical
variable {N : Net (Actual ι)} {B : Finset (Actual ι × Actual ι)}

def descend {G : Type} [Group G] (N : Net G) (B : Finset (G × G)) : ℕ → Net G
  | 0 => N
  | i+1 => (descend N B i).next B

structure Ready (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (ε δ : ℝ)
    (N : Net (Actual ι)) (B : Finset (Actual ι × Actual ι)) : Prop where
  point : ∀ a∈N.points, Strong s U k K ε a 1
  pair : ∀ a b, (a,b)∈B → Strong s U k K ε a b
  fine : ∀ a b, N.pairs a b → Strong s U k K δ a b

lemma Strong.old (x : Strong s U k K ε a 1) (y : Strong s U k K ε c d)
    (signed : Signed U) (w : Safe s U k (4*K)) :
    Strong s U k (4*K) (9*ε) (c*a*d⁻¹) 1 := by
  have q := w.mono le_rfl (by omega : 2*K≤4*K)
  have p := y.mul x q
  have r := (y.right.inv signed q le_rfl (by omega)).1
  rw [show 4*K=2*(2*K) by omega] at w ⊢
  have h := p.mul (Strong.refl r p.close.nn) w
  rw [mul_one,mul_inv_cancel] at h
  exact h.mono le_rfl le_rfl (le_of_eq (by ring))

lemma Ready.next (h : Ready s U k K ε δ N B) (signed : Signed U) (w : Safe s U k (4*K)) :
    Ready s U k (4*K) (9*ε) (9*δ) (N.next B) B := by
  let _ : DecidableEq (Actual ι) := Classical.typeDecidableEq _
  have q := w.mono le_rfl (by omega : 2*K≤4*K)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with e|e
    · obtain ⟨⟨x,y⟩,b,rfl⟩ := Finset.mem_image.mp e
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp b
      have f := (h.point _ hx).face (h.point _ hy) signed q
      rw [inv_one,one_mul] at f
      exact f.mono le_rfl (by omega) (by linarith [f.close.nn])
    · obtain ⟨⟨⟨x,y⟩,u⟩,b,rfl⟩ := Finset.mem_image.mp e
      obtain ⟨p,hu⟩ := Finset.mem_product.mp b
      exact (h.point _ hu).old (h.pair x y p) signed w
  · intro a b hab
    have f := h.pair a b hab
    exact f.mono le_rfl (by omega) (by linarith [f.close.nn])
  · intro a b e
    cases e with
    | numerator e g =>
      have u := h.fine _ _ e
      exact (u.face (Strong.refl (h.point _ g).left u.close.nn) signed q).mono le_rfl
        (by omega) (by linarith [u.close.nn])
    | denominator e g =>
      have u := h.fine _ _ e
      exact ((Strong.refl (h.point _ g).left u.close.nn).face u signed q).mono le_rfl
        (by omega) (by linarith [u.close.nn])
    | multiply e g =>
      have d := h.pair _ _ g
      exact (h.fine _ _ e).translate d.left d.right signed w

theorem Ready.iterated (h : Ready s U k K ε δ N B) (signed : Signed U)
    (w : Safe s U k (4^i*K)) :
    Ready s U k (4^i*K) (9^i*ε) (9^i*δ) (descend N B i) B := by
  induction i with
  | zero => simpa [descend] using h
  | succ i ih =>
    rw [pow_succ',mul_assoc] at w
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc,mul_assoc,descend]
    exact (ih (w.mono le_rfl (Nat.le_mul_of_pos_left _ (by decide)))).next signed w

theorem Ready.distance (h : Ready s U k K ε δ N B) (a : Actual ι) (ha : a∈N.points) :
    ∃ l ≤ 2*N.points.card, Strong s U k K (l*δ) a (N.choose a) := by
  obtain ⟨l,e,v⟩ := N.distance a
  refine ⟨l,e,Strong.walk (h.point _ ha).left ?_⟩
  clear e ha
  generalize N.choose a = b at v ⊢
  induction v with
  | nil => exact Walk.nil _
  | next u _ ih => exact .next (u.imp (h.fine _ _) (h.fine _ _)) ih

end HaefligerThurston.Fourier.Tower.Initial
