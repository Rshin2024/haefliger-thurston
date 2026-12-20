import FourierMixScale

/-!
# Flattening the actual output words

A raw input at this call can itself be a long-standing mixed word. Its
full provenance is retained. Output near tests use the canonical short
representatives and the clock of the original resolution.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b c : Actual ι} {f : Bool}

def raw (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) := {a | Entry s U k K a}

lemma flatten_letter (e : k≤j) (q : 1≤K)
    (v : s.Letter (torus ι) (raw s U k K) j a) :
    ∃ g, Word s U j K g ∧ (torus ι).ρ g = a := by
  rcases v with h|⟨x,hx,_,rfl⟩
  · have u : Entry s U k K a := h
    exact ⟨_,u.word.mono e le_rfl,u.projection⟩
  · have u : Letter s U j (flow s.t x) := Or.inr ⟨x,hx,rfl⟩
    exact ⟨_,u.word q,rfl⟩

lemma flatten_list (e : k≤j) (q : 1≤K) (w : List (Actual ι))
    (v : ∀ a∈w, s.Letter (torus ι) (raw s U k K) j a) :
    ∃ g, Word s U j (w.length*K) g ∧ (torus ι).ρ g = w.prod := by
  induction w with
  | nil => exact ⟨1,Word.one ..,map_one _⟩
  | cons a w ih =>
    obtain ⟨g,hg,eg⟩ := flatten_letter e q (v _ (List.mem_cons_self ..))
    obtain ⟨l,hl,el⟩ := ih (fun a h => v _ (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact ⟨_,hg.mul hl,by rw [map_mul,eg,el,List.prod_cons]⟩

lemma flatten (e : k≤j) (q : 1≤K)
    (v : s.Word (torus ι) (raw s U k K) j a)
    (u : j≤ i) (r : 2^j*K≤M) (w : Safe s U i M) : Entry s U i M a := by
  obtain ⟨l,hl,hw,rfl⟩ := v
  obtain ⟨g,hg,eg⟩ := flatten_list e q l hw
  exact (Entry.of_word (hg.mono u ((Nat.mul_le_mul_right _ hl).trans r)) w eg).1

lemma principal_small (v : s.Principal (torus ι) j a) :
    Near (s.t*s.bound (j+1)) (action (pick a)) id := by
  have h : Witness s j (pick a) := ⟨_,v.linked⟩
  apply h.near.mono
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  have e := (prices ι n (s.range j)).chart
  rw [←s.bound_next] at e
  linarith [s.nn (j+1)]

lemma coherent_close (e : s.Live j) (v : s.Coherent (torus ι) j a b) :
    Near (s.t^(n+2)*s.bound (j+1)) (action (pick a)) (action (pick b)) := by
  have h := (Stage.regular s.t ((torus ι).sectionAt H n s.t a)).stable_one
    (Stage.regular s.t ((torus ι).sectionAt H n s.t b))
    ((effective v.pair.right).gentle_lip s.pos s.unit (s.nn _) H.property (by omega)
      (s.gentle e)) v.pair.near
  apply ((v.left.linked.close.trans h).trans v.right.linked.close.symm).mono
  have hv : 4*s.bound j ≤ s.bound (j+1) := by
    linarith [s.pairing_price j,s.nn j,pow_nonneg (s.nn j) (logExp ι n)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hv (pow_nonneg s.pos.le _))

lemma return_pair (e : k≤j) (q : 1≤K) (live : s.Live (j+1))
    (u : j+2≤ i) (r : 2^j*K≤M) (w : Safe s U i M)
    (x : s.Word (torus ι) (raw s U k K) j a)
    (y : s.Word (torus ι) (raw s U k K) j b)
    (v : s.Coherent (torus ι) (j+1) a b) :
    Edge s U i M true a b ∧ Edge s U i M false a 1 := by
  have ha := flatten e q x (by omega) r w
  have hb := flatten e q y (by omega) r w
  exact ⟨⟨ha,hb,(coherent_close live v).mono
    (mul_le_mul_of_nonneg_left (s.bound_mono u) (pow_nonneg s.pos.le _))⟩,
    ⟨ha,Entry.one ..,by
      rw [pick_one,action_one]
      exact (principal_small v.left).mono
        (mul_le_mul_of_nonneg_left (s.bound_mono u) s.pos.le)⟩⟩

end HaefligerThurston.Fourier.Tower.Mix
