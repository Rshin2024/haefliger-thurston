import FourierMixPassage
/-!
# Bounded-width witness algebra on actual lifts
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M i : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g h : Lifts ι}
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}

def Witness (s : Schedule ι H n) (k : ℕ) (g : Lifts ι) := ∃ J, s.HasWitness k g J

omit [DecidableEq ι] in
lemma widen {t H h r R S : ℝ} {X : Jet ι} {g : Torus.Field ι} {N : ℕ}
    (ht : 0≤t) (e : h ≤ r) (a : R ≤ S) (u : Represents t H h R N X g) :
    Represents t H r S N X g := by
  have v := Graded.enlarge ht a u
  refine ⟨⟨v.regular,fun i m hm => ?_⟩,v.close⟩
  have y := v.fits i m hm
  exact ⟨y.1,fun k hk => y.2.1 k
    ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)).trans_lt hk),y.2.2⟩

lemma Witness.mono (a : Witness s k g) (e : k≤j) : Witness s j g := by
  obtain ⟨J,u⟩ := a
  exact ⟨J,widen s.pos.le (s.rad_mono e) (s.bound_mono e) u⟩

lemma Witness.mul (a : Witness s k g) (b : Witness s k h) (e : s.Live k) :
    Witness s (k+1) (g*h) := by
  obtain ⟨J,u⟩ := a
  obtain ⟨L,v⟩ := b
  have h := ((uniform_product ι n).choose_spec _ _ _ _ (s.range k) (s.gentle e)
    _ _ _ _ u v).1
  have ht : s.bound k^prodExp ι n ≤ s.bound (k+1) := by
    rw [s.bound_next];exact (prices ι n (s.range k)).actual
  exact ⟨_,widen s.pos.le (s.rad_mono (Nat.le_succ _)) ht h⟩

lemma Witness.one (s : Schedule ι H n) (k : ℕ) : Witness s k 1 := by
  have h := represented_self s.pos.le (s.nn k) (effective (s.pair_one k).left)
  have h' : s.HasWitness k (flow s.t (1:F ι H n)) (1:F ι H n).jet := h
  rw [flow_one] at h'
  exact ⟨_,h'⟩

lemma Witness.product (w : List (Lifts ι)) (a : ∀ g∈w, Witness s k g) (e : s.Live (k+w.length)) :
    Witness s (k+w.length) w.prod := by
  induction w with
  | nil => exact one _ _
  | cons g w ih =>
    rw [List.length_cons,←add_assoc] at e ⊢
    have hu := s.live_mono (Nat.le_succ _) e
    exact ((a _ (List.mem_cons_self ..)).mono (Nat.le_add_right _ _)).mul
      (ih (fun _ h => a _ (List.mem_cons_of_mem _ h)) hu) hu

theorem Moved.witness [Nonempty ι] (u : Moved s U k K g)
    (a : Account X i U K) (b : Mesh X i s)
    (h : room ι n k*s.h ≤ H.val) (e : s.Live (k+turn ι n)) :
    Witness s (k+turn ι n) g := by
  obtain ⟨y,z,hy,⟨x,hx,rfl⟩,rfl⟩ := u
  have hf : Represents s.t H.val (s.rad k) (s.bound k) (n+2) x.jet
      (action (flow s.t x)) := represented_self s.pos.le (s.nn k) (effective hx)
  have he := (a.passage b hy h e).represents hf
  exact ⟨_,widen s.pos.le (spread s k h) (toll s k) he⟩

lemma Witness.near (a : Witness s k g) : Near (s.t*work ι H.val (s.bound k) (n+2)) (action g) id := by
  let p : Taylor.Window ι n := ⟨_,_,_,_,s.range k⟩
  obtain ⟨J,u⟩ := a
  exact p.near_id u

lemma Witness.residual (a : Witness s j g) (e : k≤j)
    (b : Near (s.t*s.bound k) (action (g*h)) id) :
    Near (s.t*s.bound (j+1)) (action h) id := by
  have h₀ := (s.bound_mono e)
  have h₁ := (prices ι n (s.range j)).chart
  rw [←s.bound_next] at h₁
  have hw : s.bound j ≤ work ι H.val (s.bound j) (n+2) := by
    have ht := (basic ι (zero_le_one.trans (nom_one H.property (show 2≤n+2 by omega)))).1
    have hv := s.nn j
    exact le_add_of_nonneg_left (by positivity)
  have hm : work ι H.val (s.bound j) (n+2)+s.bound k ≤ s.bound (j+1) := by
    linarith [s.nn k]
  have he : Near (s.t*work ι H.val (s.bound j) (n+2)) (action h) (action (g*h)) :=
    fun x => a.near.symm (action h x)
  exact (he.trans b).mono (by rw [←mul_add];exact mul_le_mul_of_nonneg_left hm s.pos.le)

end HaefligerThurston.Fourier.Tower.Mix
