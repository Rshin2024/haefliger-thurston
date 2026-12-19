import Mathlib.Data.List.Basic

/-!
# Mod-two Sperner calculation on ordered simplices

A cochain is evaluated on a list of vertices. Its coboundary sums over
all single deletions, with coefficients in the two-element field.
Subdivision cones the subdivided boundary to a chosen point of each
nonempty face. Ordered lists let us use nonsymmetric centers. Common
faces always retain their original order.
-/

namespace HaefligerThurston.Factor.Parity

open List
variable {X I : Type*}

abbrev Cochain (X : Type*) := List X → Bool

def plus (f g : Cochain X) : Cochain X := fun l => f l ^^ g l

def cone (x : X) (f : Cochain X) : Cochain X := fun l => f (x :: l)

def d (f : Cochain X) : Cochain X
  | [] => false
  | x :: l => f l ^^ d (cone x f) l

lemma d_plus (f g : Cochain X) : d (plus f g) = plus (d f) (d g) := by
  funext l
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    have hc : cone x (plus f g) = plus (cone x f) (cone x g) := rfl
    simp only [d, hc, ih, plus]
    cases f l <;> cases g l <;> cases d (cone x f) l <;> cases d (cone x g) l <;> rfl

lemma d_d (f : Cochain X) : d (d f) = fun _ => false := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have hc : cone x (d f) = plus f (d (cone x f)) := by
      funext u
      exact d.eq_2 _ _ _
    rw [d, hc, d_plus]
    simp [plus, ih]

lemma d_false (f : Cochain X) (l : List X)
    (h : ∀ q, q <+ l → q.length + 1 = l.length → f q = false) :
    d f l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d, h l (sublist_cons_self ..) rfl, Bool.false_xor]
    apply ih
    intro q hs he
    exact h (x :: q) (hs.cons_cons x) (congrArg Nat.succ he)

lemma d_witness {f : Cochain X} {l : List X} (h : d f l = true) :
    ∃ q, q <+ l ∧ q.length + 1 = l.length ∧ f q = true := by
  by_contra hn
  have he : d f l = false := by
    apply d_false
    intro q hq hl
    cases eq : f q with
    | false => rfl
    | true => exact (hn ⟨q, hq, hl, eq⟩).elim
  simp [he] at h

lemma d_congr {f g : Cochain X} {l : List X}
    (h : ∀ q, q <+ l → f q = g q) :
    d f l = d g l := by
  have hz : d (plus f g) l = false := by
    apply d_false
    intro q hq _
    simp [plus, h q hq]
  rw [d_plus] at hz
  unfold plus at hz
  cases he : d f l <;> cases hg : d g l <;> simp_all

variable (b : List X → X)

/-- One subdivision. Fuel at least the number of vertices suffices. -/
def split : ℕ → Cochain X → Cochain X
  | 0, f => f
  | n + 1, f => fun l => match l with
      | [] => f []
      | _ :: _ => d (split n (cone (b l) f)) l

lemma split_plus (n : ℕ) (f g : Cochain X) :
    split b n (plus f g) = plus (split b n f) (split b n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    funext l
    cases l with
    | nil => rfl
    | cons x l =>
      have hc : ∀ y, cone y (plus f g) = plus (cone y f) (cone y g) := fun _ => rfl
      simp only [split, hc, ih, d_plus, plus]

lemma split_d (n : ℕ) (f : Cochain X) :
    split b (n+1) (d f) = d (split b n f) := by
  induction n generalizing f with
  | zero =>
    funext l
    cases l with
    | nil => rfl
    | cons x l =>
      have hc : ∀ y, cone y (d f) = plus f (d (cone y f)) := by
        intro y; funext u; exact d.eq_2 _ _ _
      simp [split, hc, d_plus, d_d, plus]
  | succ n ih =>
    funext l
    cases l with
    | nil => rfl
    | cons x l =>
      let y := b (x :: l)
      have hc : cone y (d f) = plus f (d (cone y f)) := by
        funext u; exact d.eq_2 _ _ _
      change d (split b (n+1) (cone y (d f))) (x :: l) = _
      rw [hc, split_plus, ih, d_plus, d_d]
      exact Bool.xor_false _

/-- Repeated subdivision at a fixed fuel. -/
def refine (n : ℕ) : ℕ → Cochain X → Cochain X
  | 0, f => f
  | m+1, f => split b n (refine n m f)

lemma refine_d (n m : ℕ) (f : Cochain X) :
    refine b (n+1) m (d f) = d (refine b n m f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [refine, ih, split_d, refine]

lemma split_congr (P : X → Prop)
    (hb : ∀ l, l ≠ [] → (∀ x ∈ l, P x) → P (b l))
    {f g : Cochain X} (h : ∀ l, (∀ x ∈ l, P x) → f l = g l)
    (n : ℕ) (l : List X) (hl : ∀ x ∈ l, P x) :
    split b n f l = split b n g l := by
  induction n generalizing f g l with
  | zero => exact h l hl
  | succ n ih =>
    cases l with
    | nil => exact h [] hl
    | cons x l =>
      simp only [split]
      apply d_congr
      intro q hq
      apply ih _ q (fun z hz => hl z (hq.subset hz))
      intro l' hl'
      apply h
      intro z hz
      rcases mem_cons.mp hz with rfl | hm
      · exact hb _ (cons_ne_nil _ _) hl
      · exact hl' _ hm

lemma refine_congr (P : X → Prop)
    (hb : ∀ l, l ≠ [] → (∀ x ∈ l, P x) → P (b l))
    {f g : Cochain X} (h : ∀ l, (∀ x ∈ l, P x) → f l = g l)
    (n m : ℕ) (l : List X) (hl : ∀ x ∈ l, P x) :
    refine b n m f l = refine b n m g l := by
  induction m generalizing l with
  | zero => exact h l hl
  | succ m ih => exact split_congr b P hb ih n l hl

lemma split_false (n : ℕ) : split b n (fun _ => false) = fun _ => false := by
  have h := split_plus b n (fun _ => false) (fun _ => false)
  change split b n (fun _ => false) = _ at h
  rw [h]
  funext l
  exact Bool.xor_self _

lemma refine_false (n m : ℕ) : refine b n m (fun _ => false) = fun _ => false := by
  induction m with
  | zero => rfl
  | succ m ih => rw [refine, ih, split_false]

variable (color : X → I) [DecidableEq I]

/-- The recursive indicator for a fully colored ordered simplex. -/
def full : List I → Cochain X
  | [] => fun l => l.isEmpty
  | i :: t => fun l => if i ∈ l.map color then d (full t) l else false

lemma full_support {t : List I} {l : List X} (h : full color t l = true) :
    t ⊆ l.map color := by
  induction t generalizing l with
  | nil => exact nil_subset _
  | cons i t ih =>
    simp only [full] at h
    split at h
    next hmem =>
      obtain ⟨q, hq, _, he⟩ := d_witness h
      exact cons_subset.mpr ⟨hmem, Subset.trans (ih he) (hq.map color).subset⟩
    next => contradiction

lemma full_closed (t : List I) (l : List X) (hl : l.map color ⊆ t) :
    d (full color t) l = false := by
  induction t generalizing l with
  | nil =>
    have : l = [] := by
      cases l with
      | nil => rfl
      | cons x l => exact (not_mem_nil (hl (show color x ∈ (x :: l).map color by simp))).elim
    rw [this]; rfl
  | cons i t ih =>
    have he : d (full color (i::t)) l = d (d (full color t)) l := by
      apply d_congr
      intro q hq
      simp only [full]
      split
      · rfl
      next hn =>
        symm
        apply ih
        intro j hj
        rcases mem_cons.mp (hl ((hq.map color).subset hj)) with rfl | hm
        · contradiction
        · exact hm
    rw [he, d_d]

lemma full_step (i : I) (t : List I) (l : List X) (hl : l.map color ⊆ i :: t) :
    full color (i :: t) l = d (full color t) l := by
  simp only [full]
  split
  · rfl
  next hn =>
    symm
    apply full_closed
    intro j hj
    rcases mem_cons.mp (hl hj) with rfl | hm
    · contradiction
    · exact hm

/-- A Sperner coloring of the simplex with vertices v. -/
structure Faces (b : List X → X) (color : X → I) (v : I → X) where
  good : List I → X → Prop
  vertex : ∀ t, ∀ i ∈ t, good t (v i)
  center : ∀ t l, l ≠ [] → (∀ x ∈ l, good t x) → good t (b l)
  boundary : ∀ t x, good t x → color x ∈ t

variable {b color} {v : I → X}

lemma Faces.refine_full (F : Faces b color v) (t : List I) (ht : t.Nodup) (m : ℕ) :
    refine b t.length m (full color t) (t.map v) = true := by
  induction t with
  | nil =>
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := nodup_cons.mp ht
    have hg : ∀ u : List I, ∀ x ∈ u.map v, F.good u x := by
      intro u x hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact F.vertex _ _ hj
    have hm : ∀ u (l : List X), (∀ x ∈ l, F.good u x) → l.map color ⊆ u := by
      intro u l hl j hj
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      exact F.boundary _ _ (hl _ hx)
    have he := refine_congr b (F.good (i::t)) (F.center _)
      (fun l hl => full_step color i t l (hm _ _ hl)) (t.length+1) m _ (hg (i::t))
    rw [length_cons, he, refine_d, map_cons, d, ih ht]
    suffices d (cone (v i) (refine b t.length m (full color t))) (t.map v) = false by
      rw [this]; rfl
    apply d_false
    intro q hq hlen
    obtain ⟨u, _, rfl⟩ := sublist_map_iff.mp hq
    simp only [length_map] at hlen
    have hn : ¬ t ⊆ i :: u := by
      intro hsub
      have htu : t ⊆ u := by
        intro j hj
        rcases mem_cons.mp (hsub hj) with rfl | hm
        · contradiction
        · exact hm
      have := ht.length_le_of_subset htu
      omega
    have hz : ∀ l, (∀ x ∈ l, F.good (i::u) x) → full color t l = false := by
      intro l hl
      cases hf : full color t l with
      | false => rfl
      | true => exact (hn (Subset.trans (full_support color hf) (hm _ _ hl))).elim
    have hh := refine_congr b (F.good (i::u)) (F.center _) (g := fun _ => false)
      hz t.length m _ (hg (i::u))
    rw [refine_false] at hh
    exact hh

end HaefligerThurston.Factor.Parity
