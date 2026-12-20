import PathsRoute

/-!
# Coherent words on the actual normalized plot alphabet

An arrow derivative or a product is a signed sum of restrictions
of the original words. Erased cells cost zero, and every surviving
symbol has the specified directed witness.
-/

noncomputable section
namespace HaefligerThurston.Paths.Manual
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples
open scoped Diagram Classical

variable {ι I X Y : Type} [Fintype ι] {p t n m k : ℕ}
  {B : Manual ι I p} {D : Localize.Gate ι p t} {i j l : I}
  {a b : Gauge.Tag ι}

abbrev letters (ι : Type) [Fintype ι] := Plots.alphabet (Graph.act ι)
abbrev Symbol (ι : Type) [Fintype ι] := Plots.Label (Graph.act ι)

def Word (B : Manual ι I p) (D : Localize.Gate ι p t) (i j : I) (n : ℕ) (a : Gauge.Tag ι) :=
  ∃ F : Model ι (Fin (n+1)), B.Route D i j F ∧ a=Color.draw F

def edge (B : Manual ι I p) (D : Localize.Gate ι p t) (i j : I) (k : Symbol ι) :=
  B.Word D i j ((letters ι).degree k) ((letters ι).atom k)

lemma Word.basic (w : B.Word D i j n a) : Diagram.basic (Graph.act ι) n a := by
  obtain ⟨F,_,rfl⟩ := w
  exact ⟨_,_,_,List.length_ofFn,rfl⟩

lemma Word.label (w : B.Word D i j n a) :
    a=0 ∨ NamedLetter (letters ι) (B.edge D i j) n a := by
  rcases Plots.basic_letter w.basic with h|⟨k,u,h⟩
  · exact .inl h
  refine .inr ⟨k,?_,u,h⟩
  rw [edge,u,h];exact w

lemma names (w : Terms (B.Word D i j n) k a) :
    Terms (NamedLetter (letters ι) (B.edge D i j) n) k a := by
  have u : Terms (NamedLetter (letters ι) (B.edge D i j) n) (k*1) ((AddMonoidHom.id _) a) := by
    apply w.map
    intro a e
    rw [AddMonoidHom.id_apply]
    rcases e.label with h|h
    · rw [h];exact Terms.empty
    exact Terms.single h
  rwa [mul_one,AddMonoidHom.id_apply] at u

lemma route_draw {F : Model ι X} (w : B.Route D i j F) {l : List X} (h : l.length=n+1) :
    B.Word D i j n (Diagram.draw (Localize.actual F) (simplex l)) := by
  obtain ⟨v,rfl⟩ := Gauge.list_of_length h
  refine ⟨F.pull v,w.pull v,?_⟩
  change _ = Diagram.draw ((Localize.actual F).pull v) (simplex (Graph.whole n))
  rw [Diagram.draw_pull,induced_simplex,Graph.whole,Diagram.whole,List.map_ofFn,
    Function.comp_id]

lemma Word.mul (e : B.Word D i j n a) (w : B.Word D j l m b) :
    Terms (B.Word D i l (m+n)) (2^(m+n)) (b*a) := by
  obtain ⟨F,g,rfl⟩ := e
  obtain ⟨G,h,rfl⟩ := w
  rw [Color.draw,Color.draw,Diagram.times,← Diagram.Morph.join]
  apply (Color.shuffles m n).change
  rintro _ ⟨xs,b,_,rfl⟩
  exact route_draw (g.join h) b

lemma Word.face (e : B.Word D i j n a) :
    Terms (B.Word D i j (n-1)) (n+1) (Diagram.D (Graph.act ι) a) := by
  obtain ⟨F,g,rfl⟩ := e
  rw [Color.draw,Diagram.d_draw]
  cases n with
  | zero => rw [d_bottom (simplex_grade (by exact List.length_ofFn)),map_zero];exact Terms.empty
  | succ n =>
    apply (d_limited (Color.whole_degree (n+1))).change
    rintro _ ⟨xs,b,_,rfl⟩
    exact route_draw g b

lemma word_unit (B : Manual ι I p) (D : Localize.Gate ι p t) (i : I) :
    B.Word D i i 0 1 := by
  have b := route_draw (B:=B) (D:=D) (F:=one ι Unit) (Route.unit i) (l:=[()]) (n:=0) rfl
  have e : Localize.actual (one ι Unit) =
      Diagram.Family.point (Graph.act ι) Unit 1 := by
    apply Diagram.Family.ext
    · rfl
    rfl
  rw [e] at b
  exact b

lemma named_unit (B : Manual ι I p) (D : Localize.Gate ι p t) (i : I) :
    NamedLetter (letters ι) (B.edge D i i) 0 1 := by
  rcases (word_unit B D i).label with h|e
  · have b := congrArg (Diagram.ring (Graph.act ι)).e h
    rw [map_zero,map_one] at b
    contradiction
  exact e

def price (ι : Type) [Fintype ι] (p : ℕ) := Joint.size ι*(p+3+2^(p+2))*2^(p+2)

lemma front (ι : Type) [Fintype ι] (p : ℕ) : p+3+2^(p+2) ≤ price ι p := by
  have a : 1≤Joint.size ι := Nat.one_le_pow _ _ (by decide)
  exact (le_mul_of_one_le_left (Nat.zero_le _) a).trans
    (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (by decide)))

def motion (B : Manual ι I p) (D : Localize.Gate ι p t) :
    Motion (letters ι) I (p+1) (price ι p) where
  positive := (Nat.le_trans (show 1 ≤ p+3 by omega) (Nat.le_add_right _ _)).trans (front ι p)
  edge := B.edge D
  ident := named_unit B D
  aug := Plots.letter_aug
  mul e g h := (names (Word.mul e g)).enlarge
    ((Nat.pow_le_pow_right (by decide : 0<2) (h.trans (Nat.le_succ _))).trans
      ((Nat.le_add_left _ _).trans (front ι p)))
  arrow e h := (names (Word.face e)).enlarge ((Nat.le_trans (Nat.succ_le_succ h)
    (Nat.le_succ _)).trans ((Nat.le_add_right _ _).trans (front ι p)))

end HaefligerThurston.Paths.Manual
