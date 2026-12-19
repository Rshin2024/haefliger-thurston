import PathsDecoder

/-!
# Each lifted vertex uses one actual flag

The stored block is one of the original available spaces, and the
logarithm on the whole poset is a step function in this same flag.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open Assembly.Prism Assembly.Frame

variable {Y : Type} {f : Y → Y} {gs : List (Y → Y)} {c : Y} {xs ys : List Y}

lemma trail_property (Q : Y → Prop) (e : Trail f gs c xs ys) (u : Q c)
    (v : ∀ y ∈ xs, Q y) (initial : ∀ x, Q x → Q (f x))
    (next : ∀ g ∈ gs, ∀ x, Q x → Q (g x)) : ∀ y ∈ ys, Q y := by
  induction e with
  | last f c xs =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|a
    · exact u
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
    exact initial _ (v _ hx)
  | @this f g gs c xs ys h =>
    intro y hy
    obtain ⟨x,hx,rfl|rfl⟩ := h.source hy
    · exact initial _ (v _ hx)
    · exact next g (by simp) _ (v _ hx)
  | @next f g gs c xs ys h ih =>
    exact ih u v (next _ (by simp)) (fun k hk => next k (List.mem_cons_of_mem _ hk))

variable {I S : Type} [PartialOrder S] {V : I → S} {us ts : List I}
  {x : Vertex I S} {zs : List (Vertex I S)}

def lowers (V : I → S) (i : I) : Set S := {U | U ≤ V i}

lemma lowers_mono {i j : I} (e : V i ≤ V j) : lowers V i ⊆ lowers V j :=
  fun _ h => le_trans h e

lemma lowers_le {i j : I} (e : lowers V i ⊆ lowers V j) : V i ≤ V j :=
  e (show V i ∈ lowers V i from le_rfl)

structure Produced (V : I → S) (us : List I) (x : Vertex I S) : Prop where
  space : ∃ i ∈ us, x.W = lowers V i
  logarithm : Step (us.map V) x.log

lemma Produced.widen (e : Produced V us x) (s : us.Sublist ts) : Produced V ts x := by
  obtain ⟨i,h,b⟩ := e.space
  exact ⟨⟨i,s.subset h,b⟩,e.logarithm.widen (s.map _).subset⟩

variable [Preorder I] {F : Flag I S}

lemma produced_base (h : F.V = lowers V) {i : I} (y : i ∈ us) :
    Produced V us (F.base i) := by
  refine ⟨⟨i,y,congrFun h i⟩,?_⟩
  intro U W e
  have q := e (V i) (List.mem_map_of_mem y)
  have a : U ∈ F.V i ↔ W ∈ F.V i := by rw [h];exact q
  by_cases m : U ∈ F.V i
  · simp only [Flag.base,ite_eq_left m,ite_eq_left (a.mp m)]
  simp only [Flag.base,ite_eq_right m,ite_eq_right (mt a.mpr m)]

lemma Produced.push (e : Produced V us x) (h : F.V = lowers V) {i : I}
    (y : i ∈ us) (k : ℕ) : Produced V us (F.push i k x) :=
  ⟨e.space,e.logarithm.pair (produced_base h y).logarithm (blend _)⟩

lemma produced (h : F.V = lowers V) (r : us.Pairwise (· ≤ ·))
    (e : F.plan.Occurs us zs) : ∀ x ∈ zs, Produced V us x := by
  induction e with
  | nil => simp
  | @via i us ts ys zs face _ trail ih =>
    have t := (terminal i us r).1
    have b := sublist face
    apply trail_property _ trail (produced_base h t) (fun v hv => (ih (r.sublist b) v hv).widen b)
      (fun _ a => a)
    intro g hg x hx
    change g ∈ F.path _ at hg
    rcases List.mem_append.mp hg with v|w
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp v
      exact hx.push h t k
    rw [List.mem_singleton.mp w]
    exact produced_base h t

end HaefligerThurston.Paths.Spectrum
