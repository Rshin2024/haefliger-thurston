import FirstOrder.MSlots

/-!
# Reindexing the projected complex while keeping every original row

A partial map with finite fibers induces a map on the actual simultaneous
arrays, using the idle simplex in missing slots. On reduced chains these
slots have zero reading. The same calculation reads extension by zero
along an embedding and placement in a single slot.
-/

noncomputable section
namespace HTFirst

open FiniteOrderTools.Placement.Linear
open Model

variable {n q : ℕ} {I D T : Type}

private theorem linear_zero_at_base {L M N : Model} (p : Map L M) (r : Map M N)
    (h : ∀ k (x : L.obj k), r.f (p.f x) = N.base k)
    {z : L.A} (hz : z ∈ L.grade q) : r.linear (p.linear z) = 0 := by
  change (r.linear.comp p.linear) z = 0
  apply AddMonoidHom.mem_ker.mp
  apply (AddSubgroup.closure_le _).mpr _ hz
  rintro _ ⟨x,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [AddMonoidHom.comp_apply, Map.linear_red, Map.linear_red, h q x, red_base]

private def alongSlots (I : Type) (s : D → Option T) (p : I × D) : Option (I × T) :=
  (s p.2).map (Prod.mk p.1)

private theorem alongSlots_finite (I : Type) (s : D → Option T)
    (hs : ∀ t, {u | s u = some t}.Finite) (p : I × T) :
    (alongSlots I s ⁻¹' {some p}).Finite := by
  rcases p with ⟨i,t⟩
  apply ((hs t).image (Prod.mk i)).subset
  rintro ⟨j,u⟩ he
  change (s u).map (Prod.mk j) = some (i,t) at he
  cases e : s u with
  | none => rw [e] at he; cases he
  | some a =>
    rw [e] at he
    have ep : (j,a) = (i,t) := Option.some.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ep
    exact ⟨u,e,rfl⟩

/-- Pull a projected chain back along a partial finite-fiber map.
Undefined slots contribute zero even when the target is empty. -/
theorem project_partial (s : D → Option T) (hs : ∀ t, {u | s u = some t}.Finite)
    (q : ℕ) (x : T → (X n I).A) (hx : x ∈ (slots n I T).Q.chain q) :
    (fun u => (s u).elim 0 x) ∈ (slots n I D).Q.chain q := by
  obtain ⟨z,hz,rfl⟩ := hx
  let p := copySome n (alongSlots I s) (alongSlots_finite I s hs)
  refine ⟨p.linear z, p.grade hz, funext ?_⟩
  intro u
  change (read n I u).linear (p.linear z) = (s u).elim 0 ((slots n I T).eval z)
  cases e : s u with
  | none =>
    apply linear_zero_at_base p (read n I u) _ hz
    intro k y
    apply Subtype.ext
    funext i
    change ((s u).map (Prod.mk i)).elim (idle n k) y.val = idle n k
    rw [e]
    rfl
  | some t =>
    apply on_gen (f := (read n I u).linear.comp p.linear) (g := (read n I t).linear)
    intro k y
    rw [AddMonoidHom.comp_apply, Map.linear_gen, Map.linear_gen, Map.linear_gen]
    apply congrArg (gen (M := X n I))
    apply Subtype.ext
    funext i
    change ((s u).map (Prod.mk i)).elim (idle n k) y.val = y.val (i,t)
    rw [e]
    rfl

/-- Repetition of any one slot is allowed finitely often, with no uniform bound. -/
theorem project_pull (s : D → T) (hs : ∀ t, {u | s u = t}.Finite)
    (q : ℕ) (x : T → (X n I).A) (hx : x ∈ (slots n I T).Q.chain q) :
    (fun u => x (s u)) ∈ (slots n I D).Q.chain q := by
  exact project_partial (fun u => some (s u))
    (fun t => (hs t).subset (fun _ he => Option.some.inj he)) q x hx

theorem eval_put (f : D ↪ T) (z : (X n (I × D)).A) (a : D) :
    (slots n I T).eval ((put n I f).linear z) (f a) = (slots n I D).eval z a := by
  apply on_gen (f := (read n I (f a)).linear.comp (put n I f).linear)
    (g := (read n I a).linear)
  intro k x
  rw [AddMonoidHom.comp_apply, Map.linear_gen, Map.linear_gen, Map.linear_gen]
  apply congrArg (gen (M := X n I))
  apply Subtype.ext
  funext i
  exact put_apply f x i a

theorem eval_put_outside (f : D ↪ T) {z : (X n (I × D)).A}
    (hz : z ∈ (X n (I × D)).grade q) {t : T} (ht : t ∉ Set.range f) :
    (slots n I T).eval ((put n I f).linear z) t = 0 := by
  apply linear_zero_at_base (put n I f) (read n I t) _ hz
  intro k x
  apply Subtype.ext
  funext i
  exact put_out f x i t ht

theorem eval_root (t : T) (z : (X n I).A) :
    (slots n I T).eval ((root n I t).linear z) t = z := by
  apply on_gen (f := (read n I t).linear.comp (root n I t).linear)
    (g := AddMonoidHom.id _)
  intro k x
  change (read n I t).linear ((root n I t).linear (gen x)) = gen x
  rw [Map.linear_gen, Map.linear_gen]
  apply congrArg (gen (M := X n I))
  apply Subtype.ext
  funext i
  exact root_apply t x i

theorem eval_root_ne (t : T) {z : (X n I).A} (hz : z ∈ (X n I).grade q)
    {a : T} (ha : a ≠ t) : (slots n I T).eval ((root n I t).linear z) a = 0 := by
  apply linear_zero_at_base (root n I t) (read n I a) _ hz
  intro k x
  apply Subtype.ext
  funext i
  exact root_out t x i a ha

end HTFirst
