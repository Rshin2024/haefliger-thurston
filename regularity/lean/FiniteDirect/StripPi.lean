import FiniteDirect.StripProduct
import Mathlib.Data.Fintype.Option

/-! Finite products of strips, with arbitrary dependent index types. -/
noncomputable section
namespace FiniteOrderTools.Strip
variable {α β : Type} {N : ℕ}

namespace Map

def pick (F : β → Obj) (e : α ≃ β) : Map (Obj.pi F) (Obj.pi (F ∘ e)) where
  app x a := x (e a)
  natural _ _ := rfl

def unpick (F : β → Obj) (e : α ≃ β) : Map (Obj.pi (F ∘ e)) (Obj.pi F) where
  app {k} x := Equiv.piCongrLeft (fun b => (F b).simplex k) e x
  natural {m n} u x := by
    funext b
    obtain ⟨a,rfl⟩ := e.surjective b
    change Equiv.piCongrLeft (fun b => (F b).simplex m) e _ (e a) =
      (F (e a)).pull u (Equiv.piCongrLeft (fun b => (F b).simplex n) e x (e a))
    erw [Equiv.piCongrLeft_apply_apply,Equiv.piCongrLeft_apply_apply]
    rfl

lemma unpick_pick (F : β → Obj) (e : α ≃ β) (k : ℕ) (x : (Obj.pi F).simplex k) :
    (unpick F e).app ((pick F e).app x) = x :=
  (Equiv.piCongrLeft (fun b => (F b).simplex k) e).apply_symm_apply x

def split (F : Option α → Obj) : Map (Obj.pi F) ((F none).prod (Obj.pi (F ∘ some))) where
  app x := (x none,fun a => x (some a))
  natural _ _ := rfl

def assemble (F : Option α → Obj) : Map ((F none).prod (Obj.pi (F ∘ some))) (Obj.pi F) where
  app x a := match a with
    | none => x.1
    | some i => x.2 i
  natural _ _ := by funext a; cases a <;> rfl

lemma assemble_split (F : Option α → Obj) (k : ℕ) (x : (Obj.pi F).simplex k) :
    (assemble F).app ((split F).app x) = x := by
  funext i
  cases i <;> rfl

end Map

lemma Obj.Reduced.pi (F : α → Obj) (r : ∀ i, (F i).Reduced) : (Obj.pi F).Reduced := by
  choose b e using r
  exact ⟨b,fun x => funext fun i => e i (x i)⟩

theorem Acyclic.pi [Finite α] (F : α → Obj)
    (r : ∀ i, (F i).Reduced) (h : ∀ i, Acyclic (F i) N) :
    Acyclic (Obj.pi F) N := by
  let P := fun α : Type => ∀ F : α → Obj, (∀ i, (F i).Reduced) →
    (∀ i, Acyclic (F i) N) → Acyclic (Obj.pi F) N
  suffices p : P α from p F r h
  refine Finite.induction_empty_option (P:=P) ?_ ?_ ?_ α
  · intro α β e ih F r h
    have q := ih (F ∘ e) (fun i => r _) (fun i => h _)
    exact q.retract (Map.pick F e) (Map.unpick F e) (Map.unpick_pick F e)
  · intro F _ _
    exact Acyclic.of_subsingleton N (X:=Obj.pi F) (fun i => i.elim)
      (fun _ => ⟨fun _ _ => funext fun i => i.elim⟩)
  · intro α _ ih F r h
    have q := ih (F ∘ some) (fun i => r _) (fun i => h _)
    exact ((h none).prod q (r none)).retract (Map.split F) (Map.assemble F)
      (Map.assemble_split F)

end FiniteOrderTools.Strip
