import FiniteDirect.StripSqueeze

/-! Projections, inclusions and universal simplices for a product of two systems. -/
noncomputable section
namespace FiniteOrderTools.Strip
variable {X Y Z : Obj} {n N : ℕ} {α : Type}

namespace Map

lemma push_congr {f g : Map X Y} (e : ∀ x : X.simplex n, f.app x = g.app x) (z : X.Ch n) :
    f.push n z = g.push n z := by
  apply Obj.on_support _ _ z
  exact fun x _ => by rw [push_gen,push_gen,e]

def first (X Y : Obj) : Map (X.prod Y) X where
  app x := x.1
  natural _ _ := rfl

def second (X Y : Obj) : Map (X.prod Y) Y where
  app x := x.2
  natural _ _ := rfl

def left (X : Obj) (b : Y.simplex 0) : Map X (X.prod Y) where
  app x := (x,Y.base b _)
  natural u _ := Prod.ext rfl (Obj.pull_base b u).symm

def right (a : X.simplex 0) (Y : Obj) : Map Y (X.prod Y) where
  app y := (X.base a _,y)
  natural u _ := Prod.ext (Obj.pull_base a u).symm rfl

def pin (a : X.simplex 0) (Y : Obj) : Map (X.prod Y) (X.prod Y) :=
  (right a Y).comp (second X Y)

def along (X : Obj) (f : Map Y Z) : Map (X.prod Y) (X.prod Z) where
  app x := (x.1,f.app x.2)
  natural u x := Prod.ext rfl (f.natural u x.2)

lemma pin_commute (a : X.simplex 0) (f : Map Y Z) (z : (X.prod Y).Ch n) :
    (pin a Z).push n ((along X f).push n z) =
      (along X f).push n ((pin a Y).push n z) := by
  rw [←push_comp,←push_comp]
  exact push_congr (fun _ => rfl) z

def read (y : Y.simplex n) : Map (Obj.tuples (V n)) Y where
  app v := Y.pull v y
  natural u v := (Y.pull_comp v u y).symm

lemma specialize (x : X.simplex n) (y : Y.simplex n) :
    (along X (read y)).push n ((X.prod (Obj.tuples (V n))).gen (x,id)) =
      (X.prod Y).gen (x,y) := by
  erw [push_gen]
  exact congrArg (fun t => (X.prod Y).gen (x,t)) (Y.pull_id y)

lemma read_commute (f : Map Y Z) (y : Y.simplex n) {k : ℕ}
    (z : (X.prod (Obj.tuples (V n))).Ch k) :
    (along X (read (f.app y))).push k z =
      (along X f).push k ((along X (read y)).push k z) := by
  rw [←push_comp]
  apply push_congr
  intro x
  exact Prod.ext rfl (f.natural x.2 y).symm

def flatten (X : Obj) (a : α) :
    Map ((X.prod (Obj.tuples α)).prod (Obj.tuples Bool)) (X.prod (Obj.tuples α)) where
  app p := (p.1.1,fun i => if p.2 i then a else p.1.2 i)
  natural _ _ := rfl

end Map

/-- Contract the free vertex labels without altering the X-component. -/
lemma Acyclic.tuples (h : Acyclic X N) (a : α) :
    Acyclic (X.prod (Obj.tuples α)) N := by
  apply h.of_homotopy (Map.first _ _) (Map.left X (Y:=Obj.tuples α) (fun _ => a))
    (Map.flatten X a)
  intro k x
  exact ⟨rfl,rfl⟩

end FiniteOrderTools.Strip
