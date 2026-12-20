import FiniteDirect.StripBasic

/-!
# Data for a signed prism over individual simplices

The side condition needs only a face of the original simplex.
The predicate ok may be imposed solely on a finite set of top simplices.
-/
noncomputable section
namespace FiniteOrderTools.Strip
open Finsupp

def sideMap {k : ℕ} (i : Fin (k+2)) : V k × Bool → V (k+1) × Bool :=
  Prod.map i.succAbove id

structure Movie (X Y : Obj) where
  ok : ∀ {k : ℕ}, X.simplex k → Prop
  run : ∀ {k m : ℕ}, X.simplex k → (V m → V k × Bool) → Y.simplex m
  face : ∀ {k m : ℕ} {x : X.simplex k}, ok x → ∀ (i : Fin (m+2)) (v : V (m+1) → V k × Bool),
    Y.face i (run x v) = run x (v ∘ i.succAbove)
  side : ∀ {k m : ℕ} {x : X.simplex (k+1)}, ok x →
    ∀ (i : Fin (k+2)) (v : V m → V k × Bool),
    run (X.face i x) v = run x (sideMap i ∘ v)

namespace Movie
variable {X Y : Obj} {n : ℕ}

def endpoint (H : Movie X Y) (b : Bool) (x : X.simplex n) : Y.simplex n :=
  H.run x (fun i => (i,b))

def send (H : Movie X Y) (b : Bool) (n : ℕ) : X.Ch n →ₗ[ℤ] Y.Ch n :=
  linearCombination ℤ fun x => Y.gen (H.endpoint b x)

lemma send_gen (H : Movie X Y) (b : Bool) (x : X.simplex n) :
    H.send b n (X.gen x) = Y.gen (H.endpoint b x) := by
  rw [send,Obj.gen,linearCombination_single,one_smul]

def ofMap (f : Map (X.prod (Obj.tuples Bool)) Y) : Movie X Y where
  ok _ := True
  run x v := f.app (X.pull (Prod.fst ∘ v) x,Prod.snd ∘ v)
  face _ i v := by
    unfold Obj.face
    erw [←f.natural]
    simp only [Obj.prod,Obj.tuples,X.pull_comp]
    rfl
  side _ i v := by
    unfold Obj.face
    rw [X.pull_comp]
    rfl

lemma endpoint_ofMap (f : Map (X.prod (Obj.tuples Bool)) Y) (x : X.simplex n) (b : Bool) :
    (ofMap f).endpoint b x = f.app (x,fun _ => b) := by
  change f.app (X.pull id x,fun _ => b) = _
  rw [X.pull_id]

end Movie
end FiniteOrderTools.Strip
