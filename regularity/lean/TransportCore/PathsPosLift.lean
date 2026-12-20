import TransportCore.PathsPosMix

/-!
# The bounded-incidence positional lift on a whole infinite tower

Each correction uses one finite position filling per stage. The old
degree drops by one, so the process terminates after finitely many
passes uniformly across stages. There is no countable sum in the
old coefficient group.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos.Stage
open Refinement Refinement.Tuples
open scoped Classical

variable {A : Type} [AddCommGroup A] {r q D R : ℕ} {M : ℕ → ℕ}
  {x : A} {v : Family Address A} {u : ℕ → A} (S : Stage A)

def visit (q D : ℕ) := Cube.incidence q (S.fee*D)
def bound (q R D : ℕ) (M : ℕ → ℕ) (k : ℕ) := cap q S.fee R D (M k)

def radius : ℕ → ℕ → ℕ
  | 0,R => R
  | r+1,R => R + radius r (S.reach+R)

def visits : ℕ → ℕ → ℕ → ℕ
  | 0,q,D => S.visit q D
  | r+1,q,D => S.visit q D + visits r (q+1) (S.raiseD (S.visit q D))

def budgets : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0,q,R,D,M => S.bound q R D M
  | r+1,q,R,D,M => S.bound q R D M +
      budgets r (q+1) (S.reach+R) (S.raiseD (S.visit q D)) (S.raiseLimit (S.bound q R D M))

theorem lift_recursive (a : S.Next r q R D M v) (p : faces Address A v = 0)
    (d : S.delta Address v = 0) :
    ∃ y, S.Mixed (q+1+r) (S.radius r R) (S.visits r q D) (S.budgets r q R D M) y ∧
      S.total Address y = v := by
  induction r generalizing q R D M v with
  | zero =>
    obtain ⟨y,h,b⟩ := S.correction a p
    refine ⟨y,S.ready_mixed b rfl,?_⟩
    rw [S.total_ready b,h,S.delta_bottom (S.ready_at b),map_zero,add_zero]
  | succ r ih =>
    obtain ⟨y,h,b⟩ := S.correction a p
    have c : faces Address A (S.delta Address y) = 0 := by rw [S.faces_delta,h,d]
    obtain ⟨z,hz,f⟩ := ih (S.delta_next b) c (S.delta_sq (S.ready_at b))
    rw [show q+1+1+r=q+1+(r+1) by omega] at hz
    refine ⟨y-sign _ (q+1) z,(S.ready_mixed b rfl).sub (hz.signed (q+1)),?_⟩
    rw [map_sub,S.total_ready b,h,sign_natural,f,add_sub_cancel_right]

def reachCost (r : ℕ) := S.radius r S.reach

def hitCost (r D : ℕ) := 1 + S.visits r 0 (S.startD D)

def cost (r D : ℕ) (M : ℕ → ℕ) := M + S.budgets r 0 S.reach (S.startD D) (S.startLimit D M)

theorem total_lift (e : ∀ i, Terms (S.item i (r+1)) (M i) (u i))
    (b : S.raw u = initial x) (a : Terms (S.face 0 r) D x) (c : S.d x = 0) :
    ∃ y, S.Mixed (r+1) (S.reachCost r) (S.hitCost r D) (S.cost r D M) y ∧
      S.total Address y = place [] u + seed x := by
  obtain ⟨y,h,p,a,v,q⟩ := S.discrepancy e b a c
  obtain ⟨z,g,f⟩ := S.lift_recursive a v q
  rw [show 0+1+r=r+1 by omega] at g
  have l := (S.ready_mixed h (show 0+(r+1)=r+1 by omega)).add g
  rw [zero_add] at l
  refine ⟨y+z,l,?_⟩
  rw [map_add,S.total_ready h,p,Refinement.sign_zero,f]
  abel

theorem positioned (e : ∀ i, Terms (S.item i (r+1)) (M i) (u i))
    (b : S.raw u = initial x) (a : Terms (S.face 0 r) D x) (c : S.d x = 0) :
    ∃ y, S.Mixed (r+1) (S.reachCost r) (S.hitCost r D) (S.cost r D M) y ∧
      S.boundary y = seed x ∧ erase y = u := by
  obtain ⟨y,h,p⟩ := S.total_lift e b a c
  have g := S.erase_of_total h p
  exact ⟨y,h,by rw [boundary,p,g,add_sub_cancel_left],g⟩

end FiniteOrderTools.Paths.Pos.Stage
