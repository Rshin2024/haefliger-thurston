import TransportCore.AssemblyPacking

/-!
# Telescoping arbitrary finite lengths in one simultaneous placement

The lengths are functions on slots, with no common upper bound. The
finite sum is over colors of moves. There is no sum of homology classes
over slots or over the lengths of the paths.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {I K A B V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]

structure AdditiveFamily (I B : Type) [AddCommGroup B] where
  value : Set I → B
  empty : value ∅ = 0
  add : ∀ S T, Disjoint S T → value (S ∪ T) = value S + value T

namespace AdditiveFamily

lemma partition (m : AdditiveFamily I B) [Fintype K] (c : I → K) (S : Set I) :
    m.value S = ∑ k, m.value (S ∩ fiber c k) := by
  classical
  have aux (s : Finset K) :
      m.value (S ∩ {i | c i ∈ s}) = ∑ k ∈ s, m.value (S ∩ fiber c k) := by
    induction s using Finset.induction_on with
    | empty => simp [m.empty]
    | @insert k s hk ih =>
      have e : S ∩ {i | c i ∈ insert k s} = (S ∩ fiber c k) ∪ (S ∩ {i | c i ∈ s}) := by
        ext i
        simp [fiber,and_or_left]
      have d : Disjoint (S ∩ fiber c k) (S ∩ {i | c i ∈ s}) := by
        apply Set.disjoint_left.mpr
        rintro i ⟨_,hi : c i = k⟩ ⟨_,hs : c i ∈ s⟩
        exact hk (hi ▸ hs)
      rw [e,m.add _ _ d,ih,Finset.sum_insert hk]
  simpa using aux Finset.univ

end AdditiveFamily

namespace Route

def first (I : Type) : Set (I × ℕ) := {u | u.2 = 0}

def last (N : I → ℕ) : Set (I × ℕ) := {u | u.2 = N u.1}

def start (N : I → ℕ) : Set (I × ℕ) := {u | u.2 < N u.1}

def finish (N : I → ℕ) : Set (I × ℕ) := {u | 0 < u.2 ∧ u.2 ≤ N u.1}

def prev (c : I × ℕ → K) (u : I × ℕ) := c (u.1,u.2-1)

/-- Positions j and j+1 form one step of the same color. -/
theorem telescope (m : AdditiveFamily (I × ℕ) B) (N : I → ℕ) [Fintype K] (c : I × ℕ → K)
    (moves : ∀ k, m.value (start N ∩ fiber c k) = m.value (finish N ∩ fiber (prev c) k)) :
    m.value (first I) = m.value (last N) := by
  have e : m.value (start N) = m.value (finish N) := by
    rw [m.partition c (start N),m.partition (prev c) (finish N)]
    exact Finset.sum_congr rfl fun k _ => moves k
  have d : Disjoint (start N) (last N) :=
    Set.disjoint_left.mpr fun _ h k => Nat.ne_of_lt h k
  have q : Disjoint (finish N) (first I) :=
    Set.disjoint_left.mpr fun _ h k => Nat.ne_of_gt h.1 k
  have a : start N ∪ last N = finish N ∪ first I := by
    ext i
    simp only [Set.mem_union,start,last,finish,first,Set.mem_ofPred_eq]
    omega
  have w := congrArg m.value a
  rw [m.add _ _ d,m.add _ _ q,e] at w
  exact (add_left_cancel w).symm

end Route

variable {X : Complex V} {Y : Complex A} {p : ℕ}

/-- A single geometric motion in the target, including its prism map. -/
structure Motion (Y : Complex A) (p : ℕ) where
  act : A →+ A
  upper : A →+ A
  lower : A →+ A
  grade : ∀ z ∈ Y.chain p, upper z ∈ Y.chain (p+1)
  prism : ∀ z ∈ Y.chain p, act z - z = Y.d (upper z) + lower (Y.d z)

lemma Motion.equal (a : Motion Y p) {x y : Y.cycles p} (e : a.act x = y) :
    Y.cls p x = Y.cls p y := by
  symm
  rw [Y.cls_eq]
  obtain ⟨hx,dx⟩ := (Y.cycle p).mp x.property
  refine ⟨_,a.grade _ hx,?_⟩
  rw [← e,a.prism _ hx,dx,map_zero,add_zero]

def placed (M : Masks X I) (F : ChainMap X Y) (x : X.cycles p) (S : Set I) :
    Y.cycles p :=
  F.cyc p ((M.cut S).cyc p x)

def family (M : Masks X I) (F : ChainMap X Y) (h : M.Detect p) (x : X.cycles p) :
    AdditiveFamily I (Y.H p) where
  value S := F.map p ((M.cut S).map p (X.cls p x))
  empty := by rw [M.empty_map,map_zero]
  add S T hd := by rw [M.split_map p h hd,map_add]

lemma family_value (M : Masks X I) (F : ChainMap X Y) (h : M.Detect p) (x : X.cycles p)
    (S : Set I) :
    (family M F h x).value S = Y.cls p (placed M F x S) := rfl

/-- A certificate consists of actual simultaneous cycles in charts
that fit, and one prism in the target per type of step. The movement
equations are chain identities on those packed representatives. -/
structure Sweep (Y : Complex A) (p : ℕ) where
  slots : Type
  colors : Type
  [finite : Fintype colors]
  group : Type
  [ab : AddCommGroup group]
  X : Complex group
  M : Masks X (slots × ℕ)
  detect : M.Detect p
  pack : ChainMap X Y
  z : X.cycles p
  length : slots → ℕ
  color : slots × ℕ → colors
  action : colors → Motion Y p
  step : ∀ k,
    (action k).act (placed M pack z (Route.start length ∩ fiber color k)) =
      (placed M pack z (Route.finish length ∩ fiber (Route.prev color) k) : A)

attribute [instance] Sweep.finite Sweep.ab

namespace Sweep

variable (R : Sweep Y p)

def beginAt := placed R.M R.pack R.z (Route.first _)

def endAt := placed R.M R.pack R.z (Route.last R.length)

theorem equal : Y.cls p R.beginAt = Y.cls p R.endAt := by
  apply Route.telescope (family R.M R.pack R.detect R.z) R.length R.color
  intro k
  rw [family_value,family_value]
  exact (R.action k).equal (R.step k)

end Sweep

/-- Relations permitted between actual target cycles. The constructors
contain no hypothesis about equality in target homology. -/
inductive Move (Y : Complex A) (p : ℕ) : Y.cycles p → Y.cycles p → Prop
  | refl (x) : Move Y p x x
  | single (m : Motion Y p) {x y : Y.cycles p} (e : m.act x = (y : A)) : Move Y p x y
  | sweep (R : Sweep Y p) : Move Y p R.beginAt R.endAt
  | split {J U : Type} [AddCommGroup U] {D : Complex U}
      (M : Masks D J) (F : ChainMap D Y) (h : M.Detect p) (z : D.cycles p)
      {S T : Set J} (d : Disjoint S T) :
      Move Y p (placed M F z (S ∪ T)) (placed M F z S + placed M F z T)
  | compare {J G U : Type} [AddCommGroup G] [AddCommGroup U] {L : Slots J G U}
      (F : Packing L Y p) (x y : F.region.C.cycles p)
      (h : L.eval x - L.eval y ∈ L.Q.bounds p) :
      Move Y p (F.pack.cyc p x) (F.pack.cyc p y)
  | symm {x y} (h : Move Y p x y) : Move Y p y x
  | trans {x y z} (a : Move Y p x y) (b : Move Y p y z) : Move Y p x z
  | add {x y u v} (a : Move Y p x y) (b : Move Y p u v) : Move Y p (x+u) (y+v)
  | neg {x y} (a : Move Y p x y) : Move Y p (-x) (-y)

theorem Move.equal {x y : Y.cycles p} (h : Move Y p x y) :
    Y.cls p x = Y.cls p y := by
  induction h with
  | refl => rfl
  | single m e => exact m.equal e
  | sweep R => exact R.equal
  | split M F h z d =>
    rw [map_add,← family_value M F h,← family_value M F h,← family_value M F h]
    exact (family M F h z).add _ _ d
  | @compare _ _ _ _ _ L F x y h =>
    rw [← F.fitting_cycle,← F.fitting_cycle]
    exact congrArg F.value ((L.Q.cls_eq p _ _).mpr h)
  | symm _ ih => exact ih.symm
  | trans _ _ ix iy => exact ix.trans iy
  | add _ _ ix iy => rw [map_add,map_add,ix,iy]
  | neg _ ix => rw [map_neg,map_neg,ix]

end
end FiniteOrderTools.Assembly
