import AssemblyRoute

/-!
# Transferring an address change to a homology equality

The outer indices may have different address sets and repeat the
same addresses. All phases are simultaneous in those indices.
Only the three translations of a whole packed family require prism
data. Gluing phases uses equality on the actual endpoints.
-/

namespace HaefligerThurston.Assembly.Address
noncomputable section
open Real

variable {S A : Type} {I : S → Type} [AddCommGroup A]
  {Y : Complex A} {p : ℕ}

abbrev All (I : S → Type) := Σ s, I s

abbrev Phases {I : S → Type} (a : ∀ s, Addresses (I s)) := ∀ s, Phase (a s)

namespace Phases

variable {a : ∀ s, Addresses (I s)} (R : Phases a)

def len (i : All I) := (R i.1).len i.2

def pos (i : All I) (n : ℕ) := (R i.1).pos i.2 n

def color (u : All I × ℕ) := (R u.1.1).color (u.1.2,u.2)

def delta (u : All I × ℕ) := pos R u.1 (u.2+1) - pos R u.1 u.2

lemma translate (u : All I × ℕ) (h : u ∈ Route.start (len R)) :
    delta R u = Phase.translation (color R u) :=
  (R u.1.1).one_move (u.1.2,u.2) h

end Phases

variable {a : ∀ s, Addresses (I s)} {R : Phases a}

def next {J : Type} (u : J × ℕ) := (u.1,u.2+1)

lemma shift {J K : Type} (N : J → ℕ) (c : J × ℕ → K) (k : K) :
    next '' (Route.start N ∩ fiber c k) =
    Route.finish N ∩ fiber (Route.prev c) k := by
  ext u
  constructor
  · rintro ⟨⟨j,t⟩,⟨h,g⟩,rfl⟩
    exact ⟨⟨Nat.succ_pos t,h⟩,g⟩
  · rcases u with ⟨j,_|t⟩
    · exact fun h => (Nat.lt_irrefl _ h.1.1).elim
    · exact fun h => ⟨(j,t),⟨h.1.2,h.2⟩,rfl⟩

/-- Geometry supplies a simultaneous chart for one of the three
phases and a target isotopy for each constant translation. -/
structure Realization (R : Phases a) (Y : Complex A) (p : ℕ) where
  V : Type
  [ab : AddCommGroup V]
  X : Complex V
  masks : Masks X (All I × ℕ)
  product : masks.Detect p
  pack : ChainMap X Y
  z : X.cycles p
  action : Fin 3 → Motion Y p
  transport : ∀ k (U : Set (All I × ℕ)), U ⊆ Route.start (Phases.len R) →
    (∀ u ∈ U, Phases.delta R u = Phase.translation k) →
    (action k).act (placed masks pack z U) = (placed masks pack z (next '' U) : A)

attribute [instance] Realization.ab

namespace Realization

variable (D : Realization R Y p)

def sweep : Sweep Y p where
  slots := All I
  colors := Fin 3
  group := D.V
  X := D.X
  M := D.masks
  detect := D.product
  pack := D.pack
  z := D.z
  length := Phases.len R
  color := Phases.color R
  action := D.action
  step k := by
    rw [← shift]
    apply D.transport _ _ Set.inter_subset_left
    intro u hu
    exact (Phases.translate R u hu.1).trans (congrArg Phase.translation hu.2)

def slice (n : All I → ℕ) :=
  placed D.masks D.pack D.z {u | u.2 = n u.1}

lemma moves : Move Y p (D.slice (fun _ => 0)) (D.slice (Phases.len R)) :=
  .sweep D.sweep

end Realization

/-- When all physical slot maps at two slices agree, one may identify
the packed chains. This input is only for the endpoints being glued. -/
def Coherent {R T : Phases a} (D : Realization R Y p) (E : Realization T Y p)
    (u v : All I → ℕ) : Prop :=
  (∀ i, Phases.pos R i (u i) = Phases.pos T i (v i)) → D.slice u = E.slice v

theorem reroute (a : ∀ s, Addresses (I s))
    (D : Realization (fun s => (a s).enter) Y p)
    (E : Realization (fun s => (a s).middle) Y p)
    (F : Realization (fun s => (a s).leave) Y p)
    (first : Coherent D E (Phases.len (fun s => (a s).enter)) (fun _ => 0))
    (last : Coherent F E (Phases.len (fun s => (a s).leave))
      (Phases.len (fun s => (a s).middle))) :
    Move Y p (D.slice (fun _ => 0)) (F.slice (fun _ => 0)) := by
  have l := D.moves
  have r := F.moves
  rw [first (fun i => (a i.1).join_in i.2)] at l
  rw [last (fun i => (a i.1).join_out i.2)] at r
  exact (l.trans E.moves).trans r.symm

theorem change_address (a : ∀ s, Addresses (I s))
    (D : Realization (fun s => (a s).enter) Y p)
    (E : Realization (fun s => (a s).middle) Y p)
    (F : Realization (fun s => (a s).leave) Y p)
    (first : Coherent D E (Phases.len (fun s => (a s).enter)) (fun _ => 0))
    (last : Coherent F E (Phases.len (fun s => (a s).leave))
      (Phases.len (fun s => (a s).middle))) :
    Y.cls p (D.slice (fun _ => 0)) = Y.cls p (F.slice (fun _ => 0)) :=
  (reroute a D E F first last).equal

end
end HaefligerThurston.Assembly.Address
