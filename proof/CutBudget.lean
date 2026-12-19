import CutWindow

/-! A finite budget of elementary operations. The predicate Q can
include the original label, all previous marks, the stage and the
current derivative bounds. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {p K a b j : ℕ}


def entry (h : I → ℕ) (P : I → ℕ → M → Prop) (n : ℕ) (x : I →₀ M) :=
  ∃ i d z, h i + d = n ∧ P i d z ∧ x = single i z

def cell (h : I → ℕ) (Q : ℕ → List B → I → ℕ → M → Prop)
    (k n : ℕ) (x : Col B I M) :=
  entry (degree h) (fun p => Q k p.1 p.2) n x

lemma one_cell {Q : ℕ → List B → I → ℕ → M → Prop} {z : M}
    (e : l.length + h i + m = n) (u : Q k l i m z) :
    cell h Q k n (single (l,i) z) := ⟨_,_,_,e,u,rfl⟩

variable [Fintype B]

structure Budget {A I B M : Type} [Ring A] [AddCommGroup M]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {W : Left L M} [Fintype B]
    (X : Matrix L h) (P : Division W B) (p K a : ℕ) where
  Q : ℕ → List B → I → ℕ → M → Prop
  mono : ∀ {k j}, k≤j → j≤K → ∀ {l i m z}, Q k l i m z → Q j l i m z
  less : ∀ {k l i m z t}, Q k l i m z → Face l t → Q k t i m z
  down : ∀ {k}, k<K → ∀ {l i m z}, m≤p+2 → Q k l i m z →
    Terms (Q (k+1) l i (m-1)) a (W.d z)
  zero : ∀ {k}, k<K → ∀ {l i z}, Q k l i 0 z → W.d z=0
  actor : ∀ {k}, k<K → ∀ {l i m z}, h i+m≤p+2 → Q k l i m z →
    Terms (entry h (Q (k+1) l) (h i+m-1)) a (W.attach (X.row i) z)
  rise : ∀ {k}, k<K → ∀ {l i m z}, m≤p+1 → Q k l i m z →
    Terms (Q (k+1) l i (m+1)) a (P.H z)
  cut : ∀ {k}, k<K → ∀ c : B, ∀ {l i m z}, m≤p+1 → Q k l i m z →
    Terms (Q (k+1) (c::l) i m) a (P.S c z)

def dCost (p a : ℕ) := p+2+a+a
def hCost (B : Type) [Fintype B] (a : ℕ) := a + Fintype.card B * a
def qCost (B : Type) [Fintype B] (p a : ℕ) :=
  1 + hCost B a * dCost p a + dCost p a * hCost B a
def expense (B : Type) [Fintype B] (p a : ℕ) := 1+qCost B p a+hCost B a

end HaefligerThurston.Cut
