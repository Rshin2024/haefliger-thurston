import WallTest

/-! Multiplicative rectangle tests and separate cost hypotheses
on differential rows and contractions. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}


def productCloud (C : Cluster F) (D : Cluster G) : Cluster (F × G) where
  good k W := ∃ U V, C.good k U ∧ D.good k V ∧ W = U ×ˢ V
  unit k := by
    obtain ⟨U,c,p⟩ := C.unit k
    obtain ⟨V,d,q⟩ := D.unit k
    exact ⟨U ×ˢ V,⟨U,V,c,d,rfl⟩,p,q⟩
  weaken a w := by
    obtain ⟨U,V,c,d,rfl⟩ := w
    exact ⟨_,_,C.weaken a c,D.weaken a d,rfl⟩
  mult := by
    rintro k _ _ ⟨U,V,c,d,rfl⟩ ⟨U',V',c',d',rfl⟩
    obtain ⟨W,b,e⟩ := C.mult c c'
    obtain ⟨Z,g,u⟩ := D.mult d d'
    exact ⟨_,⟨W,Z,b,g,rfl⟩,fun _ p _ q => ⟨e _ p.1 _ q.1,u _ p.2 _ q.2⟩⟩

def joint (S : Test I F) (T : Test J G) : Test (I × J) (F × G) where
  cloud := productCloud S.cloud T.cloud
  label k a := S.label k a.1 ∧ T.label k a.2
  weaken e a := ⟨S.weaken e a.1,T.weaken e a.2⟩

def rows (S : Test I F) (X : Matrix (shape F) h) (p d : ℕ) :=
  ∀ k i, h i ≤ p → S.label k i →
    S.list h (k+1) (h i-1) (h i*d) (X.row i)

def bounded (S : Test I F) (A : Contraction s) (p r u : ℕ) :=
  ∀ k n, n ≤ p → ∀ x, S.item h k n x → S.list h (k+r) (n+1) u (A.H x)

def rooted (S : Test I F) (s : Mark X) := ∀ k, S.label k s.at0

lemma apply_many (f : S.bounded A p r u) (e : n ≤ p) (a : S.list h k n m x) :
    S.list h (k+r) (n+1) (m*u) (A.H x) := a.map _ (f _ _ e)

lemma adjust_rate (a : S.bounded A p r u) (e : r ≤ q) (g : u ≤ v) :
    S.bounded A p q v :=
  fun _ _ b _ z => raise_cost (Nat.add_le_add_left e _) g (a _ _ b _ z)

end Test
end HaefligerThurston.Wall.Tuples
