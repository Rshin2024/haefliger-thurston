import FourierAgeLeading
import FourierMixStage
/-!
# Cumulative degrees and a single actual word at each entry
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {R : Scale (Actual ι)} {S : Tags I} {V : Tags J}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)}


structure Grades (h : I → ℕ) (ν : ℕ) where
  val : I → ℕ → ℕ
  le : ∀ i n, val i n ≤ h i
  stop : ∀ i n, ν≤n → val i n=h i

def start (h : I → ℕ) : Grades h 0 :=
  ⟨fun i _ => h i,fun _ _ => le_rfl,fun _ _ _ => rfl⟩

def Grades.raise (g : Grades h ν) (l : J → ℕ) : Grades (ht h l) (ν+1) where
  val a n := if n<ν then g.val a.1 n else ht h l a
  le a n := by
    split
    · exact (g.le _ _).trans (Nat.le_add_right _ _)
    · exact le_rfl
  stop _ _ e := ite_eq_right (by omega)

def updated (Z : ℕ → Set (Lifts ι)) (ν : ℕ) (U : Set (Lifts ι)) :=
  fun n => if n=ν then U else Z n

def Paid (Z : ℕ → Set (Lifts ι)) (ν C : ℕ) (u v : ℕ → ℕ) (a : Actual ι) :=
  ∃ L : List (Tagged ι), Charge C u v L ∧
    (∀ e∈L, e.1 < ν ∧ e.2∈Z e.1) ∧ (torus ι).ρ (elements L).prod=a

lemma Paid.unit {u v : ℕ → ℕ} (e : ∀ i, v i ≤ u i) : Paid Z ν C u v 1 :=
  ⟨[],⟨e,fun _ => Nat.zero_le _⟩,fun _ h => False.elim (List.not_mem_nil h),map_one _⟩

lemma Paid.actual {u v : ℕ → ℕ} (a₀ : Paid Z ν C u v a) (e : ∀ i, u i≤p) :
    ∃ g : Lifts ι, Actor (fun q : Row Unit => Z q.2) () (C*p) g ∧ (torus ι).ρ g=a := by
  obtain ⟨L,c,h,w⟩ := a₀
  exact ⟨_,⟨L,⟨c.limit e,fun _ he => (h _ he).2⟩,rfl⟩,w⟩

def Ticket (Z : ℕ → Set (Lifts ι)) (U : Set (Lifts ι)) (ν C : ℕ)
    (u v : ℕ → ℕ) (k : ℕ) (a : Actual ι) :=
  ∃ L : List (Tagged ι),
    (∀ i, i<ν → v i≤u i ∧ (ages L).count i ≤ C*(u i-v i)) ∧
    (ages L).count ν ≤ 2^k ∧
    (∀ e∈L, e.1≤ν ∧ e.2∈updated Z ν U e.1) ∧ (torus ι).ρ (elements L).prod=a

namespace Ticket
variable {u v w : ℕ → ℕ}

lemma mono (a₀ : Ticket Z U ν C u v k a) (e : k≤m) : Ticket Z U ν C u v m a := by
  obtain ⟨L,h,q,src,g⟩ := a₀
  exact ⟨L,h,q.trans (Nat.pow_le_pow_right (by decide) e),src,g⟩

lemma comp (x : Ticket Z U ν C u v k a) (y : Ticket Z U ν C v w k b) :
    Ticket Z U ν C u w (k+1) (b*a) := by
  obtain ⟨L,h,t,f,p⟩ := x
  obtain ⟨M,q,s,g,r⟩ := y
  refine ⟨M++L,?_,?_,fun e he => (List.mem_append.mp he).elim (g _) (f _),?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := h i hi
    obtain ⟨c,d⟩ := q i hi
    refine ⟨c.trans a,?_⟩
    rw [ages,List.map_append,List.count_append]
    apply (Nat.add_le_add d b).trans
    rw [←Nat.mul_add,show v i-w i + (u i-v i) = u i-w i by omega]
  · rw [ages,List.map_append,List.count_append,pow_succ,mul_two]
    exact Nat.add_le_add s t
  · rw [elements,List.map_append,List.prod_append,map_mul]
    exact congrArg₂ (· * ·) r p

lemma old (y : Paid Z ν C u v a) : Ticket Z U ν C u v k a := by
  obtain ⟨L,h,f,p⟩ := y
  refine ⟨L,fun i _ => ⟨h.drop i,h.count i⟩,?_,?_,p⟩
  · have he : ν ∉ ages L := by
      intro e
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
      exact (f x hx).1.false
    rw [List.count_eq_zero_of_not_mem he];exact Nat.zero_le _
  · intro x hx
    obtain ⟨a,b⟩ := f x hx
    exact ⟨a.le,by rw [updated,ite_eq_right a.ne];exact b⟩

lemma fresh {g : Lifts ι} (e : g∈U) : Ticket Z U ν C u u k ((torus ι).ρ g) := by
  refine ⟨[(ν,g)],?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨le_rfl,by simp [ages,hi.ne']⟩
  · simpa [ages] using (Nat.one_le_pow k 2 (by decide))
  · intro x hx;rw [List.mem_singleton.mp hx];exact ⟨le_rfl,by simpa [updated]⟩
  · simp [elements]

end Ticket

end HaefligerThurston.Fourier.Tower.Age
