import TransportCore.PlaceComplexLeibniz

/-!
# Alexander–Whitney splitting for arbitrary operations on tuples

Splitting at each vertex gives an identity on ordered lists. The two
factors overlap at the splitting vertex. Two terms at consecutive cuts
cancel with opposite signs. This version will act both on the mixed
shuffle and on a chosen partial contraction in its first factor.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Cut
open Refinement Refinement.Tuples FreeAbelianGroup
open AffinePlot.Stairs (appendOne appendOne_word faces_appendOne)

variable {X Y A : Type} [AddCommGroup A]

abbrev Pair (X A : Type) := List X → List X → A

variable (F : Pair X A)

def run (u : List X) : List X → A
  | [] => 0
  | x::xs => F (u ++ [x]) (x::xs) + run (u ++ [x]) xs

def fst (l : List X) : Raw X →+ A := lift (fun u => F u l)
def snd (u : List X) : Raw X →+ A := lift (F u)
def front (l : List X) : Raw X →+ A := lift (fun u => run F u l)
def back (u : List X) : Raw X →+ A := lift (run F u)

@[simp] lemma fst_word (u l : List X) : fst F l (word u) = F u l := lift_apply_of _ _
@[simp] lemma snd_word (u l : List X) : snd F u (word l) = F u l := lift_apply_of _ _
@[simp] lemma front_word (u l : List X) : front F l (word u) = run F u l := lift_apply_of _ _
@[simp] lemma back_word (u l : List X) : back F u (word l) = run F u l := lift_apply_of _ _

@[simp] lemma front_nil (z : Raw X) : front F [] z = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of l => exact (front_word F l []).trans rfl
  | neg _ ih => simp only [map_neg,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,ih,ik,add_zero]

lemma front_cons (x : X) (xs : List X) (z : Raw X) :
    front F (x::xs) z = fst F (x::xs) (appendOne x z) + front F xs (appendOne x z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    change front _ _ (word u) = fst _ _ (appendOne x (word u)) + front _ _ (appendOne x (word u))
    rw [front_word,appendOne_word,front_word,fst_word,run]
  | neg _ ih => simp only [map_neg,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

lemma back_prepend (u : List X) (x : X) (z : Raw X) :
    back F u (prepend x z) =
      snd F (u ++ [x]) (prepend x z) + back F (u ++ [x]) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of l =>
    change back _ _ (prepend x (word l)) = snd _ _ (prepend x (word l)) + back _ _ (word l)
    rw [prepend_word,back_word,back_word,snd_word,run]
  | neg _ ih => simp only [map_neg,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

def delta (u l : List X) := fst F l (faces u) + sign _ (u.length-1) (snd F u (faces l))

lemma split_delta (hn : ∀ u, F u [] = 0) (u l : List X) :
    run (delta F) u l =
      front F l (faces u) + sign _ u.length (back F u (faces l)) + sign _ u.length (F u l) := by
  induction l generalizing u with
  | nil => simp [run,hn]
  | cons x xs ih =>
    rw [run,delta,ih,front_cons]
    simp only [faces_appendOne,faces_cons,map_add,map_sub,sign_natural,fst_word,back_word,
      front_word,snd_word,back_prepend,List.length_append,List.length_singleton,
      Nat.add_sub_cancel,sign_succ]
    abel

lemma split_boundary (h : ∀ u, F u [] = 0) (k : ∀ u, F [] u = 0) (l : List X) :
    run (delta F) [] l = back F [] (faces l) := by
  rw [split_delta _ h,faces_nil,map_zero,List.length_nil,Refinement.sign_zero,Refinement.sign_zero,k,add_zero,zero_add]

lemma run_mem {H : AddSubgroup A} (u l : List X)
    (h : ∀ s x t, u++l = s++x::t → F (s++[x]) (x::t) ∈ H) : run F u l ∈ H := by
  induction l generalizing u with
  | nil => rw [run];exact H.zero_mem
  | cons x xs ih =>
    rw [run]
    exact H.add_mem (h u x xs rfl) (ih _ (fun s y t e => h s y t (by simpa using e)))

lemma compare (G : Pair X A) (D : A →+ A) (u l : List X)
    (h : ∀ s x t, u++l = s++x::t →
      D (F (s++[x]) (x::t)) + delta F (s++[x]) (x::t) = G (s++[x]) (x::t)) :
    D (run F u l) + run (delta F) u l = run G u l := by
  induction l generalizing u with
  | nil => simp [run]
  | cons x xs ih =>
    have e := ih (u++[x]) (fun s y t e => h s y t (by simpa using e))
    rw [run,run,run,map_add,add_add_add_comm,h u x xs rfl,e]

lemma natural (G : Pair Y A) (f : X → Y) (h : ∀ u l, F u l = G (u.map f) (l.map f))
    (u l : List X) : run F u l = run G (u.map f) (l.map f) := by
  induction l generalizing u with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run,h,ih,List.map_append,List.map_singleton,List.map_cons,run]

lemma natural_back (G : Pair Y A) (f : X → Y) (h : ∀ u l, F u l = G (u.map f) (l.map f))
    (z : Raw X) : back F [] z = back G [] (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change back _ _ (word l) = back _ _ (reindex _ (word l))
    rw [back_word,reindex_word,back_word,natural F G f h,List.map_nil]

end FiniteOrderTools.Placement.Linear.Cut
