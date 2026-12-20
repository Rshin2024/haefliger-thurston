import TransportCore.PlaceComplexPrimitive

/-!
# The mixed signed shuffle on reduced plot chains

Subtract the two constant axes at every synchronized pair of simplices.
This calculation retains all other degeneracies, so it acts on the
same unnormalized integral chains as the simplicial homology comparison.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear
open Refinement FreeAbelianGroup Model

structure Pairing (M N L : Model) where
  pair : ∀ {n}, M.obj n → N.obj n → L.obj n
  based : ∀ n, pair (M.base n) (N.base n) = L.base n
  natural : ∀ {n m} (x : M.obj n) (y : N.obj n) (v : Fin (m+1) → Fin (n+1)),
    L.pull (pair x y) v = pair (M.pull x v) (N.pull y v)

namespace Pairing

variable {M N L : Model} {n m k l : ℕ} (F : Pairing M N L)

def mixed (x : M.obj n) (y : N.obj n) :=
  red (F.pair x y) - red (F.pair x (N.base n)) - red (F.pair (M.base n) y)

lemma mixed_left (y : N.obj n) : F.mixed (M.base n) y = 0 := by
  rw [mixed,F.based,red_base,sub_zero,sub_self]

lemma mixed_right (x : M.obj n) : F.mixed x (N.base n) = 0 := by
  rw [mixed,F.based,red_base,sub_self,sub_zero]

lemma mixed_grade (x : M.obj n) (y : N.obj n) : F.mixed x y ∈ L.grade n :=
  AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (red_mem _) (red_mem _)) (red_mem _)

lemma mixed_d (x : M.obj (n+1)) (y : N.obj (n+1)) :
    L.d (F.mixed x y) = ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      F.mixed (M.pull x i.succAbove) (N.pull y i.succAbove) := by
  simp only [mixed,map_sub,d_red,F.natural,base_pull,smul_sub,Finset.sum_sub_distrib]

def paired (x : M.obj n) (y : N.obj m) :
    Tuples.Raw (Fin (n+1) × Fin (m+1)) →+ L.A :=
  draw (fun _ v => F.mixed (M.pull x (Prod.fst ∘ v)) (N.pull y (Prod.snd ∘ v)))

lemma paired_map (x : M.obj n) (y : N.obj m) (u : Fin (k+1) → Fin (n+1))
    (v : Fin (l+1) → Fin (m+1)) (z : Tuples.Raw (Fin (k+1) × Fin (l+1))) :
    F.paired x y (Tuples.reindex (Prod.map u v) z) =
      F.paired (M.pull x u) (N.pull y v) z := by
  rw [paired,paired,draw_reindex]
  simp only [Model.comp,Function.comp_def,Prod.map_fst,Prod.map_snd]

lemma paired_d (x : M.obj n) (y : N.obj m) (z : Tuples.Raw (Fin (n+1) × Fin (m+1))) :
    L.d (F.paired x y z) = F.paired x y (Tuples.boundary _ z) := by
  apply draw_boundary (fun _ v => F.mixed (M.pull x (Prod.fst ∘ v)) (N.pull y (Prod.snd ∘ v)))
    L.d _ _ z
  · intro v
    exact d_bottom (L.grade_le _ (F.mixed_grade _ _))
  · intro k v
    simp only [F.mixed_d,Model.comp,Function.comp_def]

lemma paired_grade (x : M.obj n) (y : N.obj m) {z} (hz : z ∈ level (Fin (n+1) × Fin (m+1)) k) :
    F.paired x y z ∈ L.grade k :=
  draw_span _ (fun _ => F.mixed_grade _ _) hz

def ord (n : ℕ) := List.ofFn (id : Fin (n+1) → Fin (n+1))

lemma ord_length (n : ℕ) : (ord n).length = n+1 := List.length_ofFn

def cross : M.A →+ N.A →+ L.A :=
  Model.extend (fun n x => Model.extend (fun m y => F.paired x y (Tuples.shuffle (ord n) (ord m))))

lemma cross_gen (x : M.obj n) (y : N.obj m) :
    F.cross (gen x) (gen y) = F.paired x y (Tuples.shuffle (ord n) (ord m)) := by
  rw [cross,extend_gen,extend_gen]

lemma cross_left (n : ℕ) (y : N.A) : F.cross (gen (M.base n)) y = 0 := by
  apply on_gen (f:=F.cross (gen (M.base n))) (g:=0)
  intro m z
  rw [F.cross_gen,AddMonoidHom.zero_apply]
  apply by_words (f:=F.paired _ _) (g:=0)
  · rw [paired,draw_empty,AddMonoidHom.zero_apply]
  intro k u
  rw [paired,draw_vector,M.base_pull,F.mixed_left,AddMonoidHom.zero_apply]

lemma cross_right (x : M.A) (n : ℕ) : F.cross x (gen (N.base n)) = 0 := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik,add_zero]
  | of x =>
    obtain ⟨m,x⟩ := x
    change F.cross (gen x) _ = _
    rw [F.cross_gen]
    apply by_words (f:=F.paired _ _) (g:=0)
    · rw [paired,draw_empty,AddMonoidHom.zero_apply]
    intro k u
    rw [paired,draw_vector,N.base_pull,F.mixed_right,AddMonoidHom.zero_apply]

lemma cross_clean (x : M.A) (y : N.A) : F.cross (M.clean x) y = F.cross x y := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | of x =>
    obtain ⟨m,x⟩ := x
    change F.cross (M.clean (gen x)) _ = _
    rw [clean_gen,red,map_sub,AddMonoidHom.sub_apply,F.cross_left,sub_zero]
    rfl

end Pairing
end FiniteOrderTools.Placement.Linear
