import TransportCore.PathsCubeTop

/-!
# Jumps of integer top coefficients

Every facet sees the difference of exactly two adjacent coefficients,
with the virtual outside cell carrying zero. The same two coefficients
work for every nonlinear relabeling fixing zero.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement
open scoped Classical

variable {A : Type} [AddCommGroup A] {n M : ℕ}

lemma H_point (i j : ℕ) (u : Grid n A) (c : Cell n) :
    H i u (.point j c) = if i=j then u c else 0 := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add d z u _ _ ih =>
    rw [map_add,add_apply,H_one,ih,add_apply]
    by_cases e : i=j
    · subst j;simp [single_apply]
    · simp [e]

lemma V_edge (i j : ℕ) (u : Grid n A) (c : Cell n) :
    V i u (.edge j c) = if i=j then u c else 0 := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add d z u _ _ ih =>
    rw [map_add,add_apply,V_one,ih,add_apply]
    by_cases e : i=j
    · subst j;simp [single_apply]
    · simp [e]

lemma H_edge (i j : ℕ) (u : Grid n A) (c : Cell n) : H i u (.edge j c) = 0 := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add d z u _ _ ih => rw [map_add,add_apply,H_one,ih];simp

lemma V_point (i j : ℕ) (u : Grid n A) (c : Cell n) : V i u (.point j c) = 0 := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add d z u _ _ ih => rw [map_add,add_apply,V_one,ih];simp

def slice (j : ℕ) : Grid (n+1) A →+ Grid n A :=
  split (fun _ => 0) (fun i => if i=j then AddMonoidHom.id _ else 0)

lemma slice_H (i j : ℕ) (u : Grid n A) : slice j (H i u) = 0 := by rw [slice,split_H];rfl

lemma slice_V (i j : ℕ) (u : Grid n A) : slice j (V i u) = if i=j then u else 0 := by
  rw [slice,split_V];split <;> rfl

lemma slice_eval (j : ℕ) (u : Grid (n+1) A) (c : Cell n) : slice j u c = u (.edge j c) := by
  induction u using split_induction with
  | zero => simp
  | add _ _ a b => rw [map_add,add_apply,add_apply,a,b]
  | point i v => rw [slice_H,H_edge,Finsupp.zero_apply]
  | edge i v => rw [slice_V,V_edge];split <;> rfl

lemma slice_top {u : Grid (n+1) A} (e : u ∈ Box (n+1) (n+1) M A) (j : ℕ) :
    slice j u ∈ Box n n M A := by
  intro c hc
  rw [mem_support_iff,slice_eval] at hc
  obtain ⟨b,w⟩ := e _ (mem_support_iff.mpr hc)
  exact ⟨Nat.succ.inj b,w.2⟩

lemma diff_at_edge (j : ℕ) (c : Cell n) (u : Grid (n+1) ℤ) :
    diff 0 (n+1) u (.edge j c) = -diff 0 n (slice j u) c := by
  induction u using split_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,add_apply,a,b,neg_add]
  | point i v => rw [diff_H,H_edge,slice_H,map_zero,Finsupp.zero_apply,neg_zero]
  | edge i v =>
    rw [diff_V,Finsupp.sub_apply,Finsupp.sub_apply,H_edge,H_edge,V_edge,slice_V,sub_zero,zero_sub]
    split
    · rfl
    simp

lemma diff_at_zero {u : Grid (n+1) ℤ} (e : u ∈ Box (n+1) (n+1) M ℤ) (c : Cell n) :
    diff 0 (n+1) u (.point 0 c) = - u (.edge 0 c) := by
  refine each_eq (v:=u) ((Finsupp.applyAddHom (.point 0 c)).comp (diff 0 (n+1)))
    (-(Finsupp.applyAddHom (.edge 0 c))) ?_
  intro k hk
  have a := (e k hk).1
  cases k with
  | point i b => simp only [dim_point] at a;have := b.dim_le;omega
  | edge i b =>
    rw [← V_one,AddMonoidHom.comp_apply,AddMonoidHom.neg_apply]
    change diff 0 (n+1) (V i (single b _)) (.point 0 c) = -(V i (single b _) (.edge 0 c))
    rw [diff_V,Finsupp.sub_apply,Finsupp.sub_apply,H_point,H_point,V_point,V_edge,
      ite_eq_right (by omega : i+1≠0),zero_sub,sub_zero]

lemma diff_at_succ {u : Grid (n+1) ℤ} (e : u ∈ Box (n+1) (n+1) M ℤ)
    (j : ℕ) (c : Cell n) : diff 0 (n+1) u (.point (j+1) c) = u (.edge j c)-u (.edge (j+1) c) := by
  refine each_eq (v:=u) ((Finsupp.applyAddHom (.point (j+1) c)).comp (diff 0 (n+1)))
    (Finsupp.applyAddHom (.edge j c) - Finsupp.applyAddHom (.edge (j+1) c)) ?_
  intro k hk
  have a := (e k hk).1
  cases k with
  | point i b => simp only [dim_point] at a;have := b.dim_le;omega
  | edge i b =>
    rw [← V_one,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply]
    change diff 0 (n+1) (V i (single b _)) (.point (j+1) c) =
      V i (single b _) (.edge j c) - V i (single b _) (.edge (j+1) c)
    rw [diff_V,Finsupp.sub_apply,Finsupp.sub_apply,H_point,H_point,V_point,V_edge,V_edge,sub_zero]
    simp

lemma range_box {u : Grid n ℤ} {d : ℕ} (e : u ∈ Box n d M ℤ)
    (f : ℤ → ℤ) (h : f 0 = 0) : Finsupp.mapRange f h u ∈ Box n d M ℤ := by
  intro c hc
  exact e _ (Finsupp.support_mapRange hc)

theorem gradient {u : Grid n ℤ} (e : u ∈ Box n n M ℤ) (c : Cell n) :
    ∃ a b : ℤ, ∀ (f : ℤ → ℤ) (h : f 0 = 0),
      diff 0 n (Finsupp.mapRange f h u) c = f a - f b := by
  induction c with
  | unit =>
    refine ⟨0,0,fun f h => ?_⟩
    rw [← mass_base (Finsupp.mapRange f h u),diff_one,AddMonoidHom.zero_apply,single_zero,
      Finsupp.zero_apply,sub_self]
  | point i c ih =>
    cases i with
    | zero =>
      refine ⟨0,u (.edge 0 c),fun f h => ?_⟩
      rw [diff_at_zero (range_box e f h),mapRange_apply,h,zero_sub]
    | succ j =>
      refine ⟨u (.edge j c),u (.edge (j+1) c),fun f h => ?_⟩
      rw [diff_at_succ (range_box e f h),mapRange_apply,mapRange_apply]
  | edge i c ih =>
    obtain ⟨a,b,r⟩ := ih (slice_top e i)
    refine ⟨b,a,fun f h => ?_⟩
    have t : slice i (Finsupp.mapRange f h u) = Finsupp.mapRange f h (slice i u) := by
      ext d
      rw [slice_eval,mapRange_apply,mapRange_apply,slice_eval]
    rw [diff_at_edge,t,r,neg_sub]

end FiniteOrderTools.Paths.Cube
