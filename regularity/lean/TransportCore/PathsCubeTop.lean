import TransportCore.PathsCubeDrag

/-! Top cycles of a finite orthant grid vanish, and the next
cycles have an explicit top filling by partial sums. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement
open scoped Classical

variable {A : Type} [AddCommGroup A] {n d M : ℕ}

def Cell.fits (M : ℕ) : {n : ℕ} → Cell n → Prop
  | 0,.unit => True
  | _+1,.point i c => i ≤ M ∧ c.fits M
  | _+1,.edge i c => i < M ∧ c.fits M

def allowed (A : Type) [AddCommGroup A] (P : Cell n → Prop) : AddSubgroup (Grid n A) where
  carrier := {u | ∀ c ∈ u.support, P c}
  zero_mem' := by simp
  add_mem' := by
    intro x y h g c hc
    rcases Finset.mem_union.mp (Finsupp.support_add hc) with a|a
    · exact h c a
    exact g c a
  neg_mem' := by
    intro u e c hc
    rw [support_neg] at hc;exact e c hc

lemma allowed_single {P : Cell n → Prop} {c : Cell n} (e : P c) (z : A) :
    single c z ∈ allowed A P := by
  intro t ht
  rw [Finset.mem_singleton.mp (support_single_subset ht)]
  exact e

abbrev Box (n d M : ℕ) (A : Type) [AddCommGroup A] : AddSubgroup (Grid n A) :=
  allowed A (fun c => c.dim=d ∧ c.fits M)

lemma box_single (c : Cell n) (e : c.dim=d) (h : c.fits M) (z : A) :
    single c z ∈ Box n d M A := allowed_single ⟨e,h⟩ z

lemma box_H {i : ℕ} (a : i ≤ M) {u : Grid n A} (e : u ∈ Box n d M A) :
    H i u ∈ Box (n+1) d M A := by
  apply each_mem
  intro c hc
  obtain ⟨b,r⟩ := e _ hc
  rw [H_one]; exact box_single (.point i c) b ⟨a,r⟩ _

lemma box_V {i : ℕ} (a : i < M) {u : Grid n A} (e : u ∈ Box n d M A) :
    V i u ∈ Box (n+1) (d+1) M A := by
  apply each_mem
  intro c hc
  obtain ⟨b,r⟩ := e _ hc
  rw [V_one]; exact box_single (.edge i c) (congrArg Nat.succ b) ⟨a,r⟩ _

lemma box_diff_one {c : Cell n} (a : c.fits M) (z : ℤ) :
    diff 0 n (single c z) ∈ Box n (c.dim-1) M ℤ := by
  induction c with
  | unit => rw [diff_one,AddMonoidHom.zero_apply,single_zero];exact AddSubgroup.zero_mem _
  | point i c ih =>
    rw [← H_one,diff_H,dim_point];exact box_H a.1 (ih a.2)
  | edge i c ih =>
    rw [← V_one,diff_V,dim_edge,Nat.add_sub_cancel]
    have b := box_single _ rfl a.2 z
    refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (box_H a.1 b) (box_H a.1.le b)) ?_
    by_cases t : c.dim = 0
    · have w {m : ℕ} (k : Cell m) (e : k.dim=0) : diff 0 m (single k z) = 0 := by
        induction k with
        | unit => rw [diff_one,AddMonoidHom.zero_apply,single_zero]
        | point _ _ ih => rw [← H_one,diff_H,ih e,map_zero]
        | edge _ _ _ => simp at e
      rw [w c t,map_zero];exact AddSubgroup.zero_mem _
    have e := box_V a.1 (ih a.2)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ c.dim)] at e

lemma box_diff {u : Grid n ℤ} (e : u ∈ Box n d M ℤ) :
    diff 0 n u ∈ Box n (d-1) M ℤ := by
  apply each_mem
  intro c hc
  obtain ⟨r,s⟩ := e c hc
  rw [← r];exact box_diff_one s _

lemma box_erase {u : Grid (n+1) A} (e : u ∈ Box (n+1) d M A) : erase u ∈ Box n d M A := by
  apply each_mem
  intro c hc
  obtain ⟨r,s⟩ := e c hc
  cases c with
  | point i c => rw [← H_one,erase_H];exact box_single c r s.2 _
  | edge i c => rw [← V_one,erase_V];exact AddSubgroup.zero_mem _

lemma box_drag {u : Grid (n+1) A} (e : u ∈ Box (n+1) d M A) :
    drag u ∈ Box (n+1) (d+1) M A := by
  apply each_mem
  intro c hc
  obtain ⟨r,s⟩ := e c hc
  cases c with
  | point i c =>
    rw [← H_one,drag_H,strip_sum]
    apply sum_mem
    intro k hk
    exact box_V ((Finset.mem_range.mp hk).trans_le s.1) (box_single c r s.2 _)
  | edge i c => rw [← V_one,drag_V];exact AddSubgroup.zero_mem _

lemma too_high {u : Grid n A} (e : u ∈ Box n d M A) (b : n < d) : u = 0 := by
  by_contra h
  obtain ⟨c,hc⟩ := Finsupp.support_nonempty_iff.mpr h
  exact b.not_ge ((e _ hc).1 ▸ c.dim_le)

theorem top_zero {u : Grid n ℤ} (e : u ∈ Box n n M ℤ)
    (a : mass n u = 0) (c : diff 0 n u = 0) : u = 0 := by
  cases n with
  | zero => rw [← mass_base u,a,single_zero]
  | succ n =>
    have b := drag_homotopy 0 u
    rw [too_high (box_drag e) (Nat.lt_succ_self _),too_high (box_erase e) (Nat.lt_succ_self _),
      c,map_zero,map_zero,map_zero,zero_add,sub_zero] at b
    exact b.symm

theorem drag_fills {u : Grid (n+1) ℤ} (e : u ∈ Box (n+1) n M ℤ)
    (a : mass (n+1) u = 0) (c : diff 0 (n+1) u = 0) : diff 0 (n+1) (drag u) = u := by
  have t := top_zero (box_erase e) ((mass_erase _).trans a)
    (by rw [diff_erase,c,map_zero])
  have b := drag_homotopy 0 u
  rwa [c,map_zero,add_zero,t,map_zero,sub_zero] at b

end FiniteOrderTools.Paths.Cube
