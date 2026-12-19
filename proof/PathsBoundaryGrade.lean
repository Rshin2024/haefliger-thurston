import PathsBoundarySupport

/-! The actual total bar grading is nonnegative and the differential
has degree minus one, including the degree-zero convention. -/

noncomputable section
namespace HaefligerThurston.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {x y n : ℕ} {z : M}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

lemma parity_single (p : Key I K) (z : M) :
    E.parity I M (single p z) = sign _ (E.wt p) (single p z) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil => exact E.parity_root _ _
  | cons t l ih =>
    obtain ⟨k,j⟩ := t
    let q : Key I K := (j,l)
    change E.parity I M (single (step i k q) z) = sign _ (E.wt (step i k q)) (single (step i k q) z)
    rw [← E.prepend_single,E.parity_prepend,L.parity (E.graded k),ih,E.prepend_sign,
      sign_natural,← signs,← sign_succ,E.wt_step,show E.degree k+1+E.wt q=E.degree k+E.wt q+1 by omega]

lemma wt_prepend (i : I) {a : A} (ha : a ∈ L.grade x) {u : Chain I K M}
    (hu : u ∈ W.totalGrade E.wt y) :
    E.prepend i a u ∈ W.totalGrade E.wt (x+1+y) := by
  apply E.prepend_mem
  intro k hk p hp
  obtain ⟨le,e⟩ := W.entry hu p hp
  exact W.single_grade (by rw [E.wt_step,E.graded_index ha hk];omega) e

lemma wt_first (p : Key I K) (e : z ∈ W.grade y) :
    E.first W I (single p z) ∈ W.totalGrade E.wt (E.wt p+y-1) := by
  obtain ⟨i,_|⟨⟨k,j⟩,l⟩⟩ := p
  · change E.first W I (root K i z) ∈ _
    rw [E.first_root];exact AddSubgroup.zero_mem _
  · let q : Key I K := (j,l)
    change E.first W I (single (step i k q) z) ∈ W.totalGrade E.wt (E.wt (step i k q)+y-1)
    rw [← E.prepend_single,E.first_prepend,post_single,E.wt_step]
    exact W.single_grade (by omega) (W.product (E.graded k) e)

lemma wt_stop (i : I) {a : A} (ha : a ∈ L.grade x) (e : z ∈ W.grade y) :
    D.e a • gate K keep i z ∈ W.totalGrade E.wt (x+y) := by
  cases x with
  | zero =>
    apply AddSubgroup.zsmul_mem
    unfold gate;split
    · exact W.single_grade (i:=(i,[])) rfl e
    · rw [AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ x => rw [L.positive ha,zero_smul];exact AddSubgroup.zero_mem _

lemma wt_fuse (i : I) {a : A} (ha : a ∈ L.grade x) (p : Key I K) (e : z ∈ W.grade y) :
    E.fuse keep i a (single p z) ∈ W.totalGrade E.wt (x+(E.wt p+y)) := by
  obtain ⟨j,_|⟨⟨k,r⟩,l⟩⟩ := p
  · change E.fuse keep i a (root K j z) ∈ W.totalGrade E.wt (x+(0+y))
    rw [E.fuse_root,zero_add];exact E.wt_stop W keep i ha e
  · let q : Key I K := (r,l)
    change E.fuse keep i a (single (step j k q) z) ∈ W.totalGrade E.wt (x+(E.wt (step j k q)+y))
    rw [← E.prepend_single,E.fuse_prepend,E.wt_step,
      show x+(E.degree k+1+E.wt q+y)=E.degree k+x+1+(E.wt q+y) by omega]
    exact E.wt_prepend W i (L.mul (E.graded k) ha) (W.single_grade rfl e)

lemma wt_d_prepend (i : I) (k : K) (p : Key I K) (e : z ∈ W.grade y) :
    E.prepend i (D.d (E.atom k)) (E.parity I M (single p z)) ∈
      W.totalGrade E.wt (E.degree k+(E.wt p+y)) := by
  have g := E.graded k
  cases h : E.degree k with
  | zero =>
    rw [h] at g
    rw [L.bottom g,map_zero,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ m =>
    rw [h] at g
    rw [E.parity_single]
    exact E.wt_prepend W i (L.down g) (sign_mem _ (W.single_grade rfl e))

lemma wt_rest (p : Key I K) (e : z ∈ W.grade y) :
    E.rest keep (single p z) ∈ W.totalGrade E.wt (E.wt p+y-1) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil =>
    change E.rest keep (root K i z) ∈ _
    rw [E.rest_root];exact AddSubgroup.zero_mem _
  | cons t l ih =>
    obtain ⟨k,j⟩ := t
    let q : Key I K := (j,l)
    change E.rest keep (single (step i k q) z) ∈ W.totalGrade E.wt (E.wt (step i k q)+y-1)
    rw [← E.prepend_single,E.rest_prepend,E.wt_step,
      show E.degree k+1+E.wt q+y-1=E.degree k+(E.wt q+y) by omega]
    refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _
      (AddSubgroup.neg_mem _ (E.wt_fuse W keep i (E.graded k) _ e)) (E.wt_d_prepend W _ _ _ e)) ?_
    by_cases h : E.wt q + y = 0
    · have d : l.length ≤ E.wt q := E.length_le_wt q
      have u : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      change E.prepend i (E.atom k) (E.rest keep (root K j z)) ∈ _
      rw [E.rest_root,map_zero];exact AddSubgroup.zero_mem _
    rw [show E.degree k+(E.wt q+y)=E.degree k+1+(E.wt q+y-1) by omega]
    exact E.wt_prepend W _ (E.graded k) (ih j)

lemma wt_boundary (p : Key I K) (e : z ∈ W.grade y) :
    E.boundary W keep (single p z) ∈ W.totalGrade E.wt (E.wt p+y-1) := by
  rw [boundary,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    post_single,E.parity_single]
  refine AddSubgroup.add_mem _
    (AddSubgroup.add_mem _ (E.wt_first W p e) (E.wt_rest W keep p e)) (sign_mem _ ?_)
  cases y with
  | zero => rw [W.bottom e,single_zero];exact AddSubgroup.zero_mem _
  | succ y => exact W.single_grade (by omega) (W.down e)

theorem boundary_grade {u : Chain I K M} (e : u ∈ W.totalGrade E.wt n) :
    E.boundary W keep u ∈ W.totalGrade E.wt (n-1) := by
  apply each_mem
  intro p hp
  obtain ⟨l,g⟩ := W.entry e p hp
  have s := E.wt_boundary W keep p g
  rwa [Nat.add_sub_of_le l] at s

theorem boundary_bottom {u : Chain I K M} (e : u ∈ W.totalGrade E.wt 0) :
    E.boundary W keep u = 0 := by
  apply each_eq _ 0
  intro p hp
  obtain ⟨l,g⟩ := W.entry e p hp
  have s := E.length_le_wt p
  have d := List.length_eq_zero_iff.mp (s.trans l |> Nat.eq_zero_of_le_zero)
  rw [Nat.zero_sub] at g
  obtain ⟨i,ts⟩ := p
  change ts = [] at d
  subst ts
  change E.boundary W keep (root K i _) = 0
  rw [E.boundary_root,W.bottom g,map_zero]

end HaefligerThurston.Paths.Alphabet
