import TransportCore.PathsSubdivision

/-!
# Internal degree of the selected tensor

The initial action consumes positive arrow degree by increasing
vertical degree. We grade the intermediate maps by internal degree
alone and restore the bar length after the selection.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {x y z : ℕ} {p : Key I K}
  (E : Alphabet L K) (W : Left L M) (π : J → I) (keep : J → Prop)

def mass (p : Key I K) := (p.2.map (fun e => E.degree e.1)).sum

lemma mass_step (i : I) (k : K) (p : Key I K) :
    E.mass (step i k p) = E.degree k + E.mass p := rfl

lemma wt_mass (p : Key I K) : E.wt p = E.mass p + p.2.length := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨k,j⟩ := u
    change E.wt (step i k (j,l)) = E.mass (step i k (j,l)) + (l.length+1)
    rw [E.wt_step,E.mass_step,ih]
    change _ + (_ + l.length) = _
    omega

lemma mass_lift {ts : List I} {u : Chain I K M} (l : u ∈ line K M ts)
    (m : u ∈ W.totalGrade E.mass x) : u ∈ W.totalGrade E.wt (x + (ts.length-1)) := by
  intro p
  by_cases e : p ∈ u.support
  · obtain ⟨h,k⟩ := W.entry m p e
    rw [Left.slot,E.wt_mass,← l p e,vertices,List.length_cons,List.length_map,Nat.succ_sub_one,
      ite_eq_left (by omega),show x+p.2.length-(E.mass p+p.2.length)=x-E.mass p by omega]
    exact k
  rw [notMem_support_iff.mp e];exact AddSubgroup.zero_mem _

lemma mass_prepend (i : I) {a : A} (ha : a ∈ L.grade x) {u : Chain I K M}
    (hu : u ∈ W.totalGrade E.mass y) :
    E.prepend i a u ∈ W.totalGrade E.mass (x+y) := by
  apply E.prepend_mem
  intro k hk p hp
  obtain ⟨le,e⟩ := W.entry hu p hp
  exact W.single_grade (by rw [E.mass_step,E.graded_index ha hk];omega) e

lemma mass_stop (j : J) {a : A} (ha : a ∈ L.grade x) {m : M} (hm : m ∈ W.grade y) :
    D.e a • gate K keep j m ∈ W.totalGrade E.mass (x+y) := by
  cases x with
  | zero =>
    apply AddSubgroup.zsmul_mem
    unfold gate
    split
    · exact W.single_grade (i:=(j,[])) rfl hm
    · rw [AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ n =>
    rw [L.positive ha,zero_smul];exact AddSubgroup.zero_mem _

lemma mass_first {u : Chain I K M} (hu : u ∈ W.totalGrade E.mass y) :
    E.first W I u ∈ W.totalGrade E.mass y := by
  apply each_mem
  rintro ⟨i,_|⟨⟨k,j⟩,l⟩⟩ e
  · change E.first W I (root K i _) ∈ _
    rw [E.first_root];exact AddSubgroup.zero_mem _
  · obtain ⟨le,d⟩ := W.entry hu _ e
    let p : Key I K := (j,l)
    change E.mass (step i k p) ≤ y at le
    rw [E.mass_step] at le
    change u (i,(k,j)::l) ∈ W.grade (y-(E.degree k+E.mass p)) at d
    change E.first W I (single (step i k p) (u (i,(k,j)::l))) ∈ _
    rw [← E.prepend_single,E.first_prepend,post_single]
    exact W.single_grade (by omega) (W.product (E.graded k) d)

lemma mass_via (j : J) (ys : List J) {a : A} (ha : a ∈ L.grade x)
    (p : Key I K) {m : M} (hm : m ∈ W.grade y) :
    E.via π keep j ys a (single p m) ∈ W.totalGrade E.mass (x+(E.mass p+y)) := by
  induction ys generalizing j p x a with
  | nil =>
    obtain ⟨i,l⟩ := p
    induction l generalizing i x a with
    | nil =>
      change E.via π keep j [] a (root K i m) ∈ W.totalGrade E.mass (x+(0+y))
      rw [E.via_nil_root,zero_add];exact E.mass_stop W keep j ha hm
    | cons u l ih =>
      obtain ⟨k,r⟩ := u
      let q : Key I K := (r,l)
      change E.via π keep j [] a (single (step i k q) m) ∈ W.totalGrade E.mass (x+(E.mass (step i k q)+y))
      rw [← E.prepend_single,E.via_nil_prepend,E.mass_step,
        show x+(E.degree k+E.mass q+y)=E.degree k+x+(E.mass q+y) by omega]
      exact ih (L.mul (E.graded k) ha) r
  | cons v ys ih =>
    obtain ⟨i,l⟩ := p
    induction l generalizing i x a with
    | nil =>
      change E.via π keep j (v::ys) a (root K i m) ∈ W.totalGrade E.mass (x+(0+y))
      by_cases e : π v = i
      · subst i
        rw [E.via_hit_root]
        have b := ih v L.unit (π v,[])
        rw [zero_add] at b
        exact E.mass_prepend W j ha b
      rw [E.via_miss_root π keep e,zero_add]
      exact E.mass_stop W keep j ha hm
    | cons u l rec =>
      obtain ⟨k,r⟩ := u
      let q : Key I K := (r,l)
      change E.via π keep j (v::ys) a (single (step i k q) m) ∈
        W.totalGrade E.mass (x+(E.mass (step i k q)+y))
      by_cases e : π v = i
      · subst i
        rw [E.via_hit π keep (p:=step (π v) k q) (y:=v) rfl]
        have b := ih v L.unit (step (π v) k q)
        rw [zero_add] at b
        exact E.mass_prepend W j ha b
      rw [← E.prepend_single,E.via_miss_prepend π keep e,E.mass_step,
        show x+(E.degree k+E.mass q+y)=E.degree k+x+(E.mass q+y) by omega]
      exact rec (L.mul (E.graded k) ha) r

end FiniteOrderTools.Paths.Alphabet
