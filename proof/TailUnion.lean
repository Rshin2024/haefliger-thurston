import TailSpectator

/-!
# The union step, directly from the relative comparison

Let A and B generate E with A normal. The two extensions have the same
base E/A. Projection of B is surjective, with kernel A ∩ B. Instead of
using transgressions, lift cycles and fillings through that map and use
the already checked relative results in each extension.
-/

namespace HaefligerThurston.Tail

open Refinement Bar

noncomputable section

variable {G L E : Type} [Group G] [Group L] [Group E]

namespace Chart

variable {K Q : Type} [Group K] [Group Q] (C : Chart E K Q) {n p : ℕ}

lemma section_lifts (z : Bar Q) : push C.p (relabel C.s z) = z := by
  rw [push,relabel_comp _ C.s_one,show C.p ∘ C.s = id from funext C.ps,relabel_id]

/-- Relative vanishing in degree n−1 corrects a chain lift of an
n-cycle to a lift which is itself a cycle. -/
theorem lift_cycle (h : Vanishes K p) (hn : 0 < n) (l : n ≤ p) {z : Bar Q}
    (hz : z ∈ grade Q n) (dz : diff Q z = 0) :
    ∃ v ∈ grade E n, diff E v = 0 ∧ push C.p v = z := by
  cases n with
  | zero => omega
  | succ n =>
    let x := relabel C.s z
    have hx : x ∈ grade E (n+1) := relabel_grade _ hz
    have dx : push C.p (diff E x) = 0 := by rw [push_diff,C.section_lifts,dz]
    obtain ⟨w,hw,sw,dw⟩ :=
      C.compact_vanishing (by omega) h (by omega : n < p) (diff_grade hx) dx (diff_sq _)
    exact ⟨x-w,AddSubgroup.sub_mem _ hx hw,by rw [map_sub,dw,sub_self],
      by rw [map_sub,C.section_lifts,sw,sub_zero]⟩

end Chart

namespace Union

variable (A B : Subgroup E) [A.Normal]

def left (A B : Subgroup E) : ↥(A ⊓ B) →* A := Subgroup.inclusion inf_le_left

def right (A B : Subgroup E) : ↥(A ⊓ B) →* B := Subgroup.inclusion inf_le_right

def projB : B →* E ⧸ A := (QuotientGroup.mk' A).comp B.subtype

lemma surj (h : A ⊔ B = ⊤) : Function.Surjective (projB A B) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective A z
  have hx : x ∈ A ⊔ B := by rw [h]; exact Subgroup.mem_top _
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨⟨b,hb⟩,?_⟩
  rw [map_mul,show QuotientGroup.mk' A a = 1 from (QuotientGroup.eq_one_iff _).mpr ha,one_mul]
  rfl

def chartB (h : A ⊔ B = ⊤) : Chart B (A ⊓ B : Subgroup E) (E ⧸ A) where
  i := right A B
  p := projB A B
  inj := Subgroup.inclusion_injective _
  exactness x := by
    change QuotientGroup.mk' A (x : E) = 1 ↔ _
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      exact ⟨⟨x,⟨hx,x.property⟩⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact a.property.1
  s := (LeftSection.choose (surj A B h) (O := ⊥) disjoint_bot_left).s
  ps := (LeftSection.choose (surj A B h) (O := ⊥) disjoint_bot_left).ps
  s_one := (LeftSection.choose (surj A B h) (O := ⊥) disjoint_bot_left).s_one

lemma on_base (v : Bar B) :
    push (QuotientGroup.mk' A) (push B.subtype v) = push (projB A B) v :=
  push_comp _ _ _

omit [A.Normal] in
lemma on_intersection (v : Bar (A ⊓ B : Subgroup E)) :
    push A.subtype (push (left A B) v) = push B.subtype (push (right A B) v) := by
  rw [push_comp,push_comp]
  rfl

variable {A B} {p n : ℕ}

theorem lower (h : A ⊔ B = ⊤) (ha : Vanishes A p) (hb : Vanishes B p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) : Vanishes E p := by
  intro n hn l z hz dz
  obtain ⟨v,hv,dv,pv⟩ := (chartB A B h).lift_cycle hc hn l.le
    (push_grade (QuotientGroup.mk' A) hz) (by rw [← push_diff,dz,map_zero])
  change push (projB A B) v = _ at pv
  have g := AddSubgroup.sub_mem _ hz (push_grade B.subtype hv)
  have a : push (QuotientGroup.mk' A) (z - push B.subtype v) = 0 := by
    rw [map_sub,on_base,pv,sub_self]
  have b : diff E (z - push B.subtype v) = 0 := by rw [map_sub,← push_diff,dz,dv,map_zero,sub_zero]
  obtain ⟨w,hw,_,dw⟩ := (Discrete.chart A).compact_vanishing (by omega) ha l g a b
  obtain ⟨t,ht,dt⟩ := hb n hn l _ hv dv
  exact ⟨w + push B.subtype t,AddSubgroup.add_mem _ hw (push_grade _ ht),
    by rw [map_add,dw,← push_diff,dt,sub_add_cancel]⟩

theorem generators (h : A ⊔ B = ⊤) (ha : Vanishes A p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) (hp : 0 < p)
    {z : Bar E} (hz : z ∈ grade E p) (dz : diff E z = 0) :
    ∃ u ∈ grade A p, diff A u = 0 ∧ ∃ v ∈ grade B p, diff B v = 0 ∧
      ∃ w ∈ grade E (p+1), diff E w = z - (push A.subtype u + push B.subtype v) := by
  obtain ⟨v,hv,dv,pv⟩ := (chartB A B h).lift_cycle hc hp le_rfl
    (push_grade (QuotientGroup.mk' A) hz) (by rw [← push_diff,dz,map_zero])
  change push (projB A B) v = _ at pv
  have g := AddSubgroup.sub_mem _ hz (push_grade B.subtype hv)
  have a : push (QuotientGroup.mk' A) (z - push B.subtype v) = 0 := by
    rw [map_sub,on_base,pv,sub_self]
  have b : diff E (z - push B.subtype v) = 0 := by rw [map_sub,← push_diff,dz,dv,map_zero,sub_zero]
  obtain ⟨u,hu,du,w,hw,_,dw⟩ := (Discrete.chart A).compact_surjective hp ha g a b
  change diff E w = z - push B.subtype v - push A.subtype u at dw
  exact ⟨u,hu,du,v,hv,dv,w,hw,by rw [dw]; abel⟩

/-- A null relation in E is the image of an intersection cycle.
Injectivity is used for the A-extension only. -/
theorem relations (h : A ⊔ B = ⊤) (ha : Vanishes A p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) (hp : 0 < p) (cut : Discrete.Cutoff A)
    {u : Bar A} (hu : u ∈ grade A p) {v : Bar B} (hv : v ∈ grade B p) (dv : diff B v = 0)
    {w : Bar E} (hw : w ∈ grade E (p+1)) (dw : diff E w = push A.subtype u + push B.subtype v) :
    ∃ c ∈ grade (A ⊓ B : Subgroup E) p, diff _ c = 0 ∧
      (∃ a ∈ grade A (p+1), diff A a = u + push (left A B) c) ∧
      (∃ b ∈ grade B (p+1), diff B b = v - push (right A B) c) := by
  let D := chartB A B h
  let t := relabel D.s (push (QuotientGroup.mk' A) w)
  have ht : t ∈ grade B (p+1) := relabel_grade _ (push_grade _ hw)
  have pt : push (projB A B) t = push (QuotientGroup.mk' A) w := D.section_lifts _
  have u0 : push (QuotientGroup.mk' A) (push A.subtype u) = 0 :=
    Discrete.subtype_relative A (grade_reduced hp hu)
  have s : push (projB A B) (v - diff B t) = 0 := by
    rw [map_sub,push_diff,pt,← push_diff,dw,map_add,u0,zero_add,on_base,sub_self]
  have d : diff B (v - diff B t) = 0 := by rw [map_sub,dv,diff_sq,sub_zero]
  obtain ⟨c,gc,dc,r,hr,sr,dr⟩ :=
    D.compact_surjective hp hc (AddSubgroup.sub_mem _ hv (diff_grade ht)) s d
  change push (projB A B) r = 0 at sr
  change diff B r = v - diff B t - push (right A B) c at dr
  have g := AddSubgroup.add_mem _ ht hr
  have b : diff B (t + r) = v - push (right A B) c := by rw [map_add,dr]; abel
  have sw : push (QuotientGroup.mk' A) (w - push B.subtype (t+r)) = 0 := by
    rw [map_sub,on_base,map_add,pt,sr,add_zero,sub_self]
  have de : diff E (w - push B.subtype (t+r)) = push A.subtype (u + push (left A B) c) := by
    rw [map_sub,dw,← push_diff,b,map_sub,map_add (push A.subtype),on_intersection]
    abel
  exact ⟨c,gc,dc,Chart.compact_injective (C := Discrete.chart A) hp ha cut
    (AddSubgroup.sub_mem _ hw (push_grade _ g)) sw de, t+r,g,b⟩

end Union
end

end HaefligerThurston.Tail
