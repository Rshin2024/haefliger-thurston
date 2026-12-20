import TailError

/-!
# Low-degree comparison by actual cycles and fillings
-/

namespace HaefligerThurston.Tail.Chart

open Refinement Refinement.Tuples Bar AW

noncomputable section

variable {E K Q J : Type} [Group E] [Group K] [Group Q] {C : Chart E K Q}
  {H : Bar K →+ Bar K} {p n : ℕ} {S : AddSubgroup (Bar (K × Q))}

theorem fill_below (s : Stable C S) (P : Partial H p) (hn : n < p)
    {z : Bar (K × Q)} (hz : z ∈ chains S n) (dz : C.twisted z = 0) :
    ∃ w ∈ chains S (n+1), C.twisted w = z := by
  have e : z ∈ level (second K Q) 0 ⊔ bounds C S n := by
    apply reduce s P.raises le_rfl (s.bounds_le n) _ hz
    · rw [dz]; exact AddSubgroup.zero_mem _
    · intro x hx
      rw [error_below P hn hx]
      exact AddSubgroup.zero_mem _
  rw [level_zero,bot_sup_eq] at e
  exact AddSubgroup.mem_map.mp e

theorem top_reduction (s : Stable C S) (P : Partial H p)
    {z : Bar (K × Q)} (hz : z ∈ chains S p) (dz : C.twisted z = 0) :
    ∃ u ∈ chains S p, u ∈ level (second K Q) 1 ∧ C.twisted u = 0 ∧
      ∃ w ∈ chains S (p+1), C.twisted w = z - u := by
  have e : z ∈ level (second K Q) 1 ⊔ bounds C S p :=
    reduce s P.raises le_rfl (s.bounds_le p)
      (fun _ hx => AddSubgroup.mem_sup_left (error_bottom P hx)) hz (by rw [dz]; simp)
  obtain ⟨u,hu,b,hb,r⟩ := AddSubgroup.mem_sup.mp e
  have b' := s.bounds_le p hb
  have a : u = z - b := eq_sub_of_add_eq r
  refine ⟨u,by rw [a]; exact AddSubgroup.sub_mem _ hz b'.1,hu,?_,?_⟩
  · rw [a,map_sub,dz,AddMonoidHom.mem_ker.mp b'.2,sub_zero]
  · rw [a,sub_sub_cancel]
    exact AddSubgroup.mem_map.mp hb

theorem selected_fill (P : Partial H p)
    {Es Qs : J → Type} [∀ j, Group (Es j)] [∀ j, Group (Qs j)]
    {D : ∀ j, Chart (Es j) K (Qs j)} (F : ∀ j, Square C (D j)) (j : J)
    (hn : n ≤ p) {z : Bar (K × Q)} (hz : z ∈ chains (relative F) n) (dz : C.twisted z = 0) :
    ∃ w ∈ chains (relative F) (n+1), C.twisted w = z := by
  rcases hn.eq_or_lt with rfl | l
  · obtain ⟨u,hu,hl,_,w,hw,dw⟩ := top_reduction (relative_stable F) P hz dz
    have e : u ∈ filtered F 1 := ⟨hu.2,hl⟩
    rw [selected_bottom F j,AddSubgroup.mem_bot] at e
    exact ⟨w,hw,by simpa only [e,sub_zero] using dw⟩
  · exact fill_below (relative_stable F) P l hz dz

/-- Cycles through the critical degree have representatives supported
on the kernel, induced by the literal fiber inclusion. -/
theorem fiber_surjective (C : Chart E K Q) (P : Partial H p)
    {z : Bar (K × Q)} (hz : z ∈ chains (base K Q).ker p) (dz : C.twisted z = 0) :
    ∃ u ∈ grade K p, diff K u = 0 ∧
      ∃ w ∈ chains (base K Q).ker (p+1), C.twisted w = z - fiber K Q u := by
  obtain ⟨v,hv,hl,dv,w,hw,dw⟩ := top_reduction (base_stable C) P hz dz
  have r := retract_level_one hl
  refine ⟨first K Q v,push_grade _ hv.1,?_,w,hw,by rw [r,dw]⟩
  apply fiber_inj K Q
  rw [← twisted_fiber_diff C,r,dv,map_zero]

/-- A relative filling of a fiber cycle can be reduced to the bottom
column. This rules out all additional relations in the critical degree. -/
theorem fiber_injective (P : Partial H p) (h : C.Cutoff) (hp : 0 < p)
    {u : Bar K} {w : Bar (K × Q)} (hw : w ∈ chains (base K Q).ker (p+1))
    (dw : C.twisted w = fiber K Q u) :
    ∃ v ∈ grade K (p+1), diff K v = u := by
  have e : w ∈ level (second K Q) 1 ⊔ cycles C (base K Q).ker (p+1) :=
    reduce (base_stable C) P.raises ((base_stable C).bounds_le _) le_rfl
      (fun _ hx => error_edge P h hp hx) hw (by rw [dw]; exact fiber_level _)
  obtain ⟨z,hz,b,hb,r⟩ := AddSubgroup.mem_sup.mp e
  have a : z = w - b := eq_sub_of_add_eq r
  have g : z ∈ grade _ (p+1) := by rw [a]; exact AddSubgroup.sub_mem _ hw.1 hb.1.1
  refine ⟨first K Q z,push_grade _ g,?_⟩
  apply fiber_inj K Q
  rw [← twisted_fiber_diff C,retract_level_one hz,a,map_sub,dw,
    AddMonoidHom.mem_ker.mp hb.2,sub_zero]

lemma encode_grade (C : Chart E K Q) {z : Bar E} (h : z ∈ grade E n) :
    C.encode z ∈ grade (K × Q) n := relabel_grade _ h

lemma decode_grade (C : Chart E K Q) {z : Bar (K × Q)} (h : z ∈ grade (K × Q) n) :
    C.decode z ∈ grade E n := relabel_grade _ h

lemma decode_base (C : Chart E K Q) (z : Bar (K × Q)) :
    push C.p (C.decode z) = base K Q z := by rw [← base_encode,encode_decode]

/-- The simultaneous relation is imposed in BE itself, in its original
form. The number of quotient projections need not be finite here. -/
theorem selected_vanishing (hp : 0 < p) (h : Vanishes K p)
    {Es Qs : J → Type} [∀ j, Group (Es j)] [∀ j, Group (Qs j)]
    {D : ∀ j, Chart (Es j) K (Qs j)} (F : ∀ j, Square C (D j)) (j : J)
    (hn : n ≤ p) {z : Bar E} (hz : z ∈ grade E n) (hs : z ∈ original F)
    (dz : diff E z = 0) :
    ∃ w ∈ grade E (n+1), w ∈ original F ∧ diff E w = z := by
  obtain ⟨_,P⟩ := partial_exists hp h
  have a : C.encode z ∈ chains (relative F) n :=
    ⟨C.encode_grade hz,(encode_relative_iff F).mpr hs⟩
  obtain ⟨w,hw,dw⟩ := selected_fill P F j hn a (by rw [← encode_diff,dz,map_zero])
  exact ⟨C.decode w,C.decode_grade hw.1,(decode_relative_iff F).mpr hw.2,
    by rw [← decode_twisted,dw,decode_encode]⟩

theorem compact_vanishing (C : Chart E K Q) (hp : 0 < p) (h : Vanishes K p)
    (hn : n < p) {z : Bar E} (hz : z ∈ grade E n) (hs : push C.p z = 0)
    (dz : diff E z = 0) :
    ∃ w ∈ grade E (n+1), push C.p w = 0 ∧ diff E w = z := by
  obtain ⟨_,P⟩ := partial_exists hp h
  have a : C.encode z ∈ chains (base K Q).ker n :=
    ⟨C.encode_grade hz,AddMonoidHom.mem_ker.mpr (by rw [base_encode,hs])⟩
  obtain ⟨w,hw,dw⟩ := fill_below (base_stable C) P hn a (by rw [← encode_diff,dz,map_zero])
  exact ⟨C.decode w,C.decode_grade hw.1,by rw [decode_base]; exact hw.2,
    by rw [← decode_twisted,dw,decode_encode]⟩

theorem compact_surjective (C : Chart E K Q) (hp : 0 < p) (h : Vanishes K p)
    {z : Bar E} (hz : z ∈ grade E p) (hs : push C.p z = 0) (dz : diff E z = 0) :
    ∃ u ∈ grade K p, diff K u = 0 ∧
      ∃ w ∈ grade E (p+1), push C.p w = 0 ∧ diff E w = z - push C.i u := by
  obtain ⟨_,P⟩ := partial_exists hp h
  have a : C.encode z ∈ chains (base K Q).ker p :=
    ⟨C.encode_grade hz,AddMonoidHom.mem_ker.mpr (by rw [base_encode,hs])⟩
  obtain ⟨u,hu,du,w,hw,dw⟩ := fiber_surjective C P a (by rw [← encode_diff,dz,map_zero])
  exact ⟨u,hu,du,C.decode w,C.decode_grade hw.1,by rw [decode_base]; exact hw.2,
    by rw [← decode_twisted,dw,map_sub,decode_encode,decode_fiber]⟩

theorem compact_injective (hp : 0 < p) (h : Vanishes K p) (hc : C.Cutoff)
    {u : Bar K} {w : Bar E} (hw : w ∈ grade E (p+1)) (hs : push C.p w = 0)
    (dw : diff E w = push C.i u) :
    ∃ v ∈ grade K (p+1), diff K v = u := by
  obtain ⟨_,P⟩ := partial_exists hp h
  have a : C.encode w ∈ chains (base K Q).ker (p+1) :=
    ⟨C.encode_grade hw,AddMonoidHom.mem_ker.mpr (by rw [base_encode,hs])⟩
  apply fiber_injective P hc hp a
  rw [← encode_diff,dw,← decode_fiber,encode_decode]

end

end HaefligerThurston.Tail.Chart
