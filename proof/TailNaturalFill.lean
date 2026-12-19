import TailResults

/-!
# Simultaneous lower fillings, natural in every compatible sheet square

For each fixed fiber partial contraction there is a single additive
operator on the ambient bar chains. Its restriction to relative cycles
in the specified degree gives primitives. It is natural for the squares
fixing the fiber. This stronger statement permits spectator coefficients.
-/

namespace HaefligerThurston.Tail.Chart

open Refinement Refinement.Tuples Bar AW

noncomputable section

variable {E K Q E' Q' : Type} [Group E] [Group K] [Group Q] [Group E'] [Group Q']
  (C : Chart E K Q) (H : Bar K →+ Bar K)

def rest (n : ℕ) : Bar (K × Q) →+ Bar (K × Q) :=
  AddMonoidHom.id _ - C.twisted.comp (correction Q (n+1) H)

lemma rest_apply (n : ℕ) (z : Bar (K × Q)) :
    C.rest H n z = z - C.twisted (correction Q (n+1) H z) := rfl

def iterateFill (n : ℕ) : ℕ → Bar (K × Q) →+ Bar (K × Q)
  | 0 => 0
  | r+1 => correction Q (n+1) H + (iterateFill n r).comp (C.rest H n)

lemma iterateFill_succ (n r : ℕ) (z : Bar (K × Q)) :
    C.iterateFill H n (r+1) z =
      correction Q (n+1) H z + C.iterateFill H n r (C.rest H n z) := by
  rw [iterateFill,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]

def solve (n : ℕ) : Bar E →+ Bar E :=
  C.decode.comp ((C.iterateFill H n (n+1)).comp C.encode)

lemma solve_apply (n : ℕ) (z : Bar E) :
    C.solve H n z = C.decode (C.iterateFill H n (n+1) (C.encode z)) := rfl

namespace Square

variable {C : Chart E K Q} {D : Chart E' K Q'} (F : Square C D)

lemma push_correction (n : ℕ) (z : Bar (K × Q)) :
    push F.prodMap (correction Q n H z) = correction Q' n H (push F.prodMap z) :=
  correction_natural H n F.base z

lemma push_rest (n : ℕ) (z : Bar (K × Q)) :
    push F.prodMap (C.rest H n z) = D.rest H n (push F.prodMap z) := by
  rw [rest_apply,rest_apply,map_sub,F.push_twisted,F.push_correction]

lemma push_iterateFill (n r : ℕ) (z : Bar (K × Q)) :
    push F.prodMap (C.iterateFill H n r z) = D.iterateFill H n r (push F.prodMap z) := by
  induction r generalizing z with
  | zero => simp [iterateFill]
  | succ r ih =>
    rw [iterateFill_succ,iterateFill_succ,map_add,F.push_correction,ih,F.push_rest]

theorem push_solve (n : ℕ) (z : Bar E) :
    push F.top (C.solve H n z) = D.solve H n (push F.top z) := by
  rw [solve_apply,solve_apply,F.push_decode,F.push_iterateFill,F.push_encode]

end Square

variable {H : Bar K →+ Bar K} {p n r : ℕ}

lemma rest_chains (h : Raises H) {z : Bar (K × Q)} (hz : z ∈ chains (base K Q).ker n) :
    C.rest H n z ∈ chains (base K Q).ker n := by
  rw [rest_apply]
  exact AddSubgroup.sub_mem _ hz
    ⟨twisted_grade (correction_grade h _ hz.1),
      (base_stable C).boundary _ (correction_base h _ hz.2)⟩

lemma rest_closed {z : Bar (K × Q)} (dz : C.twisted z = 0) :
    C.twisted (C.rest H n z) = 0 := by
  rw [rest_apply,map_sub,dz,twisted_sq,sub_zero]

lemma rest_lower (P : Partial H p) (l : n < p) {z : Bar (K × Q)}
    (hz : z ∈ chains (base K Q).ker n) (dz : C.twisted z = 0)
    (hl : z ∈ level (second K Q) (r+1)) : C.rest H n z ∈ level (second K Q) r := by
  have e := C.correction_twisted P.raises hz.1 hz.2
  rw [error_below P l hz.1,dz,map_zero,add_zero,add_zero] at e
  have t : C.rest H n z =
      - correction Q (n+1) H (C.delta z) - C.delta (correction Q (n+1) H z) := by
    rw [rest_apply]
    exact (sub_eq_iff_eq_add.mpr (e.trans (by abel)))
  rw [t]
  exact AddSubgroup.sub_mem _ (AddSubgroup.neg_mem _ (correction_level _ _ (C.delta_lower hl)))
    (C.delta_lower (correction_level _ _ hl))

lemma iterateFill_spec (P : Partial H p) (l : n < p) {z : Bar (K × Q)}
    (hz : z ∈ chains (base K Q).ker n) (dz : C.twisted z = 0)
    (hl : z ∈ level (second K Q) r) :
    C.iterateFill H n r z ∈ chains (base K Q).ker (n+1) ∧
      C.twisted (C.iterateFill H n r z) = z := by
  induction r generalizing z with
  | zero =>
    rw [level_zero,AddSubgroup.mem_bot] at hl
    simp [hl]
  | succ r ih =>
    obtain ⟨hi,di⟩ := ih (C.rest_chains P.raises hz) (C.rest_closed dz)
      (C.rest_lower P l hz dz hl)
    rw [iterateFill_succ,map_add,di]
    exact ⟨AddSubgroup.add_mem _ ⟨correction_grade P.raises _ hz.1,correction_base P.raises _ hz.2⟩ hi,
      by rw [rest_apply,add_sub_cancel]⟩

theorem solve_spec (P : Partial H p) (l : n < p) {z : Bar E} (hz : z ∈ grade E n)
    (hs : push C.p z = 0) (dz : diff E z = 0) :
    C.solve H n z ∈ grade E (n+1) ∧ push C.p (C.solve H n z) = 0 ∧
      diff E (C.solve H n z) = z := by
  have g : C.encode z ∈ chains (base K Q).ker n :=
    ⟨C.encode_grade hz,AddMonoidHom.mem_ker.mpr (by rw [base_encode,hs])⟩
  obtain ⟨hw,dw⟩ := C.iterateFill_spec P l g (by rw [← encode_diff,dz,map_zero])
    (grade_level _ g.1)
  rw [solve_apply]
  exact ⟨C.decode_grade hw.1,by rw [decode_base]; exact hw.2,
    by rw [← decode_twisted,dw,decode_encode]⟩

end

end HaefligerThurston.Tail.Chart
