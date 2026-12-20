import TailReduction

/-!
# Residual terms at the two critical degrees
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar AW

noncomputable section

variable {E K Q : Type} [Group E] [Group K] [Group Q]
  {C : Chart E K Q} {H : Bar K →+ Bar K} {p : ℕ}

namespace AW

lemma test_vanish (P : Partial H p) {xs : List K} {ys : List Q}
    (l : 0 < xs.length) (t : xs.length ≤ p) : test (remnant H) xs ys = 0 := by
  have e := P.exactBelow (xs.length-1) (by omega) (gen xs) (gen_grade (by omega))
  rw [test,e,map_zero,AddMonoidHom.zero_apply]

theorem error_below (P : Partial H p) {n : ℕ} (hn : n < p) {z : Bar (K × Q)}
    (hz : z ∈ grade _ n) : transfer Q (remnant H) z = 0 := by
  apply AddSubgroup.mem_bot.mp
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [transfer_gen,AddSubgroup.mem_bot]
  apply cuts_zero
  intro xs ys c
  have a := c.length
  have b := c.right_pos
  exact test_vanish P c.left_pos (by omega)

theorem error_bottom (P : Partial H p) {z : Bar (K × Q)} (hz : z ∈ grade _ p) :
    transfer Q (remnant H) z ∈ level (Chart.second K Q) 1 := by
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [transfer_gen]
  apply cuts_mem
  intro xs ys c
  have a := c.length
  have b := c.right_pos
  by_cases e : xs.length ≤ p
  · rw [test_vanish P c.left_pos e]
    exact AddSubgroup.zero_mem _
  · have t : ys.length = 1 := by omega
    rw [test]
    apply cross_level
    have s := steps_bound id ys
    omega

end AW

namespace Chart

/-- Subtract the bottom-column primitive of the twisted boundary. What
remains is an allowed cycle in degree p+1. -/
lemma edge_mod_cycles (h : C.Cutoff) (hp : 0 < p) (x : Q) {z : Bar K}
    (hz : z ∈ grade K p) (dz : diff K z = 0) :
    edge K x z ∈ level (second K Q) 1 ⊔ cycles C (base K Q).ker (p+1) := by
  cases p with
  | zero => omega
  | succ n =>
    obtain ⟨w,hw,hs,dw⟩ := C.edge_trivial h x hz dz
    refine AddSubgroup.mem_sup.mpr ⟨w,hs.2,edge K x z - w,?_,by abel⟩
    refine ⟨⟨AddSubgroup.sub_mem _ (edge_grade x hz) hw,
      AddSubgroup.sub_mem _ (base_edge x hz) hs.1⟩,?_⟩
    change C.twisted (edge K x z - w) = 0
    rw [map_sub,dw,sub_self]

/-- At total degree p+1, every surviving cut has a base factor of
degree zero or one. The latter has a vertical cycle as its first factor. -/
theorem error_edge (P : Partial H p) (h : C.Cutoff) (hp : 0 < p)
    {z : Bar (K × Q)} (hz : z ∈ grade _ (p+1)) :
    transfer Q (remnant H) z ∈ level (second K Q) 1 ⊔ cycles C (base K Q).ker (p+1) := by
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [transfer_gen]
  apply cuts_mem
  intro xs ys c
  have a := c.length
  have b := c.right_pos
  by_cases e : xs.length ≤ p
  · rw [test_vanish P c.left_pos e]
    exact AddSubgroup.zero_mem _
  · have t : ys.length ≤ 2 := by omega
    rw [test]
    match ys with
    | [] => simp
    | [y] => rw [cross_fiber]; exact AddSubgroup.mem_sup_left (fiber_level _)
    | [y,v] =>
      simp only [List.length_cons,List.length_nil] at a
      have g : gen xs ∈ grade K p := gen_grade (by omega)
      rw [cross_edge]
      exact edge_mod_cycles h hp _ (grade_remnant P.raises g) (P.cycle g)
    | _::_::_::_ =>
      simp only [List.length_cons] at t
      omega

end Chart
end

end HaefligerThurston.Tail
