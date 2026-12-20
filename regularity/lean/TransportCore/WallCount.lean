import TransportCore.WallBinomial
import Mathlib.Data.Nat.Choose.Sum

/-! Counting every split in an Alexander–Whitney sum. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {S : Set X} {T : Set Y}
    {A : Type} [AddCommGroup A] {P : A → Prop}

theorem cut_count (φ : Bil X Y A) (l : List (X × Y)) (ct : ℕ → ℕ)
    (e : l.length = n+1) (hl : ∀ p ∈ l, p ∈ S ×ˢ T)
    (h : ∀ i j, i+j=n → ∀ a, atom S i a → ∀ b, atom T j b → Terms P (ct i) (φ a b)) :
    Terms P (∑ i ∈ Finset.range (n+1), ct i) (cut φ l) := by
  induction l generalizing φ n ct with
  | nil => simp at e
  | cons p ps ih =>
    have hp := hl p (List.mem_cons_self ..)
    have u : atom S 0 (simplex [p.1]) :=
      ⟨_,rfl,fun _ g => (List.mem_singleton.mp g).symm ▸ hp.1,rfl⟩
    have v : atom T n (simplex ((p::ps).map Prod.snd)) := by
      refine ⟨_,by rw [List.length_map,e],?_,rfl⟩
      intro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact (hl _ ha).2
    rw [cut,Finset.sum_range_succ',add_comm _ (ct 0)]
    refine (h 0 n (zero_add _) _ u _ v).add ?_
    cases n with
    | zero =>
      rw [List.length_cons] at e
      rw [List.length_eq_zero_iff.mp (Nat.succ.inj e),cut]
      exact Terms.empty
    | succ n =>
      apply ih _ (fun i => ct (i+1)) (Nat.succ.inj e) (fun a ha => hl _ (List.mem_cons_of_mem p ha))
      rintro i j h' _ ⟨xs,hx,k,rfl⟩ b hb
      rw [liftX_apply]
      apply h (i+1) j (by omega) _ _ _ hb
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        rw [cone_simplex]
        refine ⟨_,by rw [List.length_cons,hx],fun y hy => ?_,rfl⟩
        exact (List.mem_cons.mp hy).elim (fun t => t.symm ▸ hp.1) (k _)

end FiniteOrderTools.Refinement.Tuples
