import HigherRealBarBi

/-!
# Relative acyclicity by dimension shifting

The only restriction hypothesis in the top degree is on the starting
cocycle itself. This avoids any circularity when applying the result
to a product with both factors equal to the group in question.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous

variable {N G Q A X : Type} [Group N] [Group G] [Group Q] [AddCommGroup A]
  {p q n : ℕ} {S : Set G}

def nilVec (X : Type) : Vec X 0 := Fin.elim0

lemma closed_one (x : X) (f : C X A 1) (h : δ f = 0) (u v : Vec X 1) : f u = f v := by
  have he := ins_δ x f
  rw [h,map_zero,eq_comm,sub_eq_zero] at he
  rw [he,δ_empty _ _ (nilVec X),δ_empty _ _ (nilVec X)]

namespace Extension

variable {E : Extension N G Q}

lemma base {F : Bi Q G A (p+1) 1} (h : E.Diag F) (hc : V F = 0)
    (hh : H F = 0) (hr : Rel S F) (hQ : S.Nonempty ∨ Acyclic Q A p) :
    ∃ B : Bi Q G A p 0, E.Diag B ∧ V (H B) = F := by
  let f : C Q A (p+1) := fun u => F u (fun _ => 1)
  have he (u : Vec Q (p+1)) (v : Vec G 1) : F u v = f u :=
    closed_one 1 _ (congrFun hc u) _ _
  have hb : Exact f := by
    rcases hQ with ⟨x,hx⟩ | hq
    · have hf : f = 0 := funext fun u => (he u (fun _ => x)).symm.trans
        (hr u _ (fun _ => hx))
      rw [hf]; exact Exact.zero
    · apply hq
      · intro a; ext u
        have t := h (E.s a) u (fun _ => 1)
        rw [E.ps,he,he] at t
        exact t
      · ext u
        change δ (fun w => F w (fun _ => 1)) u = _
        rw [← H_apply,hh];rfl
  obtain ⟨b,hb,db⟩ := hb
  refine ⟨fun u _ => b u, fun g u _ => congrFun (hb (E.p g)) u, ?_⟩
  ext u v
  rw [V_apply, δ_empty _ _ (nilVec G), H_apply, he]
  exact congrFun db u

lemma shift (hS : E.Side S) {F : Bi Q G A (p+1) (q+1)}
    (h : E.Diag F) (hc : V F = 0) (hh : H F = 0) (hr : Rel S F)
    (hN : 0 < q → ∀ u, Exact (pull E.j (F u)))
    (hlow : ∀ k, 0 < k → k < q → Acyclic N A k)
    (hQ : S.Nonempty ∨ Acyclic Q A (p+q)) :
    ∃ B : Bi Q G A p q, E.Diag B ∧ V (H B) = F := by
  induction q generalizing p with
  | zero => exact base h hc hh hr hQ
  | succ q ih =>
    obtain ⟨B,hb,db,hrb⟩ := solve_V hS h hc hr (hN (by omega))
    have hc' : V (H B) = 0 := by rw [VH,db,hh]
    have hn (hq : 0 < q) (u : Vec Q (p+2)) : Exact (pull E.j (H B u)) := by
      apply hlow q hq (by omega) _ (hb.H.at_kernel u).restrict
      rw [δ_pull,show δ (H B u) = 0 from congrFun hc' u, map_zero]
    rw [show p+(q+1) = p+1+q by omega] at hQ
    obtain ⟨Y,hy,ey⟩ := ih hb.H hc' (HH B) hrb.H hn
      (fun k hk hk' => hlow k hk (by omega)) hQ
    obtain ⟨X,hx,ex⟩ := solve_H (hb.sub hy.V) (by rw [map_sub, ← VH,ey,sub_self])
    exact ⟨X,hx, by rw [ex,map_sub,VV,sub_zero,db]⟩

theorem relative (hS : E.Side S) (f : C G A (n+1)) (h : Inv f) (hc : δ f = 0)
    (hr : OnZero S f) (hN : Exact (pull E.j f))
    (hlow : ∀ k, 0 < k → k < n → Acyclic N A k)
    (hQ : S.Nonempty ∨ Acyclic Q A n) : Exact f := by
  let F : Bi Q G A (0+1) (n+1) := fun _ => f
  have hf : E.Diag F := fun g _ v => congrFun (h g) v
  have he : H F = 0 := by
    have hu : F = H (fun _ : Vec Q 0 => f) :=
      funext fun u => (δ_empty (fun _ => f) u (nilVec Q)).symm
    rw [hu,HH]
  obtain ⟨B,hb,db⟩ := shift hS hf (funext fun _ => hc) he
    (fun _ => hr) (fun _ _ => hN) hlow (by simpa)
  refine ⟨B (nilVec Q), ?_, ?_⟩
  · intro g; ext v
    have e := hb g (nilVec Q) v
    rw [show L (E.p g) ∘ nilVec Q = nilVec Q from Subsingleton.elim _ _] at e
    exact e
  · have e := congrFun db (fun _ => 1)
    rw [V_apply,H,δ_empty _ _ (nilVec Q)] at e
    exact e

theorem acyclic (E : Extension N G Q) (hn : 0 < n)
    (hN : ∀ k, 0 < k → k ≤ n → Acyclic N A k)
    (hQ : Acyclic Q A n) : Acyclic G A n := by
  intro f h hc
  apply relative E.empty f h hc (fun _ hs => (hs 0).elim) _
    (fun k hk hk' => hN k hk hk'.le) (Or.inr hQ)
  apply hN n hn le_rfl _ (h.pull E.j)
  rw [δ_pull,hc,map_zero]

end Extension
end HaefligerThurston.Homogeneous
