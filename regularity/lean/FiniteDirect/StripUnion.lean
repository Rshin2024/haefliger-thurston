import FiniteDirect.StripSupport
import FiniteDirect.StripHomology

/-! Mayer–Vietoris directly on supports, including the degree-one case. -/
noncomputable section
namespace FiniteOrderTools.Strip

variable {X : Obj} {N M : ℕ}

lemma Acyclic.mono (h : Acyclic X N) (e : M ≤ N) : Acyclic X M :=
  fun p hp => h p (hp.trans e)

lemma Obj.Reduced.d_one (r : X.Reduced) (z : X.Ch 1) : X.d 0 z = 0 := by
  obtain ⟨b,hb⟩ := r
  rw [Obj.expand z,map_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [map_zsmul,Obj.d_gen,Fin.sum_univ_two,hb (X.face 0 x),hb (X.face 1 x)]
  simp

namespace Part
variable {P Q : Part X}

@[ext] lemma ext (h : ∀ k (x : X.simplex k), P.mem x ↔ Q.mem x) : P = Q := by
  cases P
  cases Q
  congr
  funext k x
  exact propext (h k x)

theorem AcyclicOn.union (hp : P.AcyclicOn N) (hq : Q.AcyclicOn N)
    (h : (P.inter Q).AcyclicOn (N-1)) (r : X.Reduced) :
    (P.union Q).AcyclicOn N := by
  intro p hn z hz he
  obtain ⟨u,v,hu,hv,rfl⟩ := hz.split
  rw [map_add] at he
  have eu := eq_neg_of_add_eq_zero_left he
  have cross : (P.inter Q).Support (X.d p u) := by
    have hv' : Q.Support (X.d p u) := by rw [eu]; exact hv.d.neg
    exact fun x hx => ⟨hu.d x hx,hv' x hx⟩
  obtain ⟨a,ha,ea⟩ : ∃ a : X.Ch (p+1), (P.inter Q).Support a ∧ X.d p a = X.d p u := by
    cases p with
    | zero => exact ⟨0,support_zero _ _,(r.d_one _).trans (r.d_one _).symm⟩
    | succ p => exact h p (by omega) _ cross (X.d_sq u)
  have hu' : P.Support (u-a) := hu.sub (ha.mono fun _ g => g.1)
  have hv' : Q.Support (v+a) := hv.add (ha.mono fun _ g => g.2)
  obtain ⟨c,hc,ec⟩ := hp p hn _ hu' (by rw [map_sub,ea,sub_self])
  obtain ⟨d,hd,ed⟩ := hq p hn _ hv' (by rw [map_add,ea,add_comm,he])
  refine ⟨c+d,(hc.mono (Q:=P.union Q) fun _ g => Or.inl g).add
    (hd.mono fun _ g => Or.inr g),?_⟩
  rw [map_add,ec,ed]
  abel

end Part
end FiniteOrderTools.Strip
