import DirectAnswer

/-!
# From any filling range to the corresponding connectivity range

The geometric proof works independently of the value of the range
for compact supports. The first known nonzero homotopy group therefore
obstructs any higher filling range. Its nonvanishing is a hypothesis
only of the last corollary, not of the smooth theorem.
-/
noncomputable section
namespace SmoothTransport.Box
open HaefligerThurston Strip

variable {n d : ℕ}

theorem window_range {R : Region n} (w : Window R) (h : Acyclic (transports n) d) :
    Acyclic (obj R) d :=
  h.retract w.out w.back (fun _ u => w.retract u)

theorem spatial_range (h : Acyclic (transports n) d) (j : ℕ)
    (A : Finset (Fin n)) (hA : A.card+j = n)
    (l u : Fin n → ℝ) (hu : ∀ i, l i < u i) :
    Acyclic (obj (walls l u A)) (d+j) := by
  induction j generalizing A l u with
  | zero =>
    have e : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
    subst A
    exact window_range (wallWindow l u hu) h
  | succ j ih =>
    have c : A.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ,Fintype.card_fin]; omega
    obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card c
    let D : Slab n := ⟨l,u,hu,r,A,hr⟩
    change Acyclic (obj (walls D.l D.u D.walls)) _
    rw [←D.same]
    apply D.step (free D) _ (D.lt D.r)
    intro a b hab
    rw [D.closed,show d+j.succ-1=d+j by omega]
    have he : (insert D.r D.walls).card + j = n := by
      rw [Finset.card_insert_of_notMem D.free]
      change A.card+1+j=n
      omega
    exact ih _ he _ _ (D.updated_lt a b hab)

lemma range_cube (h : Acyclic (transports n) d) :
    Acyclic (obj (unitRegion n)) (d+n) := by
  have he : walls (fun _ : Fin n => -1) (fun _ => 1) ∅ = unitRegion n := by
    refine region_eq rfl ?_
    ext x
    simp [walls,unitRegion]
  rw [←he]
  exact spatial_range h n ∅ (by simp) _ _ (fun _ => neg_lt_self zero_lt_one)
end SmoothTransport.Box

namespace HaefligerThurston.Geometric.Above
open Hur.SphereGlue Strip SmoothTransport.Box
open scoped Topology
variable {n k d : ℕ}

theorem from_cube (hk : 2 ≤ k) (h : Acyclic (obj (unitRegion n)) d)
    (hu : k ≤ d) (low : ∀ i < k, Subsingleton (π_ i (Framed n) (basepoint n))) :
    Subsingleton (π_ k (Framed n) (basepoint n)) := by
  apply detect hk low
  intro f
  obtain ⟨m,u,⟨t⟩,e⟩ := Front.thick_family f
  obtain ⟨p⟩ := t.transport
  cases k with
  | zero => omega
  | succ j =>
    apply invisible_homotopic e
    exact invisible_transfer (X:=obj (unitRegion n)) (Y:=Framed n) (k:=j)
      p.label (h j hu _ p.label_cycle) u.realize (boxReader t.base)
      (reader_good t.base) p.pathReader p.path_good p.first_match p.last_match

theorem range (hn : 0 < n) (h : Acyclic (transports n) d) (k : ℕ) (hk : k ≤ d+n) :
    Subsingleton (π_ k (Framed n) (basepoint n)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k < n
    · exact Front.through_lower k n e
    by_cases he : k = 1
    · have hz : n = 1 := by omega
      subst k n
      exact rank_one_loop
    exact from_cube (by omega) (range_cube h) hk fun j hj => ih j hj (by omega)

theorem next_cycle (hn : 0 < n)
    (e : ¬ Subsingleton (π_ (2*n+1) (Framed n) (basepoint n))) :
    ∃ z : (transports n).Ch (n+1), (transports n).d n z = 0 ∧
      ¬ ∃ w : (transports n).Ch (n+2), (transports n).d (n+1) w = z := by
  by_contra! h
  have u : Acyclic (transports n) (n+1) := by
    intro p hp z hz
    rcases lt_or_eq_of_le hp with hl|he
    · exact transports_fill n p (by omega) z hz
    have eq : p = n := by omega
    subst p
    exact h z hz
  exact e (range hn u _ (by omega))

#print axioms range
#print axioms next_cycle
end HaefligerThurston.Geometric.Above
