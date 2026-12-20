import TransportCore.AssemblyEdges

/-!
# Reduction of a filled bottom-row cycle to edges

A row consists of the admissible arrays of one horizontal degree.
Every face operation is required to be additive only on the relevant
degree of that row. The total boundary is the literal finite sum of
these operations. A bar action may drop horizontal degree by more than
one. The sign on the diagonal is the total-complex sign.
-/

namespace FiniteOrderTools.Assembly
noncomputable section
open Refinement

abbrev Rows (I G : Type) := ℕ → I → G

variable {I G V : Type} [AddCommGroup G] [AddCommGroup V]

def Below (k : ℕ) (z : Rows I G) := ∀ r, k < r → z r = 0

def degree (L : ℕ → Slots I G V) (n : ℕ) : AddSubgroup (Rows I G) where
  carrier := {z | (∀ r, z r ∈ (L r).Q.chain (n-r)) ∧ Below n z}
  zero_mem' := ⟨fun _ => AddSubgroup.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,bx⟩ ⟨hy,by'⟩
    exact ⟨fun r => AddSubgroup.add_mem _ (hx r) (hy r),
      fun r h => by rw [Pi.add_apply,bx r h,by' r h,zero_add]⟩
  neg_mem' := by
    rintro x ⟨hx,bx⟩
    exact ⟨fun r => AddSubgroup.neg_mem _ (hx r),fun r h => by rw [Pi.neg_apply,bx r h,neg_zero]⟩

structure Layout (L : ℕ → Slots I G V) where
  face : ℕ → (I → G) → Rows I G
  subtract : ∀ r q, ∀ x ∈ (L r).Q.chain q, ∀ y ∈ (L r).Q.chain q,
    face r (x-y) = face r x - face r y
  grade : ∀ n r, r ≤ n+1 → ∀ x ∈ (L r).Q.chain (n+1-r), face r x ∈ degree L n
  lower : ∀ r q, ∀ x ∈ (L r).Q.chain q, Below r (face r x)
  vertical : ∀ r q, ∀ x ∈ (L r).Q.chain q,
    face r x r = sign _ r ((L r).Q.d x)

namespace Layout

variable {L : ℕ → Slots I G V} (D : Layout L)

def boundary (n : ℕ) (z : Rows I G) := ∑ r ∈ Finset.range (n+1), D.face r (z r)

lemma zero (r : ℕ) : D.face r 0 = 0 := by
  have h := D.subtract r 0 0 (AddSubgroup.zero_mem _) 0 (AddSubgroup.zero_mem _)
  rwa [sub_self,sub_self] at h

lemma down {n : ℕ} {z : Rows I G} (hz : z ∈ degree L (n+1)) :
    D.boundary (n+1) z ∈ degree L n :=
  sum_mem fun r hr => D.grade n r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) _ (hz.1 r)

lemma boundary_sub {n : ℕ} {z w : Rows I G} (hz : z ∈ degree L n)
    (hw : w ∈ degree L n) :
    D.boundary n (z-w) = D.boundary n z - D.boundary n w := by
  unfold boundary
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun r _ => D.subtract _ _ _ (hz.1 r) _ (hw.1 r))

lemma top {n k : ℕ} {z : Rows I G} (hk : k ≤ n) (hz : z ∈ degree L n) (b : Below k z) :
    D.boundary n z k = sign _ k ((L k).Q.d (z k)) := by
  rw [boundary,Finset.sum_apply,Finset.sum_eq_single k]
  · exact D.vertical k _ _ (hz.1 k)
  · intro r _ e
    rcases lt_or_gt_of_ne e with h|h
    · exact D.lower r _ _ (hz.1 r) k h
    · rw [b r h,D.zero]; rfl
  · intro e
    exact (e (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

lemma closed_top {n k : ℕ} {z : Rows I G} (hk : k ≤ n) (h0 : 0 < k)
    (hz : z ∈ degree L n) (b : Below k z) (hd : Below 0 (D.boundary n z)) :
    (L k).Q.d (z k) = 0 := by
  have a := D.top hk hz b
  rw [hd k h0] at a
  rw [← sign_twice k ((L k).Q.d (z k)),← a,map_zero]

/-- Only the indicated single-column square identities are used in
reducing a filling of a p-cycle. -/
def Squares (p : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ p+1 → ∀ x ∈ (L r).Q.chain (p+2-r), D.boundary (p+1) (D.face r x) = 0

/-- Lower vanishing is tested on simultaneous chains before projecting
to the array. The degree-zero case follows from reduced chains. -/
def Lower (L : ℕ → Slots I G V) (p : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ p+1 → Subsingleton ((L r).X.H (p+1-r))

variable {p : ℕ}

lemma remove (sq : D.Squares p) (low : Lower L p) {m : ℕ} (hm : m ≤ p)
    {z : Rows I G} (hz : z ∈ degree L (p+1)) (b : Below (m+1) z)
    (hd : Below 0 (D.boundary (p+1) z)) :
    ∃ w ∈ degree L (p+1), Below 1 w ∧ D.boundary (p+1) w = D.boundary (p+1) z := by
  induction m generalizing z with
  | zero => exact ⟨z,hz,b,rfl⟩
  | succ m ih =>
    let r := m+2
    have hr : r ≤ p+1 := by unfold r; omega
    have lr : 2 ≤ r := by unfold r; omega
    have eq : (L r).Q.d (z r) = 0 := D.closed_top hr (by omega) hz b hd
    have vanish := (L r).lower _ (low r lr hr)
    obtain ⟨v,hv,dv⟩ := (L r).Q.fill _ vanish (hz.1 r) eq
    let u := sign _ r v
    have hu : u ∈ (L r).Q.chain (p+2-r) := by
      rw [show p+2-r = p+1-r+1 by omega]
      exact sign_mem r hv
    have top : D.face r u r = z r := by
      rw [D.vertical r _ _ hu]
      unfold u
      rw [sign_natural,sign_twice,dv]
    let y := z - D.face r u
    have hf := D.grade (p+1) r (by omega) _ hu
    have hy : y ∈ degree L (p+1) := AddSubgroup.sub_mem _ hz hf
    have dy : D.boundary (p+1) y = D.boundary (p+1) z := by
      rw [show y = _ from rfl,D.boundary_sub hz hf,sq r lr hr _ hu,sub_zero]
    have by' : Below (m+1) y := by
      intro j hj
      change z j - D.face r u j = 0
      rcases (show r ≤ j by unfold r; omega).eq_or_lt with e | e
      · rw [← e,top,sub_self]
      · rw [b j e,D.lower r _ _ hu j e,sub_zero]
    obtain ⟨w,hw,bw,dw⟩ := ih (by omega) hy by' (by rw [dy]; exact hd)
    exact ⟨_,hw,bw,dw.trans dy⟩

theorem reduce (sq : D.Squares p) (low : Lower L p)
    {z : Rows I G} (hz : z ∈ degree L (p+1)) (hd : Below 0 (D.boundary (p+1) z)) :
    ∃ w ∈ degree L (p+1), Below 1 w ∧ D.boundary (p+1) w = D.boundary (p+1) z :=
  D.remove sq low (Nat.le_refl p) hz hz.2 hd

lemma two_rows (p : ℕ) {z : Rows I G} (b : Below 1 z) :
    D.boundary (p+1) z = D.face 0 (z 0) + D.face 1 (z 1) := by
  have h : Finset.range 2 ⊆ Finset.range (p+1+1) := Finset.range_mono (by omega)
  unfold boundary
  rw [← Finset.sum_subset h]
  · simp [Finset.sum_range_succ]
  · intro r _ hr
    rw [b r (by simp only [Finset.mem_range] at hr; omega),D.zero]

/-- A positive actor degree contributes at least one in addition to
the bar length. Thus it cannot appear on an edge. -/
theorem edge_shape (pos bar actor : ℕ) (empty : bar = 0 → actor = 0)
    (h : pos + bar + actor = 1) :
    (pos = 1 ∧ bar = 0 ∧ actor = 0) ∨ (pos = 0 ∧ bar = 1 ∧ actor = 0) := by
  omega

variable {P K : Type} (F : Edges (L 1) I G P K)

def IsEdgeFormula (p : ℕ) : Prop :=
  ∀ x ∈ (L 1).Q.chain p, D.face 1 x 0 = F.boundary x

/-- The two remaining pieces are an ordinary vertical boundary and
the horizontal boundary of an actual admissible family of cycles. -/
theorem edges (sq : D.Squares p) (low : Lower L p) (face : D.IsEdgeFormula F p)
    {z : Rows I G} (hz : z ∈ degree L (p+1)) (hd : Below 0 (D.boundary (p+1) z)) :
    ∃ v ∈ (L 0).Q.chain (p+1), ∃ x ∈ (L 1).Q.cycles p,
      D.boundary (p+1) z 0 = (L 0).Q.d v + F.boundary x := by
  obtain ⟨w,hw,bw,dw⟩ := D.reduce sq low hz hd
  have h0 : w 0 ∈ (L 0).Q.chain (p+1) := hw.1 0
  have h1 : w 1 ∈ (L 1).Q.chain p := hw.1 1
  have d1 := D.closed_top (show 1 ≤ p+1 by omega) (by omega) hw bw (by rw [dw]; exact hd)
  refine ⟨_,h0,_,((L 1).Q.cycle p).mpr ⟨h1,d1⟩,?_⟩
  rw [← dw,D.two_rows p bw,Pi.add_apply,D.vertical _ _ _ h0,sign_zero,face _ h1]

end Layout

end
end FiniteOrderTools.Assembly
