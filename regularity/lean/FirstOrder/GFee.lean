import FirstOrder.GTime
import TransportCore.PathsPropagation
import TransportCore.WallTerms

/-! # The number and location of the faces of a time cell

An ordinary face stays at its original stage. An edge of the time interval
adds two endpoint terms, one at the next stage. Its stronger size bound
allows each endpoint to satisfy the corresponding vertex test.
-/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools.Paths FiniteOrderTools.Placement.Linear
open FiniteOrderTools.Refinement.Tuples

private theorem signed_fee {B : Type} [AddCommGroup B] {P : B → Prop}
    {x : B} (h : P x) (j : ℕ) : Terms P 1 ((-1 : ℤ)^j • x) := by
  induction j with
  | zero => rw [pow_zero,one_zsmul]; exact .single h
  | succ j ih => rw [pow_succ,mul_neg_one,neg_zsmul]; exact ih.neg

private theorem sum_fee {B : Type} [AddCommGroup B] {P : B → Prop}
    {m : ℕ} (f : Fin m → B) (h : ∀ i, P (f i)) :
    Terms P m (∑ i, (-1 : ℤ)^i.val • f i) := by
  suffices hs : ∀ s : Finset (Fin m),
      Terms P s.card (∑ i ∈ s, (-1 : ℤ)^i.val • f i) by
    simpa only [Finset.card_univ,Fintype.card_fin] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,Nat.add_comm s.card]
    exact (signed_fee (h i) i.val).add ih

private theorem face_fee {B : Type} [AddCommGroup B] {P : B → Prop}
    {M : Model} {r : ℕ} (F : M.A →+ B) (x : M.obj (r+1))
    (h : ∀ j : Fin (r+2), P (F (Model.red (M.pull x j.succAbove)))) :
    Terms P (r+2) (F (M.d (Model.red x))) := by
  rw [Model.d_red,map_sum]
  simp only [map_zsmul]
  exact sum_fee (fun j : Fin (r+2) => F (Model.red (M.pull x j.succAbove))) h

private theorem edge_face_fee {B : Type} [AddCommGroup B] {P : B → Prop}
    {M : Model} {r : ℕ} (F : M.A →+ B) (x : M.obj r)
    (h : ∀ m, m+1 = r → ∀ v : Fin (m+1) → Fin (r+1), P (F (Model.red (M.pull x v)))) :
    Terms P (r+1) (F (M.d (Model.red x))) := by
  cases r with
  | zero =>
    rw [M.vertex x,Model.red_base,map_zero,map_zero]
    exact Terms.empty
  | succ m => exact face_fee F x (fun j => h m rfl j.succAbove)

/-- The stronger test on a time edge also gives the test at its lower endpoint. -/
theorem Size.mono {n k i : ℕ} {I : Type} {x : Arr n I k} (h : Size (i+1) x) :
    Size i x := by
  have hx := h.resolve_left (Nat.succ_ne_zero _)
  right
  intro s a b y
  exact (hx s a b y).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i))

/-- Restriction of the two endpoints does not enlarge the spatial derivative error. -/
theorem Size.pull {n k m i : ℕ} {I : Type} {x : Arr n I k} (h : Size i x)
    (v : Fin (m+1) → Fin (k+1)) : Size i (HTFirst.pull v x) := by
  rcases h with h|h
  · exact .inl h
  exact .inr fun s a b y => h s (stdSimplex.map v a) (stdSimplex.map v b) y

/-- The time differential lowers total degree, moves at most one stage,
and uses at most the common fee of signed terms. -/
theorem descend {n : ℕ} {I : Type} (p i r : ℕ) (a : A n I) (h : Item p i (r+1) a) :
    Terms (fun b => ∃ j, Near 1 i j ∧ Item p j r b) (p+4) (d n I a) := by
  let B : A n I → Prop := fun b => ∃ j, Near 1 i j ∧ Item p j r b
  obtain ⟨hr,hs⟩ := h
  have hdeg : r ≤ p+1 := by omega
  rcases hs with ⟨x,hx,rfl⟩ | ⟨k,hk,x,hx,rfl⟩
  · rw [d_V]
    refine (face_fee (M := X n I) (P := B) (r := r) (V i) x ?_).enlarge (by omega)
    intro j
    exact ⟨i,Near.self _ _,hdeg,.inl ⟨_,hx.pull j.succAbove,rfl⟩⟩
  have hkr : r = k := Nat.succ.inj hk
  subst k
  rw [d_H]
  have h₀ : Terms B 1 (V i (Model.red (M := X n I) x)) :=
    .single ⟨i,Near.self _ _,hdeg,.inl ⟨x,hx.mono,rfl⟩⟩
  have h₁ : Terms B 1 (V (i+1) (Model.red (M := X n I) x)) :=
    .single ⟨i+1,⟨by omega,le_rfl⟩,hdeg,.inl ⟨x,hx,rfl⟩⟩
  have hd : Terms B (r+1) (H i ((X n I).d (Model.red (M := X n I) x))) := by
    apply edge_face_fee (M := X n I) (r := r)
    intro m hm v
    exact ⟨i,Near.self _ _,hdeg,.inr ⟨m,hm.symm,_,hx.pull v,rfl⟩⟩
  exact ((h₀.sub h₁).sub hd).enlarge (by omega)

end HTFirst.Time
