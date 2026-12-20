import Range.ALayerCode
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-! Representatives of the separated clusters of leading sums. -/

noncomputable section
namespace HTRange.A.LayerCode
open FiniteTransport

variable {p n d B : ℕ} {g : Grid p n d B} {H α C : ℝ} {P : ℕ → Addr p → E n}

/-- A finite code refining an equivalence relation supplies finitely many representatives. -/
private lemma transversal {X Y : Type} [Nonempty X] [Finite Y]
    (D : X → Prop) (rel : X → X → Prop) (label : X → Y)
    (refl : ∀ x, D x → rel x x)
    (sym : ∀ x y, D x → D y → rel x y → rel y x)
    (tr : ∀ x y z, D x → D y → D z → rel x y → rel y z → rel x z)
    (same : ∀ x y, D x → D y → label x = label y → rel x y) :
    ∃ (s : Finset X) (rep : X → X),
      (∀ x ∈ s, D x) ∧ (∀ x, D x → rep x ∈ s) ∧
      (∀ x ∈ s, rep x = x) ∧ (∀ x, D x → rel x (rep x)) ∧
      ∀ x ∈ s, ∀ y ∈ s, rel x y → x = y := by
  classical
  let bucket (x : X) : Set X := {y | D y ∧ rel x y}
  let pick (b : Set X) := if h : b.Nonempty then h.choose else Classical.arbitrary X
  let rep (x : X) := pick (bucket x)
  have mem (x : X) (hx : D x) : D (rep x) ∧ rel x (rep x) := by
    have hn : (bucket x).Nonempty := ⟨x,hx,refl x hx⟩
    change pick (bucket x) ∈ bucket x
    simpa only [pick, hn, ↓reduceDIte] using hn.choose_spec
  have eq (x y : X) (hx : D x) (hy : D y) (h : rel x y) : rep x = rep y := by
    apply congrArg pick
    ext z
    exact ⟨fun hz => ⟨hz.1,tr y x z hy hx hz.1 (sym x y hx hy h) hz.2⟩,
      fun hz => ⟨hz.1,tr x y z hx hy hz.1 h hz.2⟩⟩
  let S : Set X := {x | D x ∧ rep x = x}
  have uniq (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (e : rel x y) : x = y :=
    hx.2.symm.trans ((eq x y hx.1 hy.1 e).trans hy.2)
  have hfin : S.Finite := by
    apply Set.Finite.of_injOn (f := label) (t := Set.univ) (fun _ _ => Set.mem_univ _)
      _ Set.finite_univ
    exact fun x hx y hy he => uniq x hx y hy (same x y hx.1 hy.1 he)
  refine ⟨hfin.toFinset, rep, fun _ h => (hfin.mem_toFinset.mp h).1, ?_,
    fun _ h => (hfin.mem_toFinset.mp h).2, fun x hx => (mem x hx).2, ?_⟩
  · intro x hx
    obtain ⟨hy,hr⟩ := mem x hx
    exact hfin.mem_toFinset.mpr ⟨hy,(eq x _ hx hy hr).symm⟩
  · exact fun x hx y hy => uniq x (hfin.mem_toFinset.mp hx) y (hfin.mem_toFinset.mp hy)

/-- All members of a code share a radius with an empty sixteenfold annulus. -/
structure Radii (g : Grid p n d B) (H C : ℝ) (P : ℕ → Addr p → E n) (k : ℕ) where
  size : Addr p → ℝ
  lo : ∀ a, 10*C*g.q^(k+1) ≤ size a
  hi : ∀ a, size a ≤ H*g.q^(k+1)
  eq : ∀ a b, key B k a = key B k b → size a = size b
  gap : ∀ a b, Legal B a → Legal B b → key B k a = key B k b →
    dist (P k a) (P k b) ≤ size a ∨ 16 * size a < dist (P k a) (P k b)

lemma radii (h : Separation g H α C P) (k : ℕ) : Nonempty (Radii g H C P k) := by
  let L := 10*C*g.q^(k+1)
  have hC : 0 < C := zero_lt_one.trans_le h.bound
  have hL : 0 < L := mul_pos (mul_pos (by norm_num) hC) (pow_pos g.pos _)
  let D (s : Key p B k) (a : Addr p) := Legal B a ∧ key B k a = s
  have uniq (s : Key p B k) (a b : Addr p) (ha : D s a) (hb : D s b)
      (eq : status B k a = status B k b) : P k a = P k b :=
    h.same k a b ha.1 hb.1 ((key_eq h.big ha.1 hb.1).mp (ha.2.trans hb.2.symm)) eq
  choose R h₀ h₁ h₂ using fun s => annulus (D s) (status B k) (P k) (uniq s) L hL
  refine ⟨⟨fun a => R (key B k a), fun a => h₀ _, ?_,
    fun _ _ e => congrArg R e, ?_⟩⟩
  · intro a
    apply (h₁ (key B k a)).trans
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    unfold L
    rw [mul_right_comm (10*C)]
    exact mul_le_mul_of_nonneg_right h.high (pow_pos g.pos _).le
  · intro a b ha hb e
    exact h₂ _ a b ⟨ha,rfl⟩ ⟨hb,e.symm⟩

variable {k : ℕ}

def Radii.close (R : Radii g H C P k) (a b : Addr p) : Prop :=
  key B k a = key B k b ∧ dist (P k a) (P k b) ≤ R.size a

structure Clusters (R : Radii g H C P k) where
  reps : Finset (Addr p)
  rep : Addr p → Addr p
  legal : ∀ a ∈ reps, Legal B a
  mem : ∀ a, Legal B a → rep a ∈ reps
  fixed : ∀ a ∈ reps, rep a = a
  close : ∀ a, Legal B a → R.close a (rep a)
  separate : ∀ a ∈ reps, ∀ b ∈ reps, R.close a b → a = b

lemma clusters (h : Separation g H α C P) (R : Radii g H C P k) :
    Nonempty (Clusters R) := by
  have hC : 0 < C := zero_lt_one.trans_le h.bound
  have hn (a : Addr p) : 0 ≤ R.size a :=
    (mul_pos (mul_pos (by norm_num : 0 < (10:ℝ)) hC) (pow_pos g.pos _)).le.trans (R.lo a)
  let tagPair (a : Addr p) := (key B k a,status B k a)
  have eq (a b : Addr p) (ha : Legal B a) (hb : Legal B b) (e : tagPair a = tagPair b) :
      R.close a b := by
    have hk : key B k a = key B k b := congrArg Prod.fst e
    refine ⟨hk,?_⟩
    rw [h.same k a b ha hb ((key_eq h.big ha hb).mp hk) (congrArg Prod.snd e),dist_self]
    exact hn a
  have refl (a : Addr p) (_ : Legal B a) : R.close a a :=
    ⟨rfl,(dist_self _).le.trans (hn a)⟩
  have sym (a b : Addr p) (_ : Legal B a) (_ : Legal B b) (e : R.close a b) :
      R.close b a := by
    refine ⟨e.1.symm,?_⟩
    rw [dist_comm, ← R.eq a b e.1]
    exact e.2
  have tr (a b c : Addr p) (ha : Legal B a) (_ : Legal B b) (hc : Legal B c)
      (hab : R.close a b) (hbc : R.close b c) : R.close a c := by
    have hk := hab.1.trans hbc.1
    refine ⟨hk,?_⟩
    rcases R.gap a c ha hc hk with hsmall | hfar
    · exact hsmall
    have htri := dist_triangle (P k a) (P k b) (P k c)
    linarith only [htri,hab.2,hbc.2,R.eq a b hab.1,hn a,hfar]
  obtain ⟨s,f,hl,hm,hf,hc,hs⟩ := transversal (Legal B) R.close tagPair refl sym tr eq
  exact ⟨⟨s,f,hl,hm,hf,hc,hs⟩⟩

end HTRange.A.LayerCode
