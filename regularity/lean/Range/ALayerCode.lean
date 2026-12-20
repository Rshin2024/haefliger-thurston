import Range.AData
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

/-! Finite codes for the head and all tail groups. The annulus radius is chosen
once for a whole code, from the ordered pairs of the next digit statuses. -/

noncomputable section
namespace HTRange.A.LayerCode
open FiniteTransport

variable {p n d B k : ℕ}

abbrev Key (p B k : ℕ) :=
  (Fin (k+1) × (Fin p → Fin (B^k+1))) ⊕
  ((Fin p → Fin (B^k+1)) × (Fin k → Fin p → Fin 3))

private def clip (m a : ℕ) : Fin (m+1) := ⟨min a m, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma clip_val {m a : ℕ} (ha : a ≤ m) : (clip m a).val = a :=
  min_eq_left ha

def key (B k : ℕ) (a : Addr p) : Key p B k :=
  if h : a.1 ≤ k then
    .inl (⟨a.1,Nat.lt_succ_of_le h⟩, fun i => clip (B^k) (a.2 i))
  else
    .inr (fun i => clip (B^k) (a.2 i % B^k), fun j => status B j.val a)

lemma key_eq {a b : Addr p} (hB : 4 ≤ B) (ha : Legal B a) (hb : Legal B b) :
    key B k a = key B k b ↔ Grouped B k a b := by
  have hp : 0 < B := by omega
  constructor
  · intro h
    unfold key at h
    split at h <;> split at h
    · rename_i h₁ h₂
      have hy := Sum.inl.inj h
      left
      apply Prod.ext
      · exact congrArg Fin.val (congrArg Prod.fst hy)
      · funext i
        have hh := congrArg Fin.val (congrFun (congrArg Prod.snd hy) i)
        have ea : a.2 i ≤ B^k := (ha i).trans (Nat.pow_le_pow_right hp h₁)
        have eb : b.2 i ≤ B^k := (hb i).trans (Nat.pow_le_pow_right hp h₂)
        exact (clip_val ea).symm.trans (hh.trans (clip_val eb))
    · contradiction
    · contradiction
    · rename_i h₁ h₂
      have hy := Sum.inr.inj h
      refine Or.inr ⟨lt_of_not_ge h₁,lt_of_not_ge h₂,?_,?_⟩
      · intro i
        have hh := congrArg Fin.val (congrFun (congrArg Prod.fst hy) i)
        have pos : 0 < B^k := pow_pos hp _
        exact (clip_val (Nat.mod_lt _ pos).le).symm.trans
          (hh.trans (clip_val (Nat.mod_lt _ pos).le))
      · intro j hj
        exact congrFun (congrArg Prod.snd hy) ⟨j,hj⟩
  · rintro (rfl | ⟨h₁,h₂,hr,hs⟩)
    · rfl
    · simp only [key, not_le.mpr h₁, not_le.mpr h₂, ↓reduceDIte]
      apply congrArg Sum.inr
      exact Prod.ext (funext fun i => congrArg (clip (B^k)) (hr i))
        (funext fun j => hs j.val j.isLt)

/-- A finite status alphabet rules out a distinct near-collision in every annulus. -/
lemma annulus {X Y S : Type} [MetricSpace Y] [Fintype S] (D : X → Prop)
    (t : X → S) (F : X → Y)
    (uniq : ∀ a b, D a → D b → t a = t b → F a = F b)
    (L : ℝ) (hL : 0 < L) :
    ∃ R : ℝ, L ≤ R ∧ R ≤ L * 16 ^ (Fintype.card S ^ 2) ∧
      ∀ a b, D a → D b → dist (F a) (F b) ≤ R ∨ 16 * R < dist (F a) (F b) := by
  classical
  let m := Fintype.card S ^ 2
  let radius := fun j : ℕ => L * 16 ^ j
  have mono : Monotone radius := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hij) hL.le
  by_contra hn
  have hex (i : Fin (m+1)) :
      ∃ a b, D a ∧ D b ∧ radius i.val < dist (F a) (F b) ∧
        dist (F a) (F b) ≤ 16 * radius i.val := by
    by_contra! he
    apply hn
    have h₀ : radius 0 = L := by simp [radius]
    refine ⟨radius i.val, h₀ ▸ mono (Nat.zero_le i.val), mono (Nat.le_of_lt_succ i.isLt), ?_⟩
    intro a b ha hb
    exact or_iff_not_imp_left.mpr (fun h => he a b ha hb (lt_of_not_ge h))
  choose a b hp using hex
  let pairs := fun i => (t (a i), t (b i))
  have excl (i j : Fin (m+1)) (eq : pairs i = pairs j) (lt : i < j) : False := by
    have ea := uniq _ _ (hp i).1 (hp j).1 (congrArg Prod.fst eq)
    have eb := uniq _ _ (hp i).2.1 (hp j).2.1 (congrArg Prod.snd eq)
    have hu := (hp i).2.2.2
    rw [ea, eb, show 16 * radius i.val = radius (i.val+1) by
      unfold radius
      rw [pow_succ', mul_left_comm]] at hu
    exact (not_lt.mpr (hu.trans (mono lt))) (hp j).2.2.1
  have hinj : Function.Injective pairs := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (excl i j eq h).elim
    · exact h
    · exact (excl j i eq.symm h).elim
  have hcard := Fintype.card_le_of_injective pairs hinj
  rw [Fintype.card_fin, Fintype.card_prod, ← sq] at hcard
  exact Nat.not_succ_le_self m hcard

end HTRange.A.LayerCode
