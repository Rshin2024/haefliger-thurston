import Range.SRaw
import FiniteDirect.RefinementPaths

/-! # Length, base vertex, and tag bounds for the two tagged templates -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples

variable {p B d m : ℕ}

private def valid (B d m : ℕ) (v : List (Addr p)) : Prop :=
  v.length = m ∧ ∀ a ∈ v, Legal B a ∧ a.1 ≤ d

private def rooted (B d m : ℕ) (v : List (Addr p)) : Prop :=
  v.length = m ∧ v.head? = some 0 ∧ ∀ a ∈ v, Legal B a ∧ a.1 ≤ d

private theorem forget_root {e : ℕ} (h : d ≤ e) {z : Raw (Addr p)}
    (hz : z ∈ words (rooted B d m)) : z ∈ words (valid B e m) := by
  have ht : words (rooted B d m (p := p)) ≤ words (valid B e m) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨v,hv,rfl⟩
    exact word_mem ⟨hv.1,fun a ha => ⟨(hv.2.2 a ha).1,(hv.2.2 a ha).2.trans h⟩⟩
  exact ht hz

private theorem prepend_root {z : Raw (Addr p)}
    (hz : z ∈ words (valid B d m)) : prepend 0 z ∈ words (rooted B d (m+1)) := by
  apply prepend_words _ hz
  intro v hv
  refine ⟨congrArg Nat.succ hv.1,rfl,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · exact ⟨fun _ => Nat.zero_le _,Nat.zero_le _⟩
  exact hv.2 a h

private theorem ins_legal (i : Fin (p+1)) {e : ℕ} (he : e ≤ 1)
    {a : Addr p} (ha : Legal B a) : Legal B (ins B i e a) := by
  unfold Legal
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp only [ins, Fin.insertNth_apply_same]
    simpa using Nat.mul_le_mul_right (B^a.1) he
  · intro j
    simp only [ins, Fin.insertNth_apply_succAbove]
    exact ha j

private theorem side_valid {z : Raw (Addr p)} (hz : z ∈ words (valid B d m)) :
    side B p z ∈ words (valid B d m) := by
  rw [side_apply]
  apply AddSubgroup.sum_mem
  intro i _
  have H (e : ℕ) (he : e ≤ 1) : reindex (ins B i e) z ∈ words (valid B d m) := by
    apply map_words _ hz
    intro v hv
    rw [reindex_word]
    apply word_mem
    refine ⟨(List.length_map _).trans hv.1,?_⟩
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact ⟨ins_legal i he (hv.2 w hw).1,(hv.2 w hw).2⟩
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.sub_mem _ (H _ le_rfl) (H _ zero_le_one)) _

private theorem tile_valid {z : Raw (Addr p)} (hz : z ∈ words (valid B 0 m)) :
    tile B 1 p z ∈ words (valid B 1 m) := by
  rw [tile_apply]
  apply AddSubgroup.sum_mem
  intro x _
  apply map_words _ hz
  intro v hv
  rw [reindex_word]
  apply word_mem
  refine ⟨(List.length_map _).trans hv.1,?_⟩
  intro a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  have ht := Nat.eq_zero_of_le_zero (hv.2 w hw).2
  constructor
  · intro i
    have hx := (x i).isLt
    have hi := (hv.2 w hw).1 i
    simp only [join,origin,ht,pow_zero,pow_one,one_mul,add_zero] at hi hx ⊢
    omega
  · simp only [join,origin,ht,add_zero,le_refl]

private theorem cube_rooted (B p : ℕ) :
    Q B p ∈ words (rooted B 0 (p+1)) := by
  induction p with
  | zero =>
    rw [Q]
    apply word_mem
    refine ⟨rfl,rfl,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨fun _ => Nat.zero_le _,le_rfl⟩
  | succ p ih =>
    rw [Q]
    exact prepend_root (side_valid (forget_root le_rfl ih))

private theorem prism_rooted (B p : ℕ) :
    W B p ∈ words (rooted B 1 (p+2)) := by
  have H (k : ℕ) :
      Q B k - tile B 1 k (Q B k) ∈ words (valid B 1 (k+1)) :=
    AddSubgroup.sub_mem _ (forget_root zero_le_one (cube_rooted B k))
      (tile_valid (forget_root le_rfl (cube_rooted B k)))
  induction p with
  | zero =>
    rw [W]
    exact prepend_root (H 0)
  | succ p ih =>
    rw [W]
    exact prepend_root (AddSubgroup.sub_mem _ (H (p+1)) (side_valid (forget_root le_rfl ih)))

private theorem of_words_coeff {X : Type} {P : List X → Prop} {z : Raw X}
    (hz : z ∈ words P) {v : List X} (hv : coeff v z ≠ 0) : P v := by
  by_contra hn
  apply hv
  change coeff v z ∈ (⊥ : AddSubgroup ℤ)
  apply map_words _ hz
  intro w hw
  have hnw : w ≠ v := fun e => hn (e ▸ hw)
  rw [coeff_word, ite_eq_right hnw]
  exact AddSubgroup.zero_mem _

theorem Q_support (B p : ℕ) (v : List (Addr p)) (hv : coeff v (Q B p) ≠ 0) :
    v.length = p+1 ∧ v.head? = some 0 ∧ ∀ a ∈ v, Legal B a ∧ a.1 ≤ 0 :=
  of_words_coeff (cube_rooted B p) hv

theorem Q_bool {p B : ℕ} (v : List (Addr p)) (h : coeff v (Q B p) ≠ 0) :
    ∀ a ∈ v, a.1 = 0 ∧ ∀ i, a.2 i ≤ 1 := by
  intro a ha
  obtain ⟨hlegal,htag⟩ := (Q_support B p v h).2.2 a ha
  have hzero := Nat.eq_zero_of_le_zero htag
  exact ⟨hzero,fun i => by simpa only [hzero,pow_zero] using hlegal i⟩

theorem W_support (B p : ℕ) (v : List (Addr p)) (hv : coeff v (W B p) ≠ 0) :
    v.length = p+2 ∧ v.head? = some 0 ∧ ∀ z ∈ v, Legal B z ∧ z.1 ≤ 1 :=
  of_words_coeff (prism_rooted B p) hv

end HTRange.S
