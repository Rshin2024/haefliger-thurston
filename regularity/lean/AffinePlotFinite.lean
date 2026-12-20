import AffinePlotTight
import AffinePlotOrderedPrism

/-!
# Uniform estimates for finite integral cycles

Each chain is counted with absolute integer multiplicity. One support
radius works for every jet order and every subdivision depth.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Finsupp

variable {X A : Type} [AddCommGroup A] {f : X → A} {P : X → Prop} {a : A} {m n : ℕ}

lemma Built.nsmul (h : Built f P n a) (k : ℕ) : Built f P (k*n) (k • a) := by
  induction k with
  | zero => rw [zero_mul,zero_smul]; exact .zero
  | succ k ih => rw [Nat.succ_mul,succ_nsmul]; exact ih.add h

lemma Built.zsmul (h : Built f P n a) (k : ℤ) : Built f P (k.natAbs*n) (k • a) := by
  cases k with
  | ofNat k => simpa using h.nsmul k
  | negSucc k =>
    rw [Int.negSucc_eq,neg_smul,Int.natAbs_neg,← Nat.cast_succ,Int.natAbs_natCast,natCast_zsmul]
    exact (h.nsmul (k+1)).neg

lemma Built.sum {ι : Type} (s : Finset ι) (v : ι → A) (N : ι → ℕ)
    (h : ∀ i ∈ s, Built f P (N i) (v i)) : Built f P (∑ i ∈ s, N i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p b r k : ℕ} {C δ : ℝ} {σ : Plot E p}

def costChain (v : Chain E p) := ∑ σ ∈ v.support, (v σ).natAbs

lemma chain_built (v : Chain E p) {Q : Plot E p → Prop} (h : ∀ σ ∈ v.support, Q σ) :
    Built atom Q (costChain v) v := by
  have he : ∑ σ ∈ v.support, v σ • atom σ = v := by
    simp only [atom,smul_single,smul_eq_mul,mul_one]
    exact v.sum_single
  have e : Built atom Q (costChain v) (∑ σ ∈ v.support, v σ • atom σ) := by
    apply Built.sum v.support (fun σ => v σ • atom σ) (fun σ => (v σ).natAbs)
    intro σ hσ
    have H := (Built.atom (f:=atom) (h σ hσ)).zsmul (v σ)
    rwa [mul_one] at H
  rwa [he] at e

lemma Built.support {v : Chain E p} {Q : Plot E p → Prop} (h : Built AffinePlot.atom Q n v) :
    ∀ σ ∈ v.support, Q σ := by
  let T := supported ℤ ℤ {σ : Plot E p | Q σ}
  have e : v ∈ T := by
    induction h with
    | zero => exact T.zero_mem
    | atom h => exact single_mem_supported ℤ 1 h
    | neg _ ih => exact T.neg_mem ih
    | add _ _ ih ik => exact T.add_mem ih ik
    | le _ _ ih => exact ih
  exact fun _ hσ => e hσ

lemma chain_support (v : Chain E p) : ∃ b : ℕ, ∀ σ ∈ v.support, Bounded b σ := by
  choose b hb using fun σ : Plot E p => σ.support
  refine ⟨∑ σ ∈ v.support, b σ,?_⟩
  intro σ hσ t x hx
  have e : b σ ≤ ∑ τ ∈ v.support, b τ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hσ
  exact hb σ t x ((Nat.cast_le.mpr e).trans_lt hx)

variable [FiniteDimensional ℝ E]

lemma chain_rate (v : Chain E p) (hb : ∀ σ ∈ v.support, Bounded b σ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Built atom (Ready b r C) (costChain v) v := by
  choose C hC h using fun σ : Plot E p => plot_rate σ r
  refine ⟨∑ σ ∈ v.support, C σ,Finset.sum_nonneg (fun _ _ => hC _),chain_built v ?_⟩
  intro σ hσ
  have e : C σ ≤ ∑ τ ∈ v.support, C τ := Finset.single_le_sum (fun x _ => hC x) hσ
  exact ⟨hb σ hσ,fun t u => (h σ t u).trans (mul_le_mul_of_nonneg_right e dist_nonneg)⟩

omit [FiniteDimensional ℝ E] in
lemma tight_chain {v : Chain E p} (h : Built atom (Ready b r C) n v) (hc : 0 ≤ C) (k : ℕ) :
    Built atom (Tight b r (C * (p * (1/2)^k))) (n * 2^(p*k)) (split p k v) :=
  h.substitute (split p k).toAddMonoidHom (fun _ hσ => tight_one hσ hc k)

lemma Tight.thin (h : Tight b r δ σ) (hr : 1 ≤ r) (hd : δ ≤ 1/4) : Thin σ :=
  fun t u => (gauge_mono _ hr).trans ((h.2 t u).trans hd)

theorem straighten_mesh {v : Chain E (p+1)} (hv : differential p v = 0) (k : ℕ)
    (ht : ∀ σ ∈ (split (p+1) k v).support, Thin σ) :
    ∃ w : Chain E (p+2), differential (p+1) w = straight (p+1) (split (p+1) k v) - v := by
  obtain ⟨a,b⟩ := split_cycle v hv k
  have e := traceStraight_boundary _ ht
  rw [a,map_zero,add_zero] at e
  exact ⟨traceStraight (p+1) (split (p+1) k v) + traceMesh (p+1) k v,
    by rw [map_add,e,b,sub_add_sub_cancel]⟩

end HaefligerThurston.AffinePlot.Stairs
