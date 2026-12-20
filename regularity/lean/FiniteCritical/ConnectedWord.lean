import FiniteCritical.FiniteWord
import FiniteCritical.CalculusCompressWord
import FiniteCritical.ComponentActors
import FiniteCritical.JetDistance

/-!
# Compact isotopies of the fixed entries

Smoothness and compact support by themselves do not certify membership
in the identity component. Replace each fixed map by its commutator
with one common displacer, and then put the supports inside the requested
ball. No hypothesis on the components of the original actors is needed.
-/

noncomputable section
namespace Critical

open Equiv Metric Component
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {R S : ℝ} {A B : Perm E}

lemma Actor.mul (h : Actor R A) (k : Actor R B) : Actor R (A*B) :=
  ⟨h.supp.mul k.supp,h.regular.comp k.regular,k.back.comp h.back⟩

lemma Actor.comm (h : Actor R A) (k : Actor R B) : Actor R ⁅A,B⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul k).mul h.inv).mul k.inv

omit [NormedSpace ℝ E] in
lemma displace_brackets {ι : Type*} (is : List ι) (a b : ι → Perm E) (T : Perm E)
    (hd : Disjoint (T '' closedBall (0:E) R) (closedBall (0:E) R))
    (ha : ∀ i, Shift.Supported (closedBall (0:E) R) (a i))
    (hb : ∀ i, Shift.Supported (closedBall (0:E) R) (b i)) :
    Word.word is (fun i => ⁅a i,T⁆) b = Word.word is a b := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [Word.word_cons,Word.word_cons,ih]
    congr 1
    exact (Word.displaced _ _ _ (Word.displacer_commute hd (ha i) (hb i))).symm

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- A single prescribed number of ordered brackets works on a chart,
with smooth first entries, finite-order second entries and common support.
Both are endpoints of compact isotopies. -/
def IndexedLocal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) (S : ℝ) : Prop :=
  ∃ (m : ℕ) (g : Fin m → Perm E) (c C : ℝ), 0 < c ∧ 0 < C ∧
    (∀ i, Actor S (g i) ∧ g i ∈ component E r) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ f : Perm E, Small r 1 ε f →
      ∃ b : Fin m → Perm E, (∀ i, Small r S (C*ε) (b i) ∧ b i ∈ component E r) ∧
        f = Word.word (List.finRange m) g b

theorem FixedLocal.indexed (h : FixedLocal E r) (hr : 1 ≤ r) (hS : 1 < S) :
    IndexedLocal E r S := by
  obtain ⟨R,C,d,F,hR,hC,hd,hF,factor⟩ := h
  obtain ⟨T,hT,mt,hdisj⟩ :=
    exists_displacer_component (E:=E) r hr R (zero_le_one.trans hR)
  let g (i : Fin F.length) := ⁅F.get i,T⁆
  have large : R ≤ 3 * R + 2 := by linarith
  have hfg (i : Fin F.length) : Actor R (F.get i) := hF _ (F.get_mem i)
  have hg (i : Fin F.length) : Actor (3*R+2) (g i) :=
    ((hfg i).mono large).comm hT
  have mg (i : Fin F.length) : g i ∈ component E r := comm_mem_actor (hfg i) mt
  obtain ⟨P,K,hK,hP,fix,move,bound⟩ := Calculus.compression E r (3*R+2) hS
  have kp := zero_lt_one.trans_le hK
  have cp := zero_lt_one.trans_le hC
  refine ⟨F.length,fun i => P*g i*P⁻¹,min d (1/(2*(K*C))),K*C,
    lt_min hd (by positivity), mul_pos kp cp,fun i => ⟨move _ (hg i),conj_mem_actor hP (mg i)⟩,?_⟩
  intro ε he hε f hf
  have cap : K*C*ε < 1 := by
    have k := (le_div_iff₀ (by positivity : (0:ℝ)<2*(K*C))).mp (le_min_iff.mp hε).2
    linarith
  have unit : C*ε ≤ 1 := by
    refine (le_mul_of_one_le_left (mul_nonneg cp.le he) hK).trans ?_
    rw [← mul_assoc]
    exact cap.le
  obtain ⟨b,hb,hw⟩ := Word.Fixed.toWord (factor ε he (le_min_iff.mp hε).1 f hf)
  have small (i) : Small r S (K*C*ε) (P*b i*P⁻¹) := by
    rw [mul_assoc]
    exact bound _ unit _ ((hb i).mono large le_rfl)
  refine ⟨fun i => P*b i*P⁻¹,fun i => ⟨small i,small_mem hr (small i) cap⟩,?_⟩
  have eq := displace_brackets (List.finRange F.length) F.get b T hdisj
    (fun i => (hfg i).supp) (fun i => (hb i).supp)
  change f = Word.word (List.finRange F.length) (fun i => P*g i*P⁻¹) (fun i => P*b i*P⁻¹)
  rw [← Calculus.word_image]
  simpa only [g,eq,hw] using (fix f hf.supp).symm

end Critical
