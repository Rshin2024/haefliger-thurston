import FourierEdgeLocal
/-!
# Supported factorization on the actual torus with a prescribed small loss of exterior
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Summation
open scoped commutatorElement
variable {J : ℕ} {P : Rapid.Estimate (Space ι) 1 J}
  {a : Block ι} {f : Rapid.Diff (Space ι)} {L : Word (Lifts ι)} {K : ℕ→ℝ}


lemma combine {M : ℕ} {w : List (Block ι)}
    (h : ∀ a∈w, ∃ v : Word (Lifts ι), v.length≤M ∧ val v=read a ∧ accepts K B δ V v) :
    ∃ v : Word (Lifts ι), v.length≤w.length*M ∧ val v=(w.map read).prod ∧ accepts K B δ V v := by
  induction w with
  | nil => exact ⟨[],by simp,rfl,by simp [accepts]⟩
  | cons a w ih =>
    obtain ⟨u,hu,eu,c⟩ := h a List.mem_cons_self
    obtain ⟨v,hv,ev,b⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨u++v,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm _ M]
      exact Nat.add_le_add hu hv
    · rw [val_append,eu,ev];rfl
    · intro x hx
      exact (List.mem_append.mp hx).elim (c _) (b _)

variable [Nonempty ι]

theorem factor (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ), (∀ r, 0<K r) ∧ NN B ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ g : Lifts ι, Fixed E g → Bound (δ^18) A g →
      ∃ v : Word (Lifts ι), v.length≤M ∧ val v=g ∧ accepts K B δ V v := by
  obtain ⟨J,⟨P⟩⟩ := Factor.Concrete.euclidean_estimate ι
  obtain ⟨ρ,u⟩ := choose_radius P.outer he
  obtain ⟨m,B,hb,f⟩ := fragments u.pos u.small ι ha
  refine ⟨m*J,P.cut,result P u.pos B,fun r => (P.positive.2.2 r).1,result_nn _ _ hb,?_⟩
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ≤P.star := by simpa using paid 1 P.positive.2.1
  filter_upwards [positive,unit,hp,paid (input ι u.pos B P.s) P.positive.1,
    small_power.eventually f] with δ hd hu hs hx t
  intro E V v g ge h
  obtain ⟨w,hw,rfl,a⟩ := t E g ge h
  obtain ⟨l,hl,q,b⟩ := combine (fun x e => (a x e).word hb u v hd hu hs hx)
  exact ⟨l,hl.trans (Nat.mul_le_mul_right _ hw),q,b⟩


end HaefligerThurston.Fourier.Edge
