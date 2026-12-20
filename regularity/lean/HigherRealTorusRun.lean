import HigherRealTorusNet

/-!
# Linking the actual finite torus templates to a general Wall matrix

The exponent is chosen once. The upper precision may be different for
each pass. A readout supplies elementwise controls on the finite lists
and the actor bounds on the matrix rows. The remaining chain equations,
all lower corrections, normalization, and the finite graph are proved.
-/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired Prefix.Phase

variable {ι I G : Type} [Fintype ι] [DecidableEq ι] [Group G]
  {b : Frame ι} {p M k l s n : ℕ}
  {h : I → ℕ} {X : Matrix (shape G) h} {S : Set I}
  {x : Col I G}

lemma bill_le (p M k l : ℕ) :
    bill p M k l p ≤ (2*ratio p 1 k + 1)^p * (1+l+M)^(p+1) := by
  have he : 2*ratio p M k + 1 ≤ (2*ratio p 1 k + 1)*(1+l+M) := by
    let C := 2^(p+2)*k
    calc
      _ = (3+2*C) + M*(2*2^p*C) := by unfold ratio C;ring
      _ ≤ (1+l+M)*(3+2*C) + (1+l+M)*(2*2^p*C) :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by unfold ratio C;ring
  unfold bill
  rw [pow_succ (1+l+M),← mul_assoc,← mul_pow,mul_comm l]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left he _) (by omega)

structure Deck (b : Frame ι) (p : ℕ) where
  stages : TorusJets.Schedule b p
  N : ℕ → ℕ
  large : ∀ i, stages.d 0 < N i
  lists : ∀ i, ((stages.tower (large i))).Filled p

namespace Deck
variable (D : Deck b p)

abbrev tower (s : ℕ) := D.stages.tower (D.large s)

def budget := Finset.univ.sup fun n : Fin p => usage (D.lists (p-(n.val+1))) n.val

lemma usage_le (e : s+(n+1)=p) : usage (D.lists s) n ≤ D.budget := by
  let i : Fin p := ⟨n,by omega⟩
  have h := Finset.le_sup (f:=fun j : Fin p =>
    usage (D.lists (p-(j.val+1))) j.val) (Finset.mem_univ i)
  change usage (D.lists (p-(n+1))) n ≤ D.budget at h
  rwa [show p-(n+1)=s by omega] at h

theorem exists_stages (b : Frame ι) (p : ℕ) (hp : p ≤ Fintype.card ι) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ → ℕ, (∀ i, L < N i) →
      ∃ D : Deck b p, D.stages.d 0 = L ∧ D.N = N := by
  obtain ⟨S,hS⟩ := TorusJets.universal_templates b p hp
  exact ⟨S.d 0,S.pos _, fun N h => ⟨⟨S,N,h,fun i => (hS _ (h i)).some⟩,rfl,rfl⟩⟩

end Deck

structure Run (D : Deck b p) (X : Matrix (shape G) h) (S : Set I) (M : ℕ)
    (V : Set G) where
  input : ℕ → Set G
  mid : ℕ → Set G
  near : ℕ → Set (G × G)
  prep : ℕ → Set (G × G)
  read : ∀ s n, Read (D.tower s) G n
  relax : ∀ s < p, input (s+1) ⊆ input s
  keep : ∀ s < p, near (s+1) ⊆ near s
  hold : ∀ s < p, mid s ⊆ V
  rows : ∀ s < p, ∀ i ∈ S, h i < p →
    Terms (Actor h S i (mid s) (input s) (near (s+1)) (prep s)) M (X.row i)
  tests : ∀ s n, s+(n+1) = p →
    Tests (D.lists s) (read s (n+1)) (read s n)
      (input (s+1)) (mid s) (prep s) (near s)

namespace Run
variable {D : Deck b p} {V : Set G} (P : Run D X S M V)

theorem process : Process X S p M D.budget P.input P.near V := by
  intro s n e
  have hl : s < p := by omega
  exact ⟨⟨e,P.mid s,P.prep s,(P.tests s n e).approx (by omega) (D.usage_le e),
    P.relax s hl,P.keep s hl,P.rows s hl⟩,P.hold s hl⟩

def cost (D : Deck b p) (M l : ℕ) := (2*ratio p 1 D.budget + 1)^p * (1+l+M)^(p+1)

theorem preliminary (a : Terms (Lower h S p p (P.input p)) l x)
    (e : classes (X.d x) = 0) :
    ∃ (w z : Col I G) (A : Finset (G × G)),
      Terms (Centered h S (p+1) p V) (cost D M l) w ∧
      Terms ((graph A).couple S h p) (cost D M l) z ∧
      classes (x - X.d w) = classes z ∧ classes (X.d z) = 0 ∧
      A.card ≤ (p+1)*cost D M l ∧ (A : Set (G × G)) ⊆ P.near 0 := by
  obtain ⟨w,z,A,hw,hz,eq,cy,ha,he⟩ := P.process.for_paired a e
  have hc : bill p M D.budget l p ≤ cost D M l := bill_le ..
  exact ⟨w,z,A,hw.enlarge hc,hz.enlarge hc,eq,cy,ha.trans (Nat.mul_le_mul_left _ hc),he⟩

end Run
end HaefligerThurston.Prelim
