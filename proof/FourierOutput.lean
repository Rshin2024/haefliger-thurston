import FourierInitial
/-!
# Reading actual Fourier witnesses on every signed output term

The unexpanded counts and label predicates are unchanged. For each
ordered vertex pair the projected logarithms form a single coherent
formal tuple, and every vertex carries its unique short actual lift.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix.Graded Wall Wall.Tuples Wall.Pool Wall.Tuples.Cluster
open HaefligerThurston.Refinement.Tuples
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    {h : I → ℕ} {k j m r p l M : ℕ}
    {B : Labels h p} {Y : Matrix (shape (F ι H n)) h} {u : Y.Filler}

def Certified (B : Labels h p) (k l : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (i : I) (w : List G), B.ok k i ∧ w.length ≤ 2^k+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, ∀ j ∈ w, s.Coherent π (k+1) g j) ∧ z = Finsupp.single i (simplex w)

lemma certify (e : s.Live (k+1)) {z : I →₀ Normal G} (a : items (poly M) (s.actual π) B k l z) :
    s.Certified π B k l z := by
  obtain ⟨⟨i,b,hi,⟨S,j,hS,hj,w,hw,hg,rfl⟩,rfl⟩,hy⟩ := a
  change j ≤ 2^k at hj
  exact ⟨hy,i,w,hi,by omega,by omega,
    fun g u v q => s.coherent_good π e hS g (hg g u) v (hg v q),rfl⟩

theorem certified_transfer
    (d : (s.formal.pool (poly M)).rows B Y.row r)
    (f : (s.formal.pool (poly M)).fast B Y u j)
    (e : l < p) {z : I →₀ Normal G} (g : Terms (items (poly M) (s.actual π) B k l) m z)
    (clock : s.Live (max (k+rowCost r p+3) (k+fillCost r j p)+1)) :
    Terms (s.Certified π B (k+rowCost r p+3) (l-1))
      (m * allowance M (k+rowCost r p+3)) ((transfer (π.evaluate s.t) Y).d z) ∧
    Terms (s.Certified π B (k+fillCost r j p) (l+1))
      (m * allowance M (k+fillCost r j p))
      ((transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u).value l z) := by
  obtain ⟨a,b⟩ := s.linear_transfer π d f e g
  exact ⟨a.relax (fun _ => s.certify π (s.live_mono (Nat.succ_le_succ (le_max_left _ _)) clock)),
    b.relax (fun _ => s.certify π (s.live_mono (Nat.succ_le_succ (le_max_right _ _)) clock))⟩

end HaefligerThurston.Fourier.Schedule
