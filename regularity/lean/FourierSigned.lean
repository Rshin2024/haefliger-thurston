import FourierWordGraphs
/-!
# Fully labelled signed output from raw input terms

For both the differential and the primitive the same theorem gives the
linear signed count, coherent witnesses at the active clock, and an
explicit word in the nominated raw maps and generated flows for every
vertex. The label predicates and all exact symmetries are retained.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix.Graded Wall Wall.Tuples Wall.Pool Wall.Tuples.Cluster
open HaefligerThurston.Refinement.Tuples
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G) (raw : Set G)
    {h : I → ℕ} {k j m r p l M : ℕ}
    {B : Labels h p} {Y : Matrix (shape (F ι H n)) h} {u : Y.Filler}

def RawItem (B : Labels h p) (k l : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (i : I) (w : List G), B.ok k i ∧ w.length ≤ 2^k+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, g ∈ raw) ∧ (∀ g ∈ w, ∀ j ∈ w, s.ActualPair π k g j) ∧
    z = Finsupp.single i (simplex w)

def Resolved (B : Labels h p) (k l : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (i : I) (w : List G), B.ok k i ∧ w.length ≤ 2^k+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, s.Word π raw k g) ∧ (∀ g ∈ w, ∀ j ∈ w, s.Coherent π (k+1) g j) ∧
    z = Finsupp.single i (simplex w)

lemma raw_item (M : ℕ) {z : I →₀ Normal G} (a : s.RawItem π raw B k l z) :
    items (poly M) (s.actualWords π raw) B k l z := by
  obtain ⟨e,i,w,hb,hw,hp,hr,hg,rfl⟩ := a
  refine ⟨⟨i,simplex w,hb,⟨{g | g ∈ w},w.length-1,?_,?_,w,by omega,fun _ h => h,rfl⟩,rfl⟩,e⟩
  · exact ⟨hg,fun g h => s.recorded_raw π raw k (hr g h)⟩
  · change w.length-1 ≤ 2^k
    omega

lemma resolve (e : s.Live (k+1)) {z : I →₀ Normal G}
    (a : items (poly M) (s.actualWords π raw) B k l z) : s.Resolved π raw B k l z := by
  obtain ⟨⟨i,b,hi,⟨S,j,⟨hS,hW⟩,hj,w,hw,hg,rfl⟩,rfl⟩,hy⟩ := a
  change j ≤ 2^k at hj
  exact ⟨hy,i,w,hi,by omega,by omega,
    fun g u => hW g (hg g u) (s.live_mono (Nat.le_succ _) e),
    fun g u v q => s.coherent_good π e hS g (hg g u) v (hg v q),rfl⟩

theorem signed_transfer
    (d : (s.formal.pool (poly M)).rows B Y.row r)
    (f : (s.formal.pool (poly M)).fast B Y u j)
    (e : l < p) {z : I →₀ Normal G} (g : Terms (s.RawItem π raw B k l) m z)
    (clock : s.Live (max (k+rowCost r p+3) (k+fillCost r j p)+1)) :
    Terms (s.Resolved π raw B (k+rowCost r p+3) (l-1))
      (m * allowance M (k+rowCost r p+3)) ((transfer (π.evaluate s.t) Y).d z) ∧
    Terms (s.Resolved π raw B (k+fillCost r j p) (l+1))
      (m * allowance M (k+fillCost r j p))
      ((transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u).value l z) := by
  have i := g.relax (fun _ => s.raw_item π raw M)
  obtain ⟨a,b⟩ := Wall.Tuples.linear_transfer (ω:=π.evaluate s.t) (σ:=π.sectionAt H n s.t)
    (s.flow_word_graph π raw) (s.log_word_graph π raw) d f e i
  exact ⟨a.relax (fun _ => s.resolve π raw (s.live_mono (Nat.succ_le_succ (le_max_left _ _)) clock)),
    b.relax (fun _ => s.resolve π raw (s.live_mono (Nat.succ_le_succ (le_max_right _ _)) clock))⟩

end HaefligerThurston.Fourier.Schedule
