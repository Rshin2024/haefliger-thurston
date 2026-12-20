import RowsAssembly

/-! Replace the infinite trace hypothesis with one finite step on
each allowed principal row and a simultaneous bound. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Shifts
open Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {m : ℕ} {D : Set E} {q : Initial E m}

structure Test (q : Initial E m) (D : Set E) where
  B : Book
  A : Row → Diff E → Prop
  N : Row → Diff E → Prop
  v : ℕ → Word (Diff E)
  initial : InitialRows q v
  entry : ∀ ν, RowIn (N (ν,0)) (v ν)
  bounds : Bounds D A
  step : ∀ ν i (u : Word (Diff E)), u.length = length B m i → val u = 1 →
    RowIn (N (ν,i)) u → Granted B (A (ν,i)) (N (ν,i+1)) u

namespace Test
variable (h : Test q D)
def Accept (ν i : ℕ) (u : Word (Diff E)) :=
  u.length = length h.B m i ∧ val u = 1 ∧ RowIn (h.N (ν,i)) u

abbrev Stage (ν i : ℕ) := {u : Word (Diff E) // h.Accept ν i u}

def start (ν : ℕ) : h.Stage ν 0 :=
  ⟨h.v ν,h.initial.1 _,h.initial.2.1 _,h.entry _⟩

omit [ProperSpace E] in
theorem choose (ν i : ℕ) (x : h.Stage ν i) :
    ∃ y : h.Stage ν (i+1), Route h.B.rules (h.A (ν,i)) (span h.B m i) (time h.B m i)
      x.val y.val := by
  obtain ⟨u,hL,hV,hN⟩ := x
  obtain ⟨M,a,S,d,k,f⟩ := h.step ν i u hL hV hN
  obtain ⟨w,hw,hv,hn,p⟩ := d.stage k f hV
  rw [hL] at hw p
  exact ⟨⟨w,hw,hv,hn⟩,p⟩

def build (ν : ℕ) : ∀ i, h.Stage ν i
  | 0 => h.start ν
  | i+1 => (h.choose ν i (build ν i)).choose

omit [ProperSpace E] in
lemma builds (ν i : ℕ) : Route h.B.rules (h.A (ν,i)) (span h.B m i) (time h.B m i)
    (h.build ν i).val (h.build ν (i+1)).val := (h.choose ν i (h.build ν i)).choose_spec

include h in
theorem written : Nonempty (Rewritten q D) :=
  regular_stages (u:=fun ν i => (h.build ν i).val) h.bounds h.initial h.builds

end Test

def Stages (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (b : ℕ) :=
  ∀ (m : ℕ) (q : Initial E m), Nonempty (Test q (closedBall (0:E) b))

lemma Stages.rewrites {b : ℕ} (h : Stages E b) : Rewrites E b :=
  fun m q => (h m q).some.written

theorem plane_homology (smale : SmaleDisk) {J b : ℕ} (P : Estimate Plane 1 J)
    (h : Stages Plane b) (x : groupHomology (Rep.trivial ℤ PlaneGroup ℤ) 2) : x = 0 :=
  one_ball smale P h.rewrites x

end HaefligerThurston.Rows
