import FourierPassRun
/-!
# Selecting true lifts for final preliminary letters and graph pairs
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Paired
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {α : Bootstrap.Parameters}
  {Q₀ : Round.Plan ι α}
  {seed : Bootstrap.Seed α (Round.Frame ι)} {st : Bootstrap.Stage (Round.Frame ι)}
  {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}

namespace Route
variable (u : Route S Q₀.precision) (seed : Bootstrap.Seed α (Round.Frame ι))
    (m : ℕ) (st : Bootstrap.Stage (Round.Frame ι))

def last := u.inputs (now seed m) α.r₀ (allowance st) 0
def letters := Mix.pick '' u.last seed m st

variable {u seed m st} {a : Actual ι}

lemma project (e : a∈u.last seed m st) : (torus ι).ρ (Mix.pick a)=a := e.1

lemma small (e : a∈u.last seed m st) :
    torusGauge (Mix.pick a) 1 ≤ now seed m^4 := by
  have v := e.2.1
  rw [u.first] at v
  exact v

lemma close (h : u.Clock (now seed m)) (e : a∈u.last seed m st) :
    Near ((now seed m)^2) (action (Mix.pick a)) id :=
  fun x => ((Tame.size _ 1 x).value).trans ((small e).trans
    (pow_le_pow_of_le_one h.pos.le (Row.simple h.small) (by norm_num : 2≤4)))

lemma high (e : a∈u.last seed m st) (hr : α.r₀ ≤ r) :
    torusGauge (Mix.pick a) r ≤ (u.prices 0).val (now seed m) (allowance st) r :=
  e.2.2 r hr

lemma used (e : a∈u.last seed m st) :
    Mix.pick a∈Round.Plan.alphabet st.payload (u.letters seed m st) :=
  Or.inl (Or.inr ⟨_,e,rfl⟩)

lemma members {A : Finset (Actual ι × Actual ι)}
    (h : ↑A ⊆ u.near (now seed m) α.r₀ (allowance st) 0)
    (e : a∈(Prelim.graph A).points) : a=1 ∨ a∈u.last seed m st := by
  let _ : DecidableEq (Actual ι) := Classical.typeDecidableEq _
  rcases Finset.mem_insert.mp e with rfl|g
  · exact Or.inl rfl
  right
  rcases Finset.mem_union.mp g with e|e
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp e
    exact (h hx).1
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp e
    exact (h hx).2.1

theorem presented {A : Finset (Actual ι × Actual ι)} (c : u.Clock (now seed m))
    (h : ↑A ⊆ u.near (now seed m) α.r₀ (allowance st) 0) :
    Round.Presented (Round.Plan.alphabet st.payload (u.letters seed m st)) (Prelim.graph A)
      (Tower.scale (seed.view st) m^2) (Tower.scale (seed.view st) m^Q₀.precision) := by
  constructor
  · intro a e
    exact (members h e).imp_right (fun hx => ⟨_,used hx,project hx⟩)
  · intro a e
    rcases members h e with rfl|w
    · intro x;rw [Mix.pick_one,action_one,sub_self,norm_zero];positivity
    · exact close c w
  · intro a b e
    have v := (h (show (a,b) ∈ (↑A:Set _) from e)).2.2
    rw [u.first] at v;exact v

end Route

end HaefligerThurston.Fourier.Tower.Pass
