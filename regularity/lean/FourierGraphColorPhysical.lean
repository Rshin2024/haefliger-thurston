import FourierGraphColorUnwrap
/-!
# Compatibility of reparametrized actors with the Euclidean sheet formula
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

variable {a b : ι→ℝ} {ρ : ℝ} {w : (ι→ℤ)→κ} {h : 0<ρ} {e : ρ≤1/4}

variable {D : ℕ→ℝ} {M : Model ι (Fin (m+1))}
    {L : Set (Space ι)} {R : Gauge.Rates}

theorem Wrapped.act {d' : ℝ}
    (x : Wrapped a w d A F) (u : Fin (k+1)→(Fin (m+1)×Fin (n+1)))
    (y : Wrapped a w d' B ((join M F).pull u))
    (b : Actor L R d ε M) (g : Good E d D F)
    (q : Sheet.seam a ρ ⊆ E) (en : Enough d D) (he : d*D 1 ≤ 1/8)
    (hd : d*D 1 ≤ ρ) (hs : ε≤ρ) (lo : d*faceCost D k 1≤1/4)
    (fit : ε+d*faceCost D k 1+ε≤1/4) :
    ∃ r : Point k→Lifts ι,
      Gauge.Realizes ((inclusion (act ι)).send M) (Prod.fst ∘ u) L R d r ∧
      (∀ t, torusGauge (r t) 1 ≤ ε) ∧
      ∀ (t : Point k) (z : Space ι),
      y.perm t (action (r (corner 0)) (x.perm (bary (corner ∘ (Prod.snd ∘ u)) (corner 0)) z)) =
        action (r t) (x.perm (bary (corner ∘ (Prod.snd ∘ u)) t) z) := by
  obtain ⟨r,hr,low⟩ := b.clauses k (Prod.fst ∘ u)
  refine ⟨r,hr,low,fun t z => ?_⟩
  have pr (s) : (torus ι).ρ (r s)=sample M (Prod.fst ∘ u) s :=
    Graph.injective _ (tracks_value hr.tracks _)
  have c := (g.pull en (Prod.snd ∘ u)).sheets q lo
  have f : plots (F.pull (Prod.snd ∘ u)) =
      fun i => plots F i ∘ bary (corner ∘ (Prod.snd ∘ u)) := funext (plots_pull F _)
  have p : plots ((join M F).pull u) =
      fun i s => sample M (Prod.fst ∘ u) s * plots (F.pull (Prod.snd ∘ u)) i s := rfl
  rw [y.spec,x.spec,x.spec,p,Sheet.actor c pr low fit hs,action_inv,f,
    Sheet.face (g.sheets q (he.trans (by norm_num))) he hd]

lemma Wrapped.same {d' : ℝ} (x : Wrapped a w d A F) (y : Wrapped a w d' B H)
    (t : Point n) (z : Space ι)
    (v : normalizeAt (plots F (w (Sheet.index a z))) =
      normalizeAt (plots H (w (Sheet.index a z)))) :
    x.perm t z=y.perm t z := by
  rw [x.spec,y.spec,Sheet.paste,Sheet.paste,Sheet.stitch,Sheet.stitch,Sheet.localLift,Sheet.localLift,v]

lemma Wrapped.same_region {d' : ℝ} (x : Wrapped a w d A F) (y : Wrapped a w d' B H)
    (u : Related E V d D F H) (q : Sheet.seam a ρ ⊆ E) (lo : d*D 1≤1/4)
    (t : Point n) (z : Space ι) (v : project z ∈ V) :
    x.perm t z=y.perm t z := by
  have c := u.left.sheets q lo
  have r := u.right.sheets q lo
  rw [x.spec,y.spec,Sheet.paste,Sheet.paste,Sheet.stitch,Sheet.stitch]
  apply Sheet.lift_eq (c.short _ t) (r.short _ t)
  rw [c.projects,r.projects]
  exact (u.close _).norm _ v t

end Color

end HaefligerThurston.Fourier.Graph
