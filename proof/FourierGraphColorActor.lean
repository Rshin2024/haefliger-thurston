import FourierGraphColorFaces
/-!
# The simultaneous diagonal action on the colors and its displacement cost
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

variable {L : Set (Space ι)} {R : Gauge.Rates}

structure Actor (L : Set (Space ι)) (R : Gauge.Rates) (d ε : ℝ)
    (M : Model ι (Fin (m+1))) : Prop where
  clauses : ∀ k (u : Fin (k+1)→Fin (m+1)), ∃ g : Point k→Lifts ι,
    Gauge.Realizes ((inclusion (act ι)).send M) u L R d g ∧
    ∀ t, torusGauge (g t) 1 ≤ ε

def Coefficient (L : Set (Space ι)) (R : Gauge.Rates) (d ε : ℝ)
    (m : ℕ) (t : Diagram.Chains (act ι)) :=
  ∃ M : Model ι (Fin (m+1)), Actor L R d ε M ∧
    t=Diagram.draw ((inclusion (act ι)).send M) (simplex (Graph.whole m))

def Moves (E V : Set (Ω ι)) (ε : ℝ) :=
  ∀ x∈V, ∀ a : Actual ι, Close a ε → (a⁻¹).val x ∈ E

lemma collar_move {J : Type} (U : Set J) (i : J→ι) (c : J→ℝ) (r : ℝ) (ε : ℝ) :
    Moves (⋃ j∈U, collarAt (i j) (c j) (r+ε)) (⋃ j∈U, collarAt (i j) (c j) r) ε := by
  intro x hx g hg
  obtain ⟨j,hj,e⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨j,hj,move_collar hg e⟩

def join (M : Model ι X) (F : Palette ι κ Y) : Palette ι κ (X×Y) where
  vertex z i := M.vertex z.1 * F.vertex z.2 i
  value t i := M.value (t.map Prod.fst) * F.value (t.map Prod.snd) i
  valid z := by
    funext i
    rw [Diagram.Bary.map_point,Diagram.Bary.map_point,M.valid,F.valid];rfl

def rate (ι : Type) [Fintype ι] (R : Gauge.Rates) (A : ℕ→ℝ) (k : ℕ) :=
  actionCost ι R (faceCost A k) k

variable {M : Model ι (Fin (m+1))} {u : Fin (k+1)→(Fin (m+1)×Fin (n+1))}

lemma Actor.feasible (g : Actor L R d ε M) (v : Fin (k+1)→Fin (m+1))
    (t : Point k) : Close (sample M v t) ε := by
  obtain ⟨w,h,e⟩ := g.clauses k v
  refine ⟨w t,?_,e t⟩
  apply injective
  exact tracks_value h.tracks _

lemma Actor.transport (a : Actor L R d ε M) (e : Moves E V ε)
    (v : Fin (k+1)→Fin (m+1)) {P Q : Point k→Actual ι} (h : Same E P Q) :
    Same V (fun t => sample M v t * P t) (fun t => sample M v t * Q t) :=
  h.action _ (fun x hx t => e x hx _ (a.feasible _ t))

theorem Good.join [DecidableEq ι] (e : Enough d A) (v : Moves E V ε)
    (g : Actor L R d ε M) (h : Good E d A F)
    (u : Fin (k+1)→(Fin (m+1)×Fin (n+1))) :
    Good V d (rate ι R A k) ((Color.join M F).pull u) := by
  have f := h.pull e (Prod.snd ∘ u)
  obtain ⟨w,a,_⟩ := g.clauses k (Prod.fst ∘ u)
  have b (t) : (torus ι).ρ (w t)=sample M (Prod.fst ∘ u) t :=
    injective _ (tracks_value a.tracks _)
  exact ⟨fun i => act_color a b (f.small i) (face_nn e.nn k) e.pos e.small,
    fun i j => g.transport v _ (f.same i j)⟩

theorem Related.join [DecidableEq ι] {E' V' : Set (Ω ι)}
    (e : Enough d A) (v : Moves E E' ε) (v' : Moves V V' ε)
    (g : Actor L R d ε M) (h : Related E V d A F H)
    (u : Fin (k+1)→(Fin (m+1)×Fin (n+1))) :
    Related E' V' d (rate ι R A k)
      ((Color.join M F).pull u) ((Color.join M H).pull u) :=
  ⟨h.left.join e v g u,h.right.join e v g u,
    fun i => g.transport v' (Prod.fst ∘ u) ((h.pull e (Prod.snd ∘ u)).close i)⟩

end Color

end HaefligerThurston.Fourier.Graph
