import FourierGraphColorActor
/-!
# The genuine chain action, with unchanged support and per-shuffle bounds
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

variable {L : Set (Space ι)} {R : Gauge.Rates} {M : Model ι (Fin (m+1))}

def draw (M : Model ι (Fin (m+1))) :=
  Diagram.draw ((inclusion (act ι)).send M) (simplex (Graph.whole m))

def shuffle (m n : ℕ) := pair (simplex (Graph.whole m)) (simplex (Graph.whole n))

lemma pushed (M : Model ι (Fin (m+1))) (F : Palette ι κ (Fin (n+1))) :
    (Diagram.diagonal (act ι) κ).left.act (draw M) (realize F) =
      Diagram.trace ((inclusion (base ι κ)).send (join M F)) (shuffle m n) := by
  rw [draw,realize,Diagram.Morph.act_trace]
  have e : (((Diagram.diagonal (act ι) κ).send ((inclusion (act ι)).send M)).join
        ((inclusion (base ι κ)).send F)) = (inclusion (base ι κ)).send (join M F) := by
    apply Diagram.Family.ext
    · rfl
    · funext t i
      exact (map_mul (act ι) _ _).symm
  rw [e];rfl

lemma both (M : Model ι (Fin (m+1))) (F H : Palette ι κ (Fin (n+1))) :
    (Diagram.diagonal (act ι) κ).left.act (draw M) (difference F H) =
      mark (base ι κ) (join M F) (join M H) (shuffle m n) := by
  rw [difference_eq,map_sub,pushed,pushed];rfl

lemma shuffles (m n : ℕ) :
    Terms (atom Set.univ (m+n)) (2^(m+n)) (shuffle m n) := by
  have he := pair_count (S:=Set.univ) (T:=Set.univ)
    (Graph.whole m) (Graph.whole n) m n List.length_ofFn List.length_ofFn
    (fun _ _ => trivial) (fun _ _ => trivial)
  exact (he.enlarge (Nat.choose_le_two_pow _ _)).relax
    (fun _ ⟨w,h,_,e⟩ => ⟨w,h,fun _ _ => trivial,e⟩)

variable [DecidableEq ι] {c : Diagram.Chains (act ι)}

theorem Single.act (b : Coefficient L R d ε m c) (e : Enough d A) (q : Moves E V ε)
    (h : Single E d A n z) :
    Terms (Single V d (rate ι R A (m+n)) (m+n)) (2^(m+n))
      ((Diagram.diagonal (act ι) κ).left.act c z) := by
  obtain ⟨F,y,rfl⟩ := h
  obtain ⟨M,v,rfl⟩ := b
  rw [show Diagram.draw _ _ = draw M from rfl,pushed]
  apply (shuffles _ _).change
  rintro _ ⟨w,k,_,rfl⟩
  obtain ⟨u,rfl⟩ := Gauge.list_of_length k
  exact ⟨_,y.join e q v u,(realize_pull u).symm⟩

theorem Marked.act {E' V' : Set (Ω ι)}
    (b : Coefficient L R d ε m c) (e : Enough d A) (q : Moves E E' ε) (r : Moves V V' ε)
    (h : Marked E V d A n z) :
    Terms (Marked E' V' d (rate ι R A (m+n)) (m+n)) (2^(m+n))
      ((Diagram.diagonal (act ι) κ).left.act c z) := by
  obtain ⟨F,H,y,rfl⟩ := h
  obtain ⟨M,v,rfl⟩ := b
  rw [show Diagram.draw _ _ = draw M from rfl,both]
  apply (shuffles _ _).change
  rintro _ ⟨w,k,_,rfl⟩
  obtain ⟨u,rfl⟩ := Gauge.list_of_length k
  refine ⟨_,_,y.join e q r v u,?_⟩
  rw [difference_eq,realize_pull,realize_pull]
  rfl

end Color

end HaefligerThurston.Fourier.Graph
