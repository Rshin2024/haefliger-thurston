import PathsPropagation
import AssemblyFlag

/-!
# The compatible flag plan on the original incidence graph

The object set needs no preexisting order. We use the simultaneous
preorder of decreasing degree and increasing available subspace.
A single schedule of steps suffices for every old face.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Assembly.Prism Assembly.Frame

variable {I U J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {n : ℕ}
  {E : Alphabet L K} {X : Matrix L h}

structure Levels (I : Type) where
  stage : I → ℕ
  rho : ℕ → ℕ
  pos : ∀ i, 0 < rho i
  grows : Monotone rho
  width : ℕ

namespace Levels

variable (s : Levels I) (V : I → Set U)

def low (n : ℕ) (i : I) := s.rho (s.stage i - s.width*n)
def high (n : ℕ) (i : I) := s.rho (s.stage i + s.width*n)
def steps (n : ℕ) (i : I) := s.rho (s.stage i + 2*(s.width*n))
def cap (n : ℕ) (i : I) := s.rho (s.stage i + 3*(s.width*n))

@[instance_reducible] def order (h : I → ℕ) (V : I → Set U) : Preorder I where
  le i j := h j ≤ h i ∧ V i ⊆ V j
  le_refl _ := ⟨le_rfl,Set.Subset.rfl⟩
  le_trans _ _ _ x y := ⟨y.1.trans x.1,x.2.trans y.2⟩

def flag (h : I → ℕ) (n : ℕ) : @Flag I U (order h V) := by
  let _ := order h V
  exact { V := V
          nested := fun _ _ u => u.2
          level := fun i => s.rho (s.stage i)
          steps := s.steps n }

def plan (h : I → ℕ) (n : ℕ) : Plan I (Vertex I U) :=
  let _ := order h V
  (s.flag V h n).plan

lemma center (h : I → ℕ) (n : ℕ) (i : I) :
    ((s.plan V h n).center i []).owner = i := rfl

structure Fit (X : Matrix L h) : Prop where
  near : Nearby X s.stage s.width
  chosen : ∀ i, (V i).Nonempty
  nested : ∀ i j, j ∈ (X.row i).support → V i ⊆ V j

variable {s V} {p : Key I K}

lemma ready (f : s.Fit V X) (t : E.Trace X p) (a : h p.1 ≤ n) :
    let _ := order h V
    (s.flag V h n).Ready (vertices p) (s.low n p.1) (s.high n p.1) := by
  let _ := order h V
  refine ⟨by exact_mod_cast s.pos _,?_,fun i _ => f.chosen i,?_,?_⟩
  · refine t.along (fun x y => le_trans x y) ?_
    exact fun i j e => ⟨(low_iff.mp (X.small i) j e).le,f.nested _ _ e⟩
  · intro i hi
    have b := t.nearby f.near a i hi
    unfold Near at b
    change (↑(s.low _ _) : ℝ) ≤ ↑(s.rho (s.stage i)) ∧ (↑(s.rho (s.stage i)) : ℝ) ≤ ↑(s.high _ _)
    norm_cast
    exact ⟨s.grows (by omega),s.grows b.2⟩
  · intro i hi
    have b := t.nearby f.near a i hi
    unfold Near at b
    change (↑(s.high _ _) : ℝ) ≤ ↑(s.steps n i)
    exact_mod_cast (s.grows (show s.stage p.1+s.width*n ≤ s.stage i+2*(s.width*n) by omega))

lemma steps_le (f : s.Fit V X) (t : E.Trace X p) (a : h p.1 ≤ n) :
    ∀ i ∈ vertices p, s.steps n i ≤ s.cap n p.1 := by
  intro i hi
  have b := t.nearby f.near a i hi
  unfold Near at b
  exact s.grows (by omega)

lemma mounted (E : Alphabet L K) (f : s.Fit V X) (n : ℕ) :
    E.Mounted X Vertex.owner (s.plan V h n) n := by
  let _ := order h V
  intro p t a ts sub ys e
  have r := (ready f t a).sublist sub
  have b := Flag.compatible (F:=s.flag V h n) e r
  exact ⟨fun y hy => (b.same _ hy).left.owner,b.pairs.imp fun u => u.owner.1⟩

theorem filling (E : Alphabet L K) (W : Left L M) {keep : I → Prop}
    (v : Visible X keep) (f : s.Fit V X) {u : ℕ → I →₀ M} {i : I} (hi : h i = 0) {z : M}
    (a : Filling s.stage (W.totalGrade h n) (W.run X) u (Finsupp.single i z)) :
    Filling (source (s.stage ∘ Vertex.owner)) (W.totalGrade E.wt n)
      (E.boundary W (keep ∘ Vertex.owner))
      (fun k => E.resolve W X Vertex.owner keep (s.plan V h n) (u (k+s.width*n)))
      (root K ((s.plan V h n).center i []) z) :=
  E.resolved_root_filling W v (mounted E f n) f.near hi (s.center V h n i) a

lemma compatible (f : s.Fit V X) (t : E.Trace X p) (a : h p.1 ≤ n)
    {ys : List (Vertex I U)} (e : (s.plan V h n).Occurs (vertices p) ys) :
    let _ := order h V
    Ordered ((s.flag V h n).Compatible (vertices p) (s.low n p.1) (s.high n p.1)
      ((vertices p).length:ℝ)) ys := by
  let _ := order h V
  exact Flag.compatible e (ready f t a)

lemma polynomial (f : s.Fit V X) (t : E.Trace X p) (a : h p.1 ≤ n) :
    ListBound ((s.plan V h n).Occurs (vertices p))
      (((vertices p).length*(1+(s.cap n p.1+2)*(vertices p).length))^(vertices p).length)
      ((s.plan V h n).lift (Tuples.word (vertices p))) := by
  let _ := order h V
  exact Flag.width (ready f t a) _ (steps_le f t a)

end Levels
end HaefligerThurston.Paths
