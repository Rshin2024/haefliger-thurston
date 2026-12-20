import PathsActor

/-!
# Lifted Euclidean filling with controlled geometry on every term

The labels store their own continuous linear maps. Each term has
a witness in an old descending path which controls all level, flag,
and visibility claims on the term at once.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Finsupp Assembly.Prism Assembly.Frame Spectrum

variable {I K M A B : Type} [AddCommGroup M] [Ring A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {n : ℕ}
  {E : Alphabet L K} {X : Matrix L h} {s : Levels I} {V : I → Space B} {keep : I → Prop}

structure Setup (s : Levels I) (X : Matrix L h) (V : I → Space B) (keep : I → Prop) : Prop where
  visible : Visible X keep
  nearby : Nearby X s.stage s.width
  available : ∀ i, V i ≠ ⊥
  nested : ∀ i j, j ∈ (X.row i).support → V i ≤ V j

lemma Setup.fit (f : Setup s X V keep) : s.Fit (lowers V) X :=
  ⟨f.nearby,fun i => ⟨V i,le_refl (V i)⟩,fun i j h => lowers_mono (f.nested i j h)⟩

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M)

def liftAt (X : Matrix L h) (s : Levels I) (V : I → Space B) (keep : I → Prop)
    (n : ℕ) (u : ℕ → I →₀ M) (k : ℕ) : Chain (Chart I B) K M :=
  E.resolve W X Vertex.owner keep (s.plan (lowers V) h n) (u (k+s.width*n))

def base (s : Levels I) (V : I → Space B) (h : I → ℕ) (n : ℕ) (i : I) : Chart I B :=
  (s.plan (lowers V) h n).center i []

theorem lift_filling (f : Setup s X V keep) {u : ℕ → I →₀ M} {i : I} (hi : h i = 0) {z : M}
    (a : Filling s.stage (W.totalGrade h n) (W.run X) u (single i z)) :
    Filling (source (s.stage ∘ Vertex.owner)) (W.totalGrade E.wt n)
      (E.boundary W (keep ∘ Vertex.owner)) (E.liftAt W X s V keep n u)
      (root K (base s V h n i) z) :=
  Levels.filling E W f.visible f.fit hi a

theorem lift_geometry (f : Setup s X V keep) {u : ℕ → I →₀ M} {z : I →₀ M}
    (a : Filling s.stage (W.totalGrade h n) (W.run X) u z) (k : ℕ)
    {q : Key (Chart I B) K} (eq : q ∈ (E.liftAt W X s V keep n u k).support) :
    Safe (keep ∘ Vertex.owner) (vertices q) ∧ keep (last q).owner ∧
    ∃ p, p.1 ∈ (u (k+s.width*n)).support ∧ E.Trace X p ∧ h p.1 ≤ n ∧
      q.2.length = p.2.length ∧ p.2.length ≤ n ∧
      (∀ j ∈ vertices q, Near (s.width*n) (s.stage p.1) (s.stage j.owner)) ∧
      Ordered (EdgeData V (vertices p) (s.low n p.1) (s.high n p.1)) (vertices q) := by
  let _ := Levels.order h (lowers V)
  obtain ⟨r,t,p,hp,tr,b,g,w⟩ := E.resolve_trace W f.visible (Levels.mounted E f.fit n)
    (a.degree (k+s.width*n)) q eq
  refine ⟨r,t,p,hp,tr,b,?_,E.length_le_wt p |>.trans (tr.wt.le.trans b),
    fun j hj => tr.nearby f.nearby b _ (w.inside _ hj),?_⟩
  · have l := g.length;simpa [vertices] using l
  · exact evaluated (F:=s.flag (lowers V) h n) rfl (Levels.ready f.fit tr b) g

lemma base_frame [FiniteDimensional ℝ B] (s : Levels I) (V : I → Space B) (h : I → ℕ)
    (n : ℕ) (i : I) :
    (frame (base s V h n i)).toContinuousLinearMap =
      1 + (Real.exp (-(s.rho (s.stage i):ℝ))-1) • (V i).starProjection := by
  let _ := Levels.order h (lowers V)
  let x := base s V h n i
  have e : Produced V [i] x :=
    produced_base (F:=s.flag (lowers V) h n) rfl (List.mem_singleton.mpr rfl)
  have b : Realized x := ⟨_,by simp,e.logarithm⟩
  have d : (fun U => Real.exp (-x.log U)) =
      (1 : Space B → ℝ) + (Real.exp (-(s.rho (s.stage i):ℝ))-1) • chi (V i) := by
    classical
    ext U
    change Real.exp (-(if U ∈ lowers V i then ↑(s.rho (s.stage i)) else 0)) = _
    by_cases w : U ≤ V i <;> simp [lowers,chi,w]
  rw [frame_to b,shrink,d,map_add,map_smul,decode_chi,decode_one]

end Alphabet
end HaefligerThurston.Paths
