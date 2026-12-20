import PathsPosFlags

/-!
# Positioning a subdivided matrix filling

The input consists of the old filling, stage geometry and signed
occurrence estimates. The conclusion is a genuine positional
boundary, with the old levelwise chain recovered by erasure.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples Assembly.Frame Spectrum Pos
open Finsupp (single singleAddHom)
open scoped Classical

variable {I K M A B : Type} [Ring A] [AddCommGroup M]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R c : ℕ} {keep : I → Prop}
  {h : I → ℕ} {X : Matrix L h} {s : Levels I} {V : I → Space B} {n r d : ℕ}

def stageCost (s : Levels I) (n R : ℕ) (row col : ℕ → ℕ) (k : ℕ) :=
  levelPrice n (col (k+1+s.width*n)) (row (k+2*(s.width*n)))
    (s.rho (k+4*(s.width*n))) R

namespace Price
variable (P : Price E W N R) (f : Setup s X V keep) (a : P.Atomic)
  {u : ℕ → I →₀ M} {i : I} {z : M} {row col : ℕ → ℕ}

def assembly (n : ℕ) (f : Setup s X V keep) (a : P.Atomic) :=
  P.stage (keep ∘ Vertex.owner) a (E.witness_domain f n)

lemma slice_input (P : Price E W N R) (lev : I → ℕ) (l t : ℕ)
    {u : I →₀ M} (e : Terms (P.input h n) d u) :
    Terms (P.input h n) d (band lev l t u) := by
  have w : Terms (P.input h n) (d*1) (band lev l t u) := by
    apply e.map
    rintro _ ⟨j,z,r,q,t',rfl⟩
    change Terms _ _ (Finsupp.filter _ (single j z))
    by_cases k : Near t l (lev j)
    · rw [Finsupp.filter_single_of_pos (fun i => Near t l (lev i)) k]
      exact Terms.single ⟨j,z,r,q,t',rfl⟩
    rw [Finsupp.filter_single_of_neg (fun i => Near t l (lev i)) k]
    exact Terms.empty
  rwa [mul_one] at w

structure Prices (P : Price E W N R) (X : Matrix L h) (s : Levels I) (n : ℕ)
    (u : ℕ → I →₀ M) (row col : ℕ → ℕ) : Prop where
  mono : Monotone row
  pos : ∀ k, 1 ≤ row k
  rows : ∀ i, Terms E.item (row (s.stage i)) (X.row i)
  columns : ∀ k, Terms (P.input h n) (col k) (u k)

lemma slices_cost (f : Setup s X V keep) (b : P.Prices X s n u row col) (hN : n ≤ N)
    (k : ℕ) :
    Terms (P.Token E.wt n) (stageCost s n R row col k)
      (slices (source (s.stage ∘ Vertex.owner)) (E.liftAt W X s V keep n u) k) := by
  have v := b.columns (k+1+s.width*n)
  exact P.level_price f.visible f.fit (P.input_mem h v) hN
    (fun j e => (b.rows j).enlarge (b.mono e.2)) (b.pos _)
    (P.slice_input _ _ _ v)

theorem positioned (f : Setup s X V keep) (a : P.Atomic)
    (g : Filling s.stage (W.totalGrade h (r+1)) (W.run X) u (single i z))
    (b : P.Prices X s (r+1) u row col) (hN : r+1 ≤ N)
    (hi : h i = 0) (first : s.stage i=0) (t : Terms (P.mark r) d z) (hz : W.d z=0) :
    let S := P.assembly (r+1) f a
    let Q := stageCost s (r+1) R row col
    ∃ y, S.Mixed (r+1) (S.reachCost r) (S.hitCost r d) (S.cost r d Q) y ∧
      S.boundary y = Stage.seed (root K (Alphabet.base s V h (r+1) i) z) ∧
      Stage.erase y = slices (source (s.stage ∘ Vertex.owner))
        (E.liftAt W X s V keep (r+1) u) :=
  P.from_windows a (E.witness_domain f (r+1)) (E.lift_filling W f hi g)
    (E.lift_allowed W f g) hN (P.slices_cost f b hN) t first (E.root_allowed f _ hi) hz

end Price
end HaefligerThurston.Paths
