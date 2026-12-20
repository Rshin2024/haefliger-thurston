import PairedFacePalette

/-! A common shuffle expansion for a tuple and its rounded image. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}

variable {P Q : Palette I G} (step : Step X P Q)

def output (P : G → G) (g : G × G) := g.1 * P g.2

def pairMap (f : G → G) : Raw (G × G) →+ Normal G :=
  (Tuples.q _).comp (reindex (output f))

lemma pairMap_word (f : G → G) (w : List (G × G)) :
    pairMap f (word w) = simplex (w.map (output f)) := by
  rw [pairMap,AddMonoidHom.comp_apply,reindex_word];rfl

lemma pairMap_val (f : G → G) (u v : List G) :
    pairMap f (shuffle u v) = simplex u * simplex (v.map f) := by
  change _ = product _ _
  rw [pairMap,AddMonoidHom.comp_apply,product,pair_simplex,induced_q]
  change Tuples.q G (reindex ((fun w : G × G => w.1*w.2) ∘ Prod.map id f) _) = _
  rw [←reindex_comp,reindex_shuffle,List.map_id]

lemma path_end {w : List (G × G)} (g : Tuples.Path u v w)
    (f : G → G) (e : f 1 = 1) (b : last v = 1) :
    last (w.map (output f)) = last u := by
  have y := List.getLastD_map (f:=output f) (l:=w) (a:=(1,1))
  have t : output f (1,1) = 1 := (one_mul _).trans e
  rw [t,g.last_vertex 1 1] at y
  rw [last,y]
  change last u * f (last v) = last u
  rw [b,e,mul_one]

lemma path_align {w : List (G × G)} (g : Tuples.Path u v w) (a : P.inside v)
    (b : last v = 1) (c : u ≠ [])
    (e : ∀ y ∈ u, ∀ z ∈ u, ∀ x ∈ P.points, Q.aligned (y*x*z⁻¹) (y*P.P.f x*z⁻¹)) :
    Q.agree (normal (w.map (output id))) (normal (w.map (output P.P.f))) := by
  simp only [normal,Refinement.Tuples.normalize,path_end g id rfl b,
    path_end g P.P.f P.P.one b,List.map_map]
  apply Q.indexed
  intro x hx
  exact e _ (g.mem hx).1 _ (last_mem u c) _ (a _ (g.mem hx).2)

end HaefligerThurston.Wall.Tuples.Paired
