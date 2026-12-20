import WallBlockJoin

/-! All estimates pass through a partition. The row allowance is
unchanged and one level is added to the contraction estimate. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {ι : Type} {Z : ι → Type} [∀ i, Monoid (Z i)] {k r p q n : ℕ}

namespace Block
open Test

variable {P : ι → Prop} [DecidablePred P]
    {X : Block (part Z P)} {Y : Block (part Z (other P))}
    (a : X.Valid n) (b : Y.Valid n)
include a b

lemma read_joint (C : Probes Z) (U : Set (combine X Y).space)
    (h : ((combine X Y).test C).cloud.good k U) : (combine X Y).projected C k U := by
  obtain ⟨L,R,u,v,rfl⟩ := h
  intro i
  by_cases e : P i
  · obtain ⟨W,g,p⟩ := a.read (fun i => C i.val) k L u ⟨i,e⟩
    exact ⟨W,g,fun x t => (yes X Y x ⟨i,e⟩).symm ▸ p x.1 t.1⟩
  · obtain ⟨W,g,p⟩ := b.read (fun i => C i.val) k R v ⟨i,e⟩
    exact ⟨W,g,fun x t => (no X Y x ⟨i,e⟩).symm ▸ p x.2 t.2⟩

lemma write_joint (C : Probes Z) (U : Set (combine X Y).space)
    (h : (combine X Y).projected C k U) :
    ∃ W, ((combine X Y).test C).cloud.good k W ∧ U ⊆ W := by
  change Set (X.space × Y.space) at U
  have u : X.projected (fun i => C i.val) k (Prod.fst '' U) := by
    intro i
    obtain ⟨W,g,p⟩ := h i.val
    refine ⟨W,g,?_⟩
    rintro _ ⟨x,t,rfl⟩
    rw [←yes X Y x i]
    exact p x t
  have v : Y.projected (fun i => C i.val) k (Prod.snd '' U) := by
    intro i
    obtain ⟨W,g,p⟩ := h i.val
    refine ⟨W,g,?_⟩
    rintro _ ⟨x,t,rfl⟩
    rw [←no X Y x i]
    exact p x t
  obtain ⟨L,l,f⟩ := a.write _ _ _ u
  obtain ⟨R,r,g⟩ := b.write _ _ _ v
  exact ⟨_,⟨L,R,l,r,rfl⟩,fun x t => ⟨f ⟨x,t,rfl⟩,g ⟨x,t,rfl⟩⟩⟩

theorem valid_joint : (combine X Y).Valid (n+1) where
  read C _ U h := read_joint a b C U h
  write C _ U h := write_joint a b C U h
  uses C k j h i e := by
    classical
    change i ∈ unionAxes X Y j.1 j.2 at e
    rw [unionAxes,Finset.mem_union] at e
    rcases e with l|r
    · obtain ⟨s,q,rfl⟩ := Finset.mem_map.mp l
      exact a.uses (fun i => C i.val) k _ h.1 s q
    · obtain ⟨s,q,rfl⟩ := Finset.mem_map.mp r
      exact b.uses (fun i => C i.val) k _ h.2 s q
  rename C D k r j h e := by
    classical
    constructor
    · apply a.rename (fun i => C i.val) (fun i => D i.val) _ _ _ h.1
      intro i w
      apply e
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,w,rfl⟩)
    · apply b.rename (fun i => C i.val) (fun i => D i.val) _ _ _ h.2
      intro i w
      apply e
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,w,rfl⟩)
  rooted C := rooted_joint (a.rooted (fun i => C i.val)) (b.rooted (fun i => C i.val))
  rows C p := rows_joint (a.rows (fun i => C i.val) p) (b.rows (fun i => C i.val) p)
  bounded C p := by
    rw [loss_step]
    exact adjust_rate
      (bounded_joint (a.bounded (fun i => C i.val) p) (b.bounded (fun i => C i.val) p)
        (a.rooted _) (a.rows _ _) (b.rows _ _)) (le_refl _) (width_step p n)

end Block
end HaefligerThurston.Wall.Tuples
