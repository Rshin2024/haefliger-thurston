import PairedPermitted

/-! Restore a constant right factor at its old scale. Multiply by
the designated edge at fine scale without creating a coarse new term. -/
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

open Bridge.Scale
variable {R : Scale G} {S : Tags I} {V : Tags J} {τ : I → Bool}
    {t s : Pin I G}

variable {P Q : Palette I G} {α : Mark Y} {A : Contraction α} {F : Link I J G}
    {W : Total I J G}


lemma move_batch (e : R.batch S h τ k false n x) (t : R.near k true a a) :
    R.batch S h τ (k+1) false n (shift a x) := by
  apply Terms.enlarge _ (R.price.mono (Nat.le_succ _))
  apply Terms.change e
  rintro _ ⟨i,z,m,s,v,u,rfl⟩
  rw [shift,act_single]
  exact ⟨_,_,_,S.mono (Nat.le_succ _) s,v.right t,u,rfl⟩

lemma act_fine (e : R.batch S h τ k false n x) {z : Normal G}
    (t : R.word k true false m z) (room : R.Room p) (d : n+m ≤ p) :
    R.batch S h τ (k+1) false (n+m) (Wall.act z x) := by
  apply Terms.enlarge _ ((Nat.mul_le_mul_left _ (room.available d k)).trans (R.price.times _))
  apply Terms.map e
  rintro _ ⟨i,y,q,c,u,w,rfl⟩
  rw [act_single]
  have q' : q+m ≤ n+m := by omega
  have f := u.mul (t.lower (f:=τ i) (fun _ => rfl))
  apply (f.enlarge (Nat.pow_le_pow_right (by decide) q')).change (singleAddHom i)
  exact fun _ hz => ⟨i,_,_,S.mono (Nat.le_succ _) c,hz,by omega,rfl⟩

lemma restore_last (e : R.slot S h τ k false n (atomOf t)) :
    R.near k true (last t.2.val) (last t.2.val) := by
  obtain ⟨_,_,u,v,_⟩ := e.read
  exact u.actor (v _ (last_mem _ t.2.property.1))

structure Bound (R : Scale G) (S : Tags I) (V : Tags J) (h : I → ℕ) (l : J → ℕ)
    (F : Link I J G) (P : Palette I G) (n k : ℕ) : Prop where
  cost : ∀ i ∈ P.tag, ∀ v, P.inside v → last v = 1 → h i+v.length=n →
    R.Big S V h l k n (F (atList i v))

lemma empty_bound (R : Scale G) (S : Tags I) (V : Tags J) (h : I → ℕ) (l : J → ℕ)
    (P : Palette I G) : Bound R S V h l 0 P 0 0 :=
  ⟨fun _ _ _ _ _ _ => Terms.empty⟩

end HaefligerThurston.Wall.Tuples.Paired
