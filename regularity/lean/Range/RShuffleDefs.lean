import TransportCore.PlaceComplexLeibniz

/-! Parameter-first, unnormalized evaluation of a moving family.
Only the vertical source has a basepoint. -/
noncomputable section
namespace HTRange.R

open FiniteOrderTools FiniteOrderTools.Placement.Linear
open Refinement Model Pairing

/-- The horizontal parameters and the vertical simplex restrict together. -/
structure Shuffler (D L : Model) (k : ℕ) where
  run : ∀ {m : ℕ}, (Fin (m+1) → Fin (k+1)) → D.obj m → L.obj m
  based : ∀ {m : ℕ} (u : Fin (m+1) → Fin (k+1)), run u (D.base m) = L.base m
  pull : ∀ {m l : ℕ} (u : Fin (m+1) → Fin (k+1)) (x : D.obj m)
    (v : Fin (l+1) → Fin (m+1)), run (u ∘ v) (D.pull x v) = L.pull (run u x) v

namespace Shuffler
variable {D L : Model} {k l m : ℕ} (S : Shuffler D L k)

def restrict (u : Fin (l+1) → Fin (k+1)) : Shuffler D L l where
  run v x := S.run (u ∘ v) x
  based _ := S.based _
  pull v x w := S.pull (u ∘ v) x w

theorem restrict_run (u : Fin (l+1) → Fin (k+1)) (v : Fin (m+1) → Fin (l+1))
    (x : D.obj m) : (S.restrict u).run v x = S.run (u ∘ v) x := rfl

def raw (x : D.obj m) : Tuples.Raw (Fin (k+1) × Fin (m+1)) →+ L.A :=
  draw (fun _ v => red (S.run (Prod.fst ∘ v) (D.pull x (Prod.snd ∘ v))))

def eval : D.A →+ L.A :=
  Model.extend (fun m x => S.raw x (Tuples.shuffle (ord k) (ord m)))

theorem eval_gen (x : D.obj m) :
    S.eval (gen x) = S.raw x (Tuples.shuffle (ord k) (ord m)) := by
  rw [eval, extend_gen]

theorem eval_base (m : ℕ) : S.eval (gen (D.base m)) = 0 := by
  rw [eval_gen]
  apply by_words (f := S.raw _) (g := 0)
  · rw [raw, draw_empty, AddMonoidHom.zero_apply]
  intro j v
  rw [raw, draw_vector, D.base_pull, S.based, red_base, AddMonoidHom.zero_apply]

theorem eval_red (x : D.obj m) : S.eval (red x) = S.eval (gen x) := by
  rw [red, map_sub, eval_base, sub_zero]

theorem grade_gen (x : D.obj m) : S.eval (gen x) ∈ L.grade (m+k) := by
  rw [eval_gen, raw]
  apply draw_span _ (fun _ => red_mem _)
  have he : Tuples.words (Tuples.Path (ord k) (ord m)) ≤ level _ (m+k) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨w, hw, rfl⟩
    apply Tuples.word_mem
    have h := hw.length
    rw [ord_length, ord_length] at h
    omega
  exact he (Tuples.shuffle_words _ _)

theorem grade {x : D.A} (hx : x ∈ D.grade m) : S.eval x ∈ L.grade (m+k) := by
  apply map_of_span _ hx
  rintro _ ⟨a, rfl⟩
  rw [eval_red]
  exact S.grade_gen a

end Shuffler
end HTRange.R
