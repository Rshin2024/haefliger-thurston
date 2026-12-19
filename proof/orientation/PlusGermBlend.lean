import PlusGermIndices

/-!
# Interleaving the original and changed vertices

When the coordinate change at a vertex is the identity, put all its
weight in the original slot for every time. This keeps positive strings
fixed without invoking any degeneracy identification.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus.Indexed
open scoped Topology unitInterval Classical
open Duplicate
open Hur (S insert insert_other)
variable {n k m : ℕ} {L : System n} (R : Indexed L)

def double (a : L.D.obj k) (U : IX k → G n) : L.D.obj (degree k) :=
  L.act _ (lift U) (R.pull old a)

def blend (t : S k) (a : L.D.obj k) (U : IX k → G n) (s : I) : L.D.Space :=
  L.D.cell (weights t U s) (R.double a U)

lemma select (a : L.D.obj k) (U : IX k → G n) (v : IX k → Fin 2) :
    R.pull (fun i => place i (v i)) (R.double a U) =
      L.act k (fun i => lift U (place i (v i))) a := by
  rw [double,R.action,R.composite]
  have e : old ∘ (fun i => place i (v i)) = id := funext fun i => old_place i (v i)
  rw [e,R.identity]
  rfl

lemma start (t : S k) (a : L.D.obj k) (U : IX k → G n) :
    R.blend t a U 0 = L.D.cell t a := by
  rw [blend,R.sublist (select_strict (fun _ : IX k => 0)) (weights_start t U),
    R.select,show (fun i => lift U (place i 0)) = (fun _ => 1) from funext (lift_start U),
    L.act_one]

lemma finish (t : S k) (a : L.D.obj k) (U : IX k → G n) :
    R.blend t a U 1 = L.D.cell t (L.act k U a) := by
  rw [blend,R.sublist (select_strict (fun i => chosenBit (U i))) (weights_finish t U),
    R.select,show (fun i => lift U (place i (chosenBit (U i)))) = U from funext (lift_finish U)]

lemma fixed (t : S k) (a : L.D.obj k) (s : I) :
    R.blend t a (fun _ => 1) s = L.D.cell t a := by
  let U : IX k → G n := fun _ => 1
  rw [blend,R.sublist (select_strict (fun _ : IX k => 0)) (weights_fixed t s),
    R.select,show (fun i => lift U (place i 0)) = (fun _ => 1) from funext (lift_start U),
    L.act_one]

lemma double_pull (a : L.D.obj m) (U : IX m → G n) (f : IX k → IX m) :
    R.pull (along f) (R.double a U) = R.double (R.pull f a) (U ∘ f) := by
  have h : old ∘ along f = f ∘ old := by
    funext i
    simp [along]
  have u : lift U ∘ along f = lift (U ∘ f) := by
    funext i
    simp [lift,along]
  rw [double,double,R.action,R.composite,R.composite,h,u]

lemma blend_face (t : S k) (a : L.D.obj (k+1)) (U : IX (k+1) → G n)
    (s : I) (p : IX (k+1)) :
    R.blend (insert p t) a U s = R.blend t (L.D.face k p a) (U ∘ p.succAbove) s := by
  rw [blend,blend,R.sublist (along_strict (Fin.strictMono_succAbove p))
    (weights_along p.succAbove _ t U s (insert_other p t)),R.double_pull,R.face]

lemma blend_cont (U : IX k → G n) :
    Continuous (fun p : (S k × L.D.obj k) × I => R.blend p.1.1 p.1.2 U p.2) :=
  (L.D.cell_continuous _).comp
    ((weights_cont continuous_fst.fst continuous_snd U).prodMk
      ((L.act_cont _ _).comp ((R.pull old).continuous.comp continuous_fst.snd)))

end HaefligerThurston.Geometric.Plus.Indexed
