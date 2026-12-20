import TransportCore.PlaceAWContraction

/-!
# Splitting one parameter from a system of independent parameters

A retiming of a simplex has one base map and one map for each block.
The diagonal and the ordered shuffle agree up to the raw diagonal prism.
All evaluations take reduced generators, keeping the other degeneracies.
-/

noncomputable section
namespace HTRange
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open FiniteOrderTools.Refinement Model
open AffinePlot.Stairs (ordered ordered_boundary divide)

structure Clocks (L : Model) (B : Type) where
  act : ∀ {m k}, L.obj m → (Fin (k+1) → Fin (m+1)) →
    (B → Fin (k+1) → Fin (m+1)) → L.obj k
  diag : ∀ {m k} (x : L.obj m) (a : Fin (k+1) → Fin (m+1)),
    act x a (fun _ => a) = L.pull x a
  base : ∀ {m k} (a : Fin (k+1) → Fin (m+1)) (b : B → Fin (k+1) → Fin (m+1)),
    act (L.base m) a b = L.base k
  comp : ∀ {m k l} (x : L.obj m) (a : Fin (k+1) → Fin (m+1))
    (b : B → Fin (k+1) → Fin (m+1)) (a' : Fin (l+1) → Fin (k+1))
    (b' : B → Fin (l+1) → Fin (k+1)),
    act (act x a b) a' b' = act x (a ∘ a') (fun i => b i ∘ b' i)

namespace Clocks
variable {B : Type} {L : Model} {m k l p : ℕ} (R : Clocks L B) [DecidableEq B] (i : B)

def split (x : L.obj m) (v : Fin (k+1) → Fin (m+1) × Fin (m+1)) : L.obj k :=
  R.act x (fun t => (v t).2) (fun j t => if j = i then (v t).1 else (v t).2)

lemma split_pull (x : L.obj m) (v : Fin (k+1) → Fin (m+1) × Fin (m+1))
    (u : Fin (l+1) → Fin (k+1)) :
    L.pull (R.split i x v) u = R.split i x (v ∘ u) := by
  rw [← R.diag,split,R.comp]
  rfl

lemma pull_split (x : L.obj m) (u : Fin (k+1) → Fin (m+1))
    (v : Fin (l+1) → Fin (k+1) × Fin (k+1)) :
    R.split i (L.pull x u) v = R.split i x (Prod.map u u ∘ v) := by
  rw [split,← R.diag,R.comp,split]
  simp only [Function.comp_def, Prod.map_snd, Prod.map_fst, apply_ite u]

lemma split_diag (x : L.obj m) :
    R.split i x (fun a => (a,a)) = x := by
  simp only [split, ite_self]
  exact (R.diag x id).trans (L.identity x)

def paired (x : L.obj m) :
    Tuples.Raw (Fin (m+1) × Fin (m+1)) →+ L.A :=
  draw (fun _ v => red (R.split i x v))

lemma paired_d (x : L.obj m) (z : Tuples.Raw (Fin (m+1) × Fin (m+1))) :
    L.d (R.paired i x z) = R.paired i x (Tuples.boundary _ z) := by
  apply draw_boundary (fun _ v => red (R.split i x v)) L.d _ _ z
  · intro v
    exact d_bottom (L.grade_le _ (red_mem _))
  · intro l v
    simp only [d_red, R.split_pull]

lemma paired_pull (x : L.obj m) (u : Fin (k+1) → Fin (m+1))
    (z : Tuples.Raw (Fin (k+1) × Fin (k+1))) :
    R.paired i x (Tuples.reindex (Prod.map u u) z) = R.paired i (L.pull x u) z := by
  rw [paired,paired,draw_reindex]
  simp only [R.pull_split]

lemma paired_base (z : Tuples.Raw (Fin (m+1) × Fin (m+1))) :
    R.paired i (L.base m) z = 0 := by
  apply by_words (f := R.paired i (L.base m)) (g := 0)
  · rw [paired,draw_empty,AddMonoidHom.zero_apply]
  intro k v
  rw [paired,draw_vector,split,R.base,red_base,AddMonoidHom.zero_apply]

lemma paired_grade (x : L.obj m) {z} (hz : z ∈ level (Fin (m+1) × Fin (m+1)) k) :
    R.paired i x z ∈ L.grade k :=
  draw_span _ (fun _ => red_mem _) hz

lemma paired_diag (x : L.obj m) :
    R.paired i x (Diagonal.diag _ (ordered m)) = red x := by
  rw [Diagonal.diag,ordered,Tuples.reindex_word,List.map_ofFn,paired,draw_vector]
  exact congrArg red (R.split_diag i x)

def D : L.A →+ L.A :=
  Model.extend (fun m x => R.paired i x (divide _ (ordered m)))

def K : L.A →+ L.A :=
  Model.extend (fun m x => R.paired i x (Diagonal.trace _ (m+1) (ordered m)))

lemma D_gen (x : L.obj m) :
    R.D i (gen x) = R.paired i x (divide _ (ordered m)) := extend_gen _ x

lemma D_red (x : L.obj m) :
    R.D i (red x) = R.paired i x (divide _ (ordered m)) := by
  rw [red,map_sub,R.D_gen,R.D_gen,R.paired_base,sub_zero]

lemma K_gen (x : L.obj m) :
    R.K i (gen x) = R.paired i x (Diagonal.trace _ (m+1) (ordered m)) := extend_gen _ x

lemma K_grade {z : L.A} (h : z ∈ L.grade p) : R.K i z ∈ L.grade (p+1) := by
  apply map_of_span _ (L.grade_le p h)
  rintro _ ⟨x,rfl⟩
  rw [R.K_gen]
  exact R.paired_grade _ _ (Diagonal.trace_grade (vector_grade id))

lemma homotopy_gen (x : L.obj (m+1)) :
    L.d (R.K i (gen x)) + R.K i (L.d (gen x)) = red x - R.D i (gen x) := by
  have hd : Tuples.boundary _ (Diagonal.trace _ (m+2) (ordered (m+1))) =
      Diagonal.difference (Diagonal.trace _ (m+1)) (ordered (m+1)) :=
    Diagonal.trace_d _ _ List.length_ofFn
  rw [R.K_gen, R.paired_d, hd, Diagonal.difference_apply, map_sub, map_sub,
    R.paired_diag, R.D_gen, d_succ, ordered_boundary, map_sum, map_sum, map_sum]
  simp only [map_zsmul, ← Diagonal.trace_map, R.paired_pull, R.K_gen, sub_add_cancel]

theorem homotopy {z : L.A} (hz : z ∈ L.grade (m+1)) :
    L.d (R.K i z) + R.K i (L.d z) = z - R.D i z := by
  have h : L.d (R.K i z) + R.K i (L.d z) = L.clean z - R.D i z := by
    apply eq_of_span (f := L.d.comp (R.K i) + (R.K i).comp L.d)
      (g := L.clean - R.D i) _ (L.grade_le _ hz)
    rintro _ ⟨x,rfl⟩
    exact (R.homotopy_gen i x).trans (by rw [AddMonoidHom.sub_apply, clean_gen])
  rwa [clean_grade hz] at h

theorem step_bounds {z : L.A} (hz : z ∈ L.complex.cycles p) :
    z - R.D i z ∈ L.complex.bounds p := by
  have hg : z ∈ L.grade p := hz.1
  cases p with
  | zero =>
    rw [grade_zero, AddSubgroup.mem_bot] at hg
    rw [hg, map_zero, sub_zero]
    exact AddSubgroup.zero_mem _
  | succ p =>
    have h := R.homotopy i hg
    have hd : L.d z = 0 := hz.2
    rw [hd,map_zero,add_zero] at h
    exact ⟨_, R.K_grade i hg, h⟩

theorem step_cycle {z : L.A} (hz : z ∈ L.complex.cycles p) :
    R.D i z ∈ L.complex.cycles p := by
  have h := L.complex.bounds_le p (R.step_bounds i hz)
  simpa only [sub_sub_cancel] using (L.complex.cycles p).sub_mem hz h

end Clocks
end HTRange
