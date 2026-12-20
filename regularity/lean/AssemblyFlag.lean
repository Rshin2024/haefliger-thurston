import AssemblyFrame

/-!
# Verification of the logarithmic frame plan

The plan changes the owner to the last vertex, interpolates all
logarithms in a common number of steps, then enlarges the allowed
subspace. Every lifted ordered simplex has spread at most its tuple
length and every support block retains its scalar lower bound.
-/

namespace HaefligerThurston.Assembly.Frame
noncomputable section
open Prism Refinement.Tuples

variable {X D : Type} [Preorder X]

lemma terminal (x : X) (xs : List X) (h : List.Pairwise (· ≤ ·) (x::xs)) :
    xs.getLastD x ∈ x::xs ∧ ∀ v ∈ x::xs, v ≤ xs.getLastD x := by
  induction xs generalizing x with
  | nil => simp
  | cons y xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    obtain ⟨u,v⟩ := ih y b
    rw [List.getLastD_cons]
    refine ⟨List.mem_cons_of_mem _ u,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact a _ u
    · exact v _ hz

namespace Flag

variable {F : Flag X D} {m M r : ℝ} {xs : List X} {x : X}

lemma Ready.top_self (h : F.Ready xs m M) (hx : x ∈ xs) (hr : 0 ≤ r) :
    F.Compatible xs m M (r+1) (F.base x) (F.base x) := by
  exact ⟨h.base hx,h.base hx,le_rfl,Set.Subset.rfl,fun _ => by simp; linarith⟩

lemma Ready.initial (h : F.Ready xs m M) (hx : x ∈ xs) (top : ∀ v ∈ xs, v ≤ x) :
    Link (F.Compatible xs m M r) (F.Compatible xs m M (r+1)) id (F.push x 0) := by
  have u : 0 ≤ F.steps x := Nat.zero_le _
  refine ⟨?_,fun _ _ a => a.push h hx top u u (.inl rfl),?_⟩
  · intro t v a
    exact ⟨a.left,a.right,a.owner,a.block,fun i => (a.distance i).trans (by linarith)⟩
  · intro t v a
    refine ⟨a.left,a.right.push h hx top u,top _ a.left.owner,a.block,?_⟩
    intro i
    simp [push,blend]
    linarith [a.distance i]

lemma Ready.finalLink (h : F.Ready xs m M) (hx : x ∈ xs) (top : ∀ v ∈ xs, v ≤ x)
    (hr : 0 ≤ r) : Link (F.Compatible xs m M r) (F.Compatible xs m M (r+1))
      (F.push x (F.steps x)) (fun _ => F.base x) := by
  refine ⟨fun _ _ a => a.push h hx top le_rfl le_rfl (.inl rfl),
    fun _ _ _ => h.top_self hx hr,?_⟩
  intro u v a
  have b := a.left.push h hx top (le_refl _)
  refine ⟨b,h.base hx,le_rfl,b.subset,?_⟩
  intro i
  simp [push,blend,(h.large hx).ne']
  linarith

lemma Ready.interpolate (h : F.Ready xs m M) (hx : x ∈ xs) (top : ∀ v ∈ xs, v ≤ x)
    (hr : 0 ≤ r) (n k : ℕ) (a : k+n = F.steps x) :
    Program (F.Compatible xs m M r) (F.Compatible xs m M (r+1)) (F.base x)
      (F.push x k) (((List.range' (k+1) n).map (F.push x)) ++ [fun _ => F.base x]) := by
  induction n generalizing k with
  | zero =>
    have e : k = F.steps x := by omega
    subst k
    exact .step (h.finalLink hx top hr) (.endAt (h.top_self hx hr))
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.cons_append]
    refine .step ?_ (ih (k+1) (by omega))
    have u : k ≤ F.steps x := by omega
    have v : k+1 ≤ F.steps x := by omega
    exact ⟨fun _ _ a => a.push h hx top u u (.inl rfl),
      fun _ _ a => a.push h hx top v v (.inl rfl),
      fun _ _ a => a.push h hx top u v (.inr rfl)⟩

def path (F : Flag X D) (x : X) :=
  ((List.range' 0 (F.steps x + 1)).map (F.push x)) ++ [fun _ => F.base x]

lemma Ready.program (h : F.Ready xs m M) (hx : x ∈ xs) (top : ∀ v ∈ xs, v ≤ x)
    (hr : 0 ≤ r) : Program (F.Compatible xs m M r) (F.Compatible xs m M (r+1))
      (F.base x) id (F.path x) := by
  rw [path,List.range'_succ,List.map_cons,List.cons_append]
  exact .step (h.initial hx top) (h.interpolate hx top hr _ 0 (by omega))

def plan (F : Flag X D) : Plan X (Vertex X D) where
  center x xs := F.base (xs.getLastD x)
  steps x xs := F.path (xs.getLastD x)

theorem compatible {ys : List (Vertex X D)} (e : F.plan.Occurs xs ys)
    (h : F.Ready xs m M) : Ordered (F.Compatible xs m M (xs.length : ℝ)) ys := by
  induction e with
  | nil => exact ⟨fun _ a => (List.not_mem_nil a).elim,by simp⟩
  | @via x xs us ys zs face _ trail ih =>
    obtain ⟨t,u⟩ := terminal x xs h.ordered
    have s := Prism.sublist face
    have old := (ih (h.sublist s)).mono (fun _ _ a => a.widen s)
    have next := trail.ordered old (h.program t u (Nat.cast_nonneg us.length))
    rwa [← Nat.cast_succ,show us.length.succ = (x::xs).length from face.length] at next

/-- The weighted support statement is for every occurrence in the
actual coherently lifted chain. -/
theorem lift_controlled (h : F.Ready xs m M) :
    F.plan.lift (word xs) ∈ words (fun ys =>
      ys.length = xs.length ∧ Ordered (F.Compatible xs m M (xs.length : ℝ)) ys) :=
  included (fun _ a => ⟨a.length,compatible a h⟩) (F.plan.support xs)

theorem width (h : F.Ready xs m M) (N : ℕ) (b : ∀ x ∈ xs, F.steps x ≤ N) :
    ListBound (F.plan.Occurs xs)
      ((xs.length*(1+(N+2)*xs.length))^xs.length) (F.plan.lift (word xs)) := by
  apply F.plan.polynomial _ _ _ (le_refl _)
  intro x ts sub
  have a := (terminal x ts (h.ordered.sublist sub)).1
  have v := b _ (sub.subset a)
  simp only [plan,path,List.length_append,List.length_map,List.length_range',
    List.length_cons,List.length_nil]
  omega

end Flag
end
end HaefligerThurston.Assembly.Frame
