import HigherRealBarDelete

/-!
# The equivariant prism homotopy

We only require equivariance under specified maps. In particular the
argument applies to the action of a subgroup on an ambient group.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous

variable {X Y A : Type} [AddCommGroup A] {n : ℕ}

def prism (u v : X → Y) : (n : ℕ) → C Y A (n+1) → C X A n
  | 0, _ => 0
  | n+1, f => fun w =>
    pull v (ins (u (w 0)) f) w - prism u v n (ins (u (w 0)) f) (Fin.tail w)

lemma prism_sub (u v : X → Y) (f g : C Y A (n+1)) :
    prism u v n (f-g) = prism u v n f - prism u v n g := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    ext w
    simp only [prism, map_sub, ih, Pi.sub_apply]
    abel

lemma prism_zero (u v : X → Y) : prism u v n (0 : C Y A (n+1)) = 0 := by
  simpa only [sub_self] using prism_sub u v (0 : C Y A (n+1)) 0

lemma ins_prism (u v : X → Y) (x : X) (f : C Y A (n+2)) :
    ins x (prism u v (n+1) f) =
    ins x (pull v (ins (u x) f)) - prism u v n (ins (u x) f) := by
  ext w
  simp only [ins_apply, prism, Fin.cons_zero, Fin.tail_cons, Pi.sub_apply]

theorem prism_identity (u v : X → Y) (f : C Y A (n+1)) :
    prism u v (n+1) (δ f) + δ (prism u v n f) = pull v f - pull u f := by
  induction n with
  | zero =>
    apply ins_ext
    intro x
    rw [map_add, ins_prism, ins_δ, map_sub, map_sub, ← δ_pull, ins_δ_zero,
      ins_δ_zero, map_sub, ins_pull x u]
    simp only [prism, sub_zero, add_zero]
    exact congrArg (fun t => ins x (pull v f) - t) (funext fun _ =>
      congrArg (ins (u x) f) (Subsingleton.elim _ _))
  | succ n ih =>
    apply ins_ext
    intro x
    rw [map_add, ins_prism, ins_δ, map_sub, map_sub, ← δ_pull, ins_δ,
      prism_sub, ins_δ, ins_prism, map_sub, map_sub, ins_pull x u,
      eq_sub_of_add_eq (ih (ins (u x) f))]
    abel

lemma prism_natural (u v : X → Y) (a : X → X) (b : Y → Y)
    (hu : b ∘ u = u ∘ a) (hv : b ∘ v = v ∘ a) (f : C Y A (n+1)) :
    pull a (prism u v n f) = prism u v n (pull b f) := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    apply ins_ext
    intro x
    rw [ins_pull, ins_prism, ins_prism, map_sub, ih, ins_pull (u x) b,
      show b (u x) = u (a x) from congrFun hu x, ← ins_pull, pull_pull, pull_pull, hv]

end HaefligerThurston.Homogeneous
