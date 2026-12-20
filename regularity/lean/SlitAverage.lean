import SlitSample

/-!
# Barycentric operations on the actual unrestricted tail group

The coefficients are arbitrary slotwise points of the simplex.
A rapid joint displacement extension produces the average even when
the vertices have no compact support.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real Metric AffinePlot

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {m n : ℕ}

def cornerAt (I : Type) (j : Fin (n+1)) : Choice I n := fun _ => corner j

def pullChoice (v : Fin (m+1) → Point n) (t : Choice I m) : Choice I n := fun i => bary v (t i)

def formula (x : Fin (n+1) → ambient a E) (i : I) (t : Point n) (z : E) :=
  mix (fun j => raw (x j) i z) t.val

lemma formula_extension (x : Fin (n+1) → ambient a E) :
    ∃ w : Witness a, Extension w (fun i t z => formula x i t z - z) := by
  choose w hw using fun j => raw_fast (x j)
  obtain ⟨v,hv⟩ := common Finset.univ w
  refine ⟨v,barycentric_difference (v:=fun i j z => raw (x j) i z) (g:=fun _ => id)
    (fun j => ?_)⟩
  exact (hw j).1.relax (hv j (Finset.mem_univ j))

variable [CompleteSpace E]

theorem average_exists (x : Fin (n+1) → ambient a E) (t : Choice I n) :
    ∃ g : ambient a E, Describes g (fun i => formula x i (t i)) := by
  obtain ⟨w,h⟩ := formula_extension x
  exact observe h t

def average (x : Fin (n+1) → ambient a E) (t : Choice I n) := (average_exists x t).choose

lemma average_spec (x : Fin (n+1) → ambient a E) (t : Choice I n) :
    Describes (average x t) (fun i => formula x i (t i)) := (average_exists x t).choose_spec

lemma average_corner (x : Fin (n+1) → ambient a E) (j : Fin (n+1)) :
    average x (cornerAt I j) = x j := by
  apply Describes.unique _ (describes _)
  apply (average_spec _ _).congr
  exact Eventually.of_forall (fun _ _ => mix_corner _ j)

lemma average_const (x : ambient a E) (t : Choice I n) : average (fun _ => x) t = x := by
  apply Describes.unique _ (describes _)
  apply (average_spec _ _).congr
  exact Eventually.of_forall (fun i _ => mix_const _ (t i))

theorem average_right (x : Fin (n+1) → ambient a E) (t : Choice I n) (g : ambient a E) :
    average (fun j => x j * g) t = average x t * g := by
  apply Describes.unique _ ((average_spec x t).mul (describes g))
  apply (average_spec _ _).congr
  filter_upwards [(eventually_all_finite (finite_univ (α:=Fin (n+1)))).mpr
    (fun j _ => raw_mul (x j) g)] with i hi
  intro z
  simp only [formula,hi _ (mem_univ _),Pi.mul_apply,Equiv.Perm.mul_apply]

theorem average_pull (x : Fin (n+1) → ambient a E) (v : Fin (m+1) → Point n)
    (t : Choice I m) : average x (pullChoice v t) =
      average (fun j => average x (fun _ => v j)) t := by
  apply Describes.unique _ (average_spec _ _)
  apply (average_spec _ _).congr
  filter_upwards [(eventually_all_finite (finite_univ (α:=Fin (m+1)))).mpr
    (fun j _ => average_spec x (fun _ => v j))] with i hi
  intro z
  simp only [formula,pullChoice,mix_bary,hi _ (mem_univ _) z]

theorem average_select (x : Fin (n+1) → ambient a E) (v : Fin (m+1) → Fin (n+1))
    (t : Choice I m) :
    average x (pullChoice (corner ∘ v) t) = average (x ∘ v) t := by
  rw [average_pull]
  exact congrArg (fun l => average l t) (funext fun j => average_corner _ (v j))

end HaefligerThurston.ThinArray.Slit
