import ThinPlotField

/-!
# Smooth rapid displacement extensions for families of simplices

The extension and all its estimates are global. Equality on a simplex
uses one finite discard, with no dependence on the parameter or the
spatial point. This convention allows arbitrary individual finite slots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {w v : Witness a} {m n : ℕ}
  {f g : I → Point n → E → E}

def Extension (w : Witness a) (f : I → Point n → E → E) :=
  ∃ u : I → Param n × E → E, Field w u ∧
    ∀ᶠ i in cofinite, ∀ t : Point n, ∀ x : E, u i (t.val,x) = f i t x

lemma Extension.congr (h : Extension w f) (e : f =ᶠ[cofinite] g) : Extension w g := by
  obtain ⟨u,hu,h⟩ := h
  refine ⟨u,hu,?_⟩
  filter_upwards [h,e] with i hi he
  rw [← he]
  exact hi

lemma Extension.relax (h : Extension w f) (e : v.val ≤ w.val) : Extension v f := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu.relax e,h⟩

lemma Extension.zero (w : Witness a) : Extension w (fun _ (_ : Point n) => (0:E → E)) :=
  ⟨_,Field.zero _,Eventually.of_forall (fun _ _ _ => rfl)⟩

lemma Extension.add (h : Extension w f) (k : Extension w g) :
    Extension w (fun i t => f i t + g i t) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨y,hy,k⟩ := k
  refine ⟨_,hu.add hy,?_⟩
  filter_upwards [h,k] with i hi hj
  intro t x
  rw [Pi.add_apply,Pi.add_apply,hi,hj]

lemma Extension.smul (h : Extension w f) {c : Param n → ℝ} (hc : ContDiff ℝ ∞ c) :
    Extension w (fun i t => c t.val • f i t) := by
  obtain ⟨u,hu,h⟩ := h
  refine ⟨_,hu.smul (scalar_cost hc),?_⟩
  filter_upwards [h] with i hi
  intro t x
  rw [parameterCut_one t,one_mul,hi,Pi.smul_apply]

lemma Extension.sum {J : Type} (s : Finset J) (u : J → I → Point n → E → E)
    (h : ∀ j ∈ s, Extension w (u j)) : Extension w (fun i t => ∑ j ∈ s, u j i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Extension.zero _
  | @insert j s he ih =>
    simp only [Finset.sum_insert he]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun _ hx => h _ (Finset.mem_insert_of_mem hx)))

lemma Extension.pull (h : Extension w f) (v : Fin (m+1) → Point n) :
    Extension w (fun i t => f i (bary v t)) := by
  obtain ⟨u,hu,h⟩ := h
  let L := (interpolate v).prodMap (ContinuousLinearMap.id ℝ E)
  refine ⟨_,hu.pre L,?_⟩
  filter_upwards [h] with i hi
  exact fun t x => hi (bary v t) x

lemma Extension.right (h : Extension w f) {u : I → Diff E} (hu : Decays w.val u) :
    Extension w (fun i t x => f i t (act (u i) x) + move (u i) x) := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨_,hy.right hu,?_⟩
  filter_upwards [he] with i hi
  intro t x
  rw [hi]

lemma Extension.constant {u : I → Diff E} (hu : Decays w.val u) :
    Extension w (fun i (_ : Point n) => move (u i)) := by
  have hf : Field w (fun i => move (u i)) := ⟨fun _ => smooth_move _,hu⟩
  exact ⟨_,hf.pre (ContinuousLinearMap.snd ℝ (Param n) E),Eventually.of_forall (fun _ _ _ => rfl)⟩

def Varying (w : Witness a) (p : I → Point n → Diff E) :=
  Extension w (fun i t => move (p i t))

variable {p : I → Point n → Diff E}

lemma Varying.right (h : Varying w p) {u : I → Diff E} (hu : Decays w.val u) :
    Varying w (fun i t => p i t * u i) := by
  have e (i t) : move (p i t * u i) = move (p i t) ∘ act (u i) + move (u i) := move_mul _ _
  unfold Varying
  simp_rw [e]
  exact Extension.right h hu

lemma Varying.pull (h : Varying w p) (v : Fin (m+1) → Point n) :
    Varying w (fun i t => p i (bary v t)) := Extension.pull h v

variable [ProperSpace E]

lemma Varying.slice (h : Varying w p) (t : I → Point n) : Both w.val (fun i => p i (t i)) := by
  obtain ⟨u,hu,he⟩ := h
  have hf := hu.slice (fun i => (t i).val)
  apply Decays.both _ w.diverge
  apply decays_of_eventual
  intro n
  obtain ⟨b,hb,hk⟩ := hf.norm n
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with i hi
  have e : (fun x => u i ((t i).val,x)) = move (p i (t i)) := funext (hi (t i))
  exact (e ▸ hk i : Size (move (p i (t i))) n (b i))

lemma Varying.normalized (h : Varying w p) (hp : ∀ i, Admits (p i)) :
    Varying w (fun i => (Plot.normalize _ (hp i)).val) :=
  h.right (h.slice (fun _ => AffinePlot.last n)).2

end HaefligerThurston.ThinArray
