import RapidScale
import AssemblySmooth

/-! Packing families of actual compactly supported diffeomorphisms.
Disjointness is required within each outer fiber only. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Assembly Filter Metric
open scoped ContDiff

variable {E I S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : I → ℝ} {v : S → ℝ} {x : I → Diff E} {s : I → S}
    {U : I → Set E}

def Decays.smooth (h : Decays w x) : Smooth.Uniform w (move ∘ x) where
  smooth i := smooth_move (x i)
  bound k := (h k).choose
  control k i p := (h k).choose_spec.2 i p k le_rfl
  rapid k := (h k).choose_spec.1

lemma of_smooth (h : Smooth.Uniform w (move ∘ x)) : Decays w x := by
  intro n
  induction n with
  | zero =>
    refine ⟨_,h.rapid 0,fun i p k hk => ?_⟩
    exact (show k=0 by omega).symm ▸ h.control 0 i p
  | succ n ih =>
    obtain ⟨a,ha,hx⟩ := ih
    refine ⟨_,rate_add ha (h.rapid (n+1)),fun i p k hk => ?_⟩
    by_cases he : k = n+1
    · rw [he]
      exact (h.control _ _ _).trans (le_add_of_nonneg_left ((hx i).nonneg))
    · exact (hx i p k (by omega)).trans (le_add_of_nonneg_right (h.nonneg _ _))

lemma plus_act (g : Diff E) : Smooth.act (move g) = act g := by
  funext p
  simp [Smooth.act,move]

lemma fix_inside (h : ∀ i, Fixes (U i) (x i)) :
    Smooth.inside U (move ∘ x) :=
  fun i p hp => sub_eq_zero.mpr (h i p hp)

lemma act_inverse (g : Diff E) :
    Function.LeftInverse (Smooth.act (move g)) (Smooth.act (move g⁻¹)) := by
  rw [plus_act,plus_act]
  exact fun p => smul_inv_smul _ _

structure Pack (s : I → S) (U : I → Set E) (x : I → Diff E) (y : S → Diff E) : Prop where
  chart : ∀ i, ∀ p ∈ U i, act (y (s i)) p = act (x i) p
  outside : ∀ o p, (∀ i, s i = o → p ∉ U i) → act (y o) p = p

lemma compact_range {r : ℝ} (h : ∀ i, U i ⊆ closedBall 0 r)
    {y : S → Diff E} (p : Pack s U x y) : ∀ o, Inside (y o).val r := by
  intro o
  apply Fixes.inside
  intro q hq
  exact p.outside _ _ fun i _ hi => hq (h _ hi)

def make (f g : E → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (left : Function.LeftInverse f g) (right : Function.LeftInverse g f)
    (r : ℝ) (bd : ∀ p, r < ‖p‖ → f p = p) : Diff E :=
  ⟨⟨f,g,right,left⟩,hf,hg,r,bd⟩

omit [NormedSpace ℝ E] in
lemma shift_zero {u : E → E} {p : E} (h : u p = 0) : Smooth.act u p = p :=
  (congrArg (p + ·) h).trans (add_zero p)

omit [NormedSpace ℝ E] in
lemma unshift (u : E → E) : Smooth.act u - id = u := by
  funext p
  simp [Smooth.act]

theorem assemble [CompleteSpace E] (g : Rates.Growth s w) (a : ∀ i, 0 ≤ w i)
    (l : ∀ i, v (s i) ≤ w i) (f : Both w x) (d : Smooth.separate s U)
    (h : ∀ i, Fixes (U i) (x i)) {r : ℝ} (b : ∀ i, U i ⊆ closedBall 0 r) :
    ∃ y : S → Diff E, Both v y ∧ Pack s U x y := by
  let u := move ∘ x
  let z := move ∘ x⁻¹
  have hu : Smooth.inside U u := fix_inside h
  have hz : Smooth.inside U z := fix_inside fun i => (h i).inv
  have left (i : I) : Function.LeftInverse (Smooth.act (u i)) (Smooth.act (z i)) :=
    act_inverse _
  have right (i : I) : Function.LeftInverse (Smooth.act (z i)) (Smooth.act (u i)) := by
    simpa only [z,u,Function.comp_apply,Pi.inv_apply,inv_inv] using act_inverse (x i)⁻¹
  obtain ⟨⟨F⟩,⟨G⟩,e⟩ := Smooth.diffeomorphisms g a l f.1.smooth f.2.smooth d hu hz left right
  have bd (o : S) (p : E) (hp : r < ‖p‖) : Smooth.act (Smooth.total s u o) p = p := by
    have hq : p ∉ closedBall (0:E) r := by simpa [mem_closedBall] using hp
    exact shift_zero (Smooth.outside hu o fun i _ hi => hq (b i hi))
  let y (o : S) := make _ _ (e o).1 (e o).2.1 (e o).2.2.1 (e o).2.2.2 r (bd o)
  have mov : move ∘ y = Smooth.total s u := funext fun _ => unshift _
  have inv : move ∘ y⁻¹ = Smooth.total s z := funext fun _ => unshift _
  refine ⟨y,⟨of_smooth (mov.symm ▸ F),of_smooth (inv.symm ▸ G)⟩,?_,?_⟩
  · intro i p hp
    change Smooth.act (Smooth.total s u (s i)) p = _
    unfold Smooth.act
    rw [Smooth.at_slot d hu i hp]
    exact congrFun (plus_act _) _
  · exact fun o p hp => shift_zero (Smooth.outside hu o hp)

end HaefligerThurston.Rapid
