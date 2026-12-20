import HigherRealTorusFold

/-! Germ support on the quotient, and the support-controlled inverse
maps between periodic and Euclidean functions on a small ball. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Set Metric Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {b : Frame ι} {c : Space ι} {r R : ℝ}
  {S T : Set (Flat b)} {f g : Fun ι}

lemma same_fiber {Y : Type} {F : Space ι → Y} (h : Periodic b F)
    {x y : Space ι} (e : π b x = π b y) : F x = F y := by
  have hx := h ⟨x-y,(π_eq b).mp e⟩ y
  change F (x-y+y) = F y at hx
  rwa [sub_add_cancel] at hx

def support (b : Frame ι) (S : Set (Flat b)) : Ideal (Fun ι) where
  carrier := {f | ∀ x, π b x ∉ S → f.val =ᶠ[𝓝 x] (fun _ => 0)}
  zero_mem' := fun _ _ => EventuallyEq.rfl
  add_mem' := by
    intro f g hf hg x hx
    filter_upwards [hf x hx,hg x hx] with y hy hy'
    change f.val y + g.val y = 0
    rw [hy,hy',add_zero]
  smul_mem' := by
    intro a f hf x hx
    filter_upwards [hf x hx] with y hy
    change a.val y * f.val y = 0
    rw [hy,mul_zero]

lemma support_mono (h : S ⊆ T) : support b S ≤ support b T :=
  fun _ hf _ hx => hf _ (mt (fun hy => h hy) hx)

lemma off (hf : f ∈ support b S) {x : Space ι} (hx : π b x ∉ S) : f.val x = 0 :=
  (hf _ hx).self_of_nhds

lemma support_of_closed (hS : IsClosed S) (h : ∀ x, π b x ∉ S → f.val x = 0) :
    f ∈ support b S := by
  intro x hx
  filter_upwards [(continuous_π b).continuousAt.eventually (hS.isOpen_compl.mem_nhds hx)] with y hy
  exact h y hy

lemma support_stable [DecidableEq ι] (S : Set (Flat b)) :
    Jets.Stable (Smooth.chart ι) (support b S) := by
  intro i f hf x hx
  have he : f.val =ᶠ[𝓝 x] (fun _ => 0) := hf x hx
  filter_upwards [he.eventuallyEq_nhds] with y hy
  change fderiv ℝ f.val y (unit i) = 0
  rw [hy.fderiv_eq,fderiv_fun_const];rfl

lemma wrap_on (hr : 0 < r) (h : r < rad b) (hf : f ∈ disk c r)
    {x : Space ι} (hx : dist x c ≤ r) : (wrap b c hr h f).val x = f.val x := by
  rw [wrap_eq b c hr h hf]
  exact folded_on b c f rfl (hx.trans_lt h)

lemma wrap_mem (hr : 0 < r) (h : r < rad b) (hf : f ∈ disk c r) :
    wrap b c hr h f ∈ support b (closedBall (π b c) r) := by
  apply support_of_closed isClosed_closedBall
  intro x hx
  rw [wrap_eq b c hr h hf]
  exact folded_off b c f hf (lt_of_not_ge (mt mem_closedBall.mpr hx))

def read (b : Frame ι) (c : Space ι) (hr : 0 < r) (h : r < rad b) :
    Fun ι →ₗ[ℚ] Fun ι := LinearMap.mulLeft ℚ (mask b c hr h)

lemma read_on (hr : 0 < r) (h : r < rad b) (f : Fun ι) {x : Space ι}
    (hx : dist x c ≤ r) : (read b c hr h f).val x = f.val x := by
  change (mask b c hr h).val x * f.val x = _
  rw [mask,bump_on _ _ _ hx,one_mul]

lemma read_mem (hr : 0 < r) (h : r < rad b)
    (hf : f ∈ support b (closedBall (π b c) r)) : read b c hr h f ∈ disk c r := by
  intro x hx
  change (mask b c hr h).val x * f.val x = 0
  rcases lt_or_ge (dist x c) (rad b) with hd|hd
  · have he : π b x ∉ closedBall (π b c) r := by rw [mem_closedBall,small_dist b hd];exact not_le.mpr hx
    rw [off hf he,mul_zero]
  · rw [mask,bump_off _ _ _ (by linarith : (r+rad b)/2 ≤ dist x c),zero_mul]

lemma wrap_read (hr : 0 < r) (h : r < rad b)
    (hf : f ∈ support b (closedBall (π b c) r)) (hp : Periodic b f.val) :
    wrap b c hr h (read b c hr h f) = f := by
  apply Subtype.ext;funext x
  have he := read_mem hr h hf
  by_cases hx : π b x ∈ closedBall (π b c) r
  · obtain ⟨y,hy,hd⟩ := lift_closed b h (mem_closedBall.mp hx)
    rw [← same_fiber (wrap_periodic b c hr h _) hy,← same_fiber hp hy,wrap_on hr h he hd,
      read_on hr h f hd]
  · rw [off (wrap_mem hr h he) hx,off hf hx]

lemma read_wrap (hr : 0 < r) (h : r < rad b) (hf : f ∈ disk c r) :
    read b c hr h (wrap b c hr h f) = f := by
  apply Subtype.ext;funext x
  rcases le_or_gt (dist x c) r with e|e
  · rw [read_on hr h _ e,wrap_on hr h hf e]
  · exact (read_mem hr h (wrap_mem hr h hf) x e).trans (hf x e).symm

end HaefligerThurston.TorusJets
