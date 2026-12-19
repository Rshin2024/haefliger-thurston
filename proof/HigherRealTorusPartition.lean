import HigherRealTorusCutoff

/-! A finite smooth periodic partition and cutoffs separating the
disjoint pieces occurring in the atlas argument. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase WeightedCE.Balls Set Metric
open scoped ContDiff

variable {ι I : Type} [Fintype ι] {b : Frame ι} {r : ℝ}

lemma region_single (z : I → Flat b) (i : I) (r : ℝ) :
    region z {i} r = closedBall (z i) r := by
  ext x;simp [WeightedCE.Balls.region]

lemma region_closed (z : I → Flat b) (K : Finset I) (r : ℝ) : IsClosed (region z K r) := by
  have he : region z K r = ⋃ i ∈ (K : Set I), closedBall (z i) r := by
    ext x; simp [WeightedCE.Balls.region]
  rw [he]
  exact K.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall

lemma separate [DecidableEq I] {z : I → Flat b} {i : I} {K : Finset I}
    (hr : 0 < r) (hi : i ∉ K) (h : Far z (insert i K) r) :
    ∃ f : Fun ι, Periodic b f.val ∧
      (∀ x, π b x ∈ region z {i} r → value x f = 1) ∧
      ∀ x, π b x ∈ region z K r → value x f = 0 := by
  obtain ⟨f,hf,h₁,h₀⟩ := cutoff (z i) (by linarith : r < 2*r)
  rw [region_single]
  refine ⟨f,hf,fun x hx => h₁ x (mem_closedBall.mp hx),?_⟩
  rintro x ⟨j,hj,hx⟩
  apply h₀
  have hne : i ≠ j := fun he => hi (he ▸ hj)
  have hd := h _ (Finset.mem_insert_self i K) _ (Finset.mem_insert_of_mem hj) hne
  linarith [dist_triangle_left (z i) (z j) (π b x)]

lemma radius_eq (r : ℝ) (n : ℕ) : radius r n = r * radius 1 n := by
  induction n with
  | zero => simp [radius]
  | succ n i => rw [radius,radius, i];ring

lemma choose_scale (b : Frame ι) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * radius δ n < rad b := by
  have h := radius_nonneg (by norm_num : (0:ℝ)<1) n
  have hr := rad_pos b
  refine ⟨rad b / (2*radius 1 n + 1),by positivity,?_⟩
  rw [radius_eq]
  field_simp
  linarith

structure Covering (b : Frame ι) (n m : ℕ) where
  δ : ℝ
  positive : 0 < δ
  small : 2*radius δ n < rad b
  c : Fin m → Flat b
  θ : Fin m → Fun ι
  per : ∀ i, Periodic b (θ i).val
  supp : ∀ i, θ i ∈ support b (closedBall (c i) δ)
  total : ∑ i, θ i = 1

set_option maxHeartbeats 460000 in
theorem covering (b : Frame ι) (n : ℕ) : ∃ m, Nonempty (Covering b n m) := by
  obtain ⟨δ,hδ,hsmall⟩ := choose_scale b n
  obtain ⟨m,z,hz⟩ := centers b (half_pos hδ)
  choose f hf h₁ h₀ using fun i => cutoff (z i) (half_lt_self hδ)
  let g : Fun ι := ∑ i, f i ^ 2
  have eg (x : Space ι) : value x g = ∑ i, (value x (f i))^2 := by simp [g]
  have hpos (x : Space ι) : 0 < value x g := by
    obtain ⟨i,hi⟩ := hz (π b x)
    rw [eg]
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨i,Finset.mem_univ _,by rw [h₁ i x hi.le];norm_num⟩
  have hg : Periodic b g.val := by
    intro v x
    change value (v.val+x) g = value x g
    rw [eg,eg]
    exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (hf i v x)
  let v : Fun ι := ⟨g.val⁻¹,(smooth g).inv (fun x => (hpos x).ne')⟩
  have hv (x) : value x v = (value x g)⁻¹ := rfl
  refine ⟨m,⟨⟨δ,hδ,hsmall,z,fun i => f i ^ 2 * v,?_,?_,?_⟩⟩⟩
  · intro i w x
    change value (w.val+x) (f i ^ 2*v) = value x (f i ^ 2*v)
    rw [map_mul,map_mul,map_pow,map_pow,hv,hv]
    have a : value (w.val+x) (f i) = value x (f i) := hf i w x
    have e : value (w.val+x) g = value x g := hg w x
    rw [a,e]
  · intro i
    apply support_of_closed isClosed_closedBall
    intro x hx
    change value x (f i ^ 2*v) = 0
    rw [map_mul,map_pow,h₀ i x (lt_of_not_ge (mt mem_closedBall.mpr hx)).le]
    norm_num
  · rw [← Finset.sum_mul]
    apply Subtype.ext;funext x
    change value x (g*v) = 1
    rw [map_mul,hv,mul_inv_cancel₀ (hpos x).ne']

end HaefligerThurston.TorusJets
