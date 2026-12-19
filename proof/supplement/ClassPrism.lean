import TransportTestPulse
import TransportTestModel
import Mathlib.Tactic.Abel

/-!
# Three tetrahedra bounding a nonzero transport square

This is a direct check of the example on page 8 of
"From local leaves to global transport". It uses the raw integral
boundary, with both endpoints restricted by the same affine map.
The three tetrahedra work in every positive fiber dimension.

* `disjoint_cycle` verifies the square directly from its edges.
* `three_tetrahedra` gives the integral equality before any smoothness tests.
* `example_filled` proves that the indicated cycle is nonzero and all
  its generators and those of the filling are valid smooth transports.
* `with_disjoint_balls` realizes the hypotheses by two nonconstant isotopies.

Only the transport definitions, affine restrictions, and elementary smooth
plot and bump lemmas are needed. The general filling theorem is not imported.

See the README for the reproducible build and the dependency checks.

-/

noncomputable section
namespace SmoothTransport.Prism

open Finsupp HaefligerThurston
open scoped ContDiff
open AffinePlot (Regular)
open SmoothTransport.Test (reindex valid_pull)

variable {n k m : ℕ}

/-! ## The free integral chain group -/

/-- The integral generator determined by a transport. -/
def atom (T : Data n k) : Chain n k := single T 1

lemma atom_smooth {T : Data n k} (h : Valid T) : Smooth (atom T) := by
  intro U hU
  exact ((mem_support_single U T (1 : ℤ)).mp hU).1.symm ▸ h

lemma smooth_sub {b c : Chain n k} (hb : Smooth b) (hc : Smooth c) :
    Smooth (b - c) := by
  classical
  intro T h
  exact (Finset.mem_union.mp (support_sub h)).elim (hb T) (hc T)

lemma smooth_add {b c : Chain n k} (hb : Smooth b) (hc : Smooth c) :
    Smooth (b + c) := by
  classical
  intro T h
  exact (Finset.mem_union.mp (support_add h)).elim (hb T) (hc T)

lemma atom_sub_ne {T U : Data n k} (h : T ≠ U) : atom T - atom U ≠ 0 := by
  intro e
  have a := DFunLike.congr_fun (sub_eq_zero.mp e) T
  rw [atom, atom, single_eq_same, single_eq_of_ne h] at a
  exact one_ne_zero a

/-! ## Smooth families and transport ratios -/

/-- A smooth compactly supported diffeomorphism of the Euclidean fiber. -/
abbrev Diffeo (n : ℕ) := Rapid.Diff (E n)

/-- An interval family is represented by a function on ℝ. Its values
outside [0, 1] only serve to witness regularity near the endpoints. -/
abbrev Family (n : ℕ) := ℝ → Diffeo n

/-- Smooth evaluation on a neighborhood of [0, 1], with one common support bound. -/
def SmoothFamily (Q : Family n) := Regular (Set.Icc (0 : ℝ) 1) Q

/-- Transport takes the ratio of two labels in destination-source order. -/
def ratio (f : Parameters k → Diffeo n) : Data n k :=
  fun a b x => (f b.val * (f a.val)⁻¹) • x

lemma ratio_valid {f : Parameters k → Diffeo n}
    (h : Regular (AffinePlot.domain k) f) : Valid (ratio f) := by
  let u := fun a : AffinePlot.Point k => f a.val
  have hu : AffinePlot.Admits u := ⟨f, h, fun _ => rfl⟩
  have e : ratio f = transport (AffinePlot.Plot.normalize u hu) := by
    funext a b x
    change (u b * (u a)⁻¹) • x =
      (u b * (u (AffinePlot.last k))⁻¹ * (u a * (u (AffinePlot.last k))⁻¹)⁻¹) • x
    rw [mul_inv_rev, inv_inv, ←mul_assoc, inv_mul_cancel_right]
  rw [e]
  exact valid _

/-! ## The square, checked edge by edge -/

/- The two actual maps Δ² → [0, 1]². In barycentric coordinates they
are (u₁+u₂, u₂) on ABC and (u₂, u₁+u₂) on ADC. -/

def abc (G H : Family n) (u : Parameters 2) := G (u 1 + u 2) * H (u 2)
def adc (G H : Family n) (u : Parameters 2) := G (u 2) * H (u 1 + u 2)

def cycle (G H : Family n) : Chain n 2 :=
  atom (ratio (abc G H)) - atom (ratio (adc G H))

lemma boundary_atom (T : Data n 2) : boundary 1 (atom T) =
    atom (face 0 T) - atom (face 1 T) + atom (face 2 T) := by
  rw [atom, boundary, linearCombination_single, one_smul, Fin.sum_univ_three]
  norm_num [atom, sub_eq_add_neg]

lemma edge_weight (i j : Fin 3) (u : Δ 1) :
    (stdSimplex.map i.succAbove u).val j =
      (if i.succAbove 0 = j then u.val 0 else 0) +
      (if i.succAbove 1 = j then u.val 1 else 0) := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove u.val j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]

lemma edge_right (f g : Parameters 2 → Diffeo n) (i j : Fin 3) (w : Diffeo n)
    (e : ∀ u : Δ 1, f (stdSimplex.map i.succAbove u).val =
      g (stdSimplex.map j.succAbove u).val * w) :
    face i (ratio f) = face j (ratio g) := by
  funext a b x
  unfold face ratio
  rw [e b, e a, mul_inv_rev, ←mul_assoc, mul_inv_cancel_right]

/-- For an arbitrary square only the commutation on its right side
is needed. In particular the assertion applies to commuting isotopies. -/
theorem cycle_closed (G H : Family n) (g₀ : G 0 = 1) (h₀ : H 0 = 1)
    (comm : ∀ t ∈ Set.Icc (0 : ℝ) 1, G 1 * H t = H t * G 1) :
    boundary 1 (cycle G H) = 0 := by
  have diagonal : face 1 (ratio (abc G H)) = face 1 (ratio (adc G H)) := by
    refine edge_right _ _ _ _ 1 ?_
    intro u
    simp only [abc, adc, edge_weight]
    simp +decide
  have horizontal : face 0 (ratio (adc G H)) = face 2 (ratio (abc G H)) := by
    refine edge_right _ _ _ _ (H 1) ?_
    intro u
    have hs : u.val 0 + u.val 1 = 1 := (Fin.sum_univ_two u.val).symm.trans u.property.2
    simp only [abc, adc, edge_weight]
    simp +decide [hs, h₀]
  have vertical : face 0 (ratio (abc G H)) = face 2 (ratio (adc G H)) := by
    refine edge_right _ _ _ _ (G 1) ?_
    intro u
    have hs : u.val 0 + u.val 1 = 1 := (Fin.sum_univ_two u.val).symm.trans u.property.2
    have hc := comm (u.val 1) ⟨u.property.1 _, stdSimplex.le_one u _⟩
    simp only [abc, adc, edge_weight]
    simp +decide [hs, g₀, hc]
  rw [cycle, map_sub, boundary_atom, boundary_atom, diagonal, horizontal, vertical]
  abel

/-- Evaluation at the first edge distinguishes the basis elements.
The unnormalized free abelian group remembers this difference. -/
theorem cycle_ne_zero {G H : Family n} (g₀ : G 0 = 1) (h₀ : H 0 = 1)
    (different : G 1 ≠ H 1) : cycle G H ≠ 0 := by
  apply atom_sub_ne
  intro same
  apply different
  apply FaithfulSMul.eq_of_smul_eq_smul (α := E n)
  intro x
  have e := congrFun (congrFun (congrFun same (stdSimplex.vertex 0))
    (stdSimplex.vertex 1)) x
  simpa +decide [ratio, abc, adc, stdSimplex.vertex, Pi.single_apply, g₀, h₀] using e

/-- Pull each smooth isotopy back by the two coordinate functions
of its affine parametrization of the triangle. -/
lemma cycle_smooth {G H : Family n} (hG : SmoothFamily G) (hH : SmoothFamily H) :
    Smooth (cycle G H) := by
  let a := fun w : Parameters 2 => w 1 + w 2
  let b := fun w : Parameters 2 => w 2
  have sa : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have sb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha : Set.MapsTo a (AffinePlot.domain 2) (Set.Icc (0 : ℝ) 1) := by
    intro w hw
    have hs : ∑ i : Fin 3, w i = 1 := hw.2
    rw [Fin.sum_univ_three] at hs
    exact ⟨add_nonneg (hw.1 _) (hw.1 _), by unfold a; linarith [hw.1 0]⟩
  have hb : Set.MapsTo b (AffinePlot.domain 2) (Set.Icc (0 : ℝ) 1) :=
    fun w hw => ⟨hw.1 _, stdSimplex.le_one (show Δ 2 from ⟨w, hw⟩) 2⟩
  exact smooth_sub
    (atom_smooth (ratio_valid ((hG.precomp sa ha).mul (hH.precomp sb hb))))
    (atom_smooth (ratio_valid ((hG.precomp sb hb).mul (hH.precomp sa ha))))

/-- The family fixes the exterior of one set throughout the interval. -/
def Supported (G : Family n) (A : Set (E n)) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∉ A, G t • x = x

/-- Disjoint supports give actual equality of the two products. -/
lemma commute_of_disjoint {G H : Family n} {A B : Set (E n)}
    (a : Supported G A) (b : Supported H B) (d : Disjoint A B)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G s * H t = H t * G s := by
  have one_fixed (x : E n) : G s • x = x ∨ H t • x = x := by
    by_cases e : x ∈ A
    · exact Or.inr (b t ht x (Set.disjoint_left.mp d e))
    exact Or.inl (a s hs x e)
  apply FaithfulSMul.eq_of_smul_eq_smul (α := E n)
  intro x
  rw [mul_smul, mul_smul]
  rcases one_fixed x with h | h
  · rw [h]
    rcases one_fixed (H t • x) with e | e
    · exact e
    have p : H t • x = x := MulAction.injective (H t) e
    rw [p, h]
  · rw [h]
    rcases one_fixed (G s • x) with e | e
    · have p : G s • x = x := MulAction.injective (G s) e
      rw [p, h]
    exact e.symm

/-- The first square on page 8, before specializing the first path. -/
theorem disjoint_cycle {G H : Family n} {A B : Set (E n)}
    (hG : SmoothFamily G) (hH : SmoothFamily H)
    (a : Supported G A) (b : Supported H B) (d : Disjoint A B)
    (g₀ : G 0 = 1) (h₀ : H 0 = 1) (different : G 1 ≠ H 1) :
    Smooth (cycle G H) ∧ cycle G H ≠ 0 ∧ boundary 1 (cycle G H) = 0 :=
  ⟨cycle_smooth hG hH, cycle_ne_zero g₀ h₀ different,
    cycle_closed G H g₀ h₀ (fun _ h =>
      commute_of_disjoint a b d (Set.right_mem_Icc.mpr zero_le_one) h)⟩

/-! ## The three oriented tetrahedra -/

/-- Restriction along an ordered list of vertices. -/
def bracket (T : Data n k) (v : Fin (m + 1) → Fin (k + 1)) : Chain n m :=
  atom (reindex v T)

lemma bracket_smooth {T : Data n k} (h : Valid T) (v : Fin (m + 1) → Fin (k + 1)) :
    Smooth (bracket T v) :=
  atom_smooth (valid_pull v ⟨T, h⟩)

lemma boundary_bracket (T : Data n k) (v : Fin (m + 2) → Fin (k + 1)) :
    boundary m (bracket T v) =
      ∑ i : Fin (m + 2), (-1 : ℤ)^i.val • bracket T (v ∘ i.succAbove) := by
  have restrict (i : Fin (m + 2)) :
      face i (reindex v T) = reindex (v ∘ i.succAbove) T := by
    funext a b
    unfold face reindex
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  rw [bracket, atom, boundary, linearCombination_single, one_smul]
  simp only [restrict, bracket, atom]

def triangle (T : Data n k) (a b c : Fin (k + 1)) : Chain n 2 :=
  bracket T ![a, b, c]

def tetra (T : Data n k) (a b c d : Fin (k + 1)) : Chain n 3 :=
  bracket T ![a, b, c, d]

lemma boundary_tetra (T : Data n k) (a b c d : Fin (k + 1)) :
    boundary 2 (tetra T a b c d) =
      triangle T b c d - triangle T a c d + triangle T a b d - triangle T a b c := by
  have e₀ : ![a, b, c, d] ∘ (0 : Fin 4).succAbove = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  have e₁ : ![a, b, c, d] ∘ (1 : Fin 4).succAbove = ![a, c, d] := by
    funext i; fin_cases i <;> rfl
  have e₂ : ![a, b, c, d] ∘ (2 : Fin 4).succAbove = ![a, b, d] := by
    funext i; fin_cases i <;> rfl
  have e₃ : ![a, b, c, d] ∘ (3 : Fin 4).succAbove = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [tetra, boundary_bracket, Fin.sum_univ_four, e₀, e₁, e₂, e₃]
  norm_num [triangle, sub_eq_add_neg]

/- The six formal vertices of Δ² × [0, 1] are numbered 2i+ε. -/
def filling (T : Data n 5) : Chain n 3 :=
  tetra T 0 1 3 5 - tetra T 0 2 3 5 + tetra T 0 2 4 5

def square (T : Data n 5) : Chain n 2 := triangle T 0 2 3 - triangle T 0 1 3

lemma filling_smooth {T : Data n 5} (h : Valid T) : Smooth (filling T) :=
  smooth_add (smooth_sub (bracket_smooth h _) (bracket_smooth h _)) (bracket_smooth h _)

lemma square_smooth {T : Data n 5} (h : Valid T) : Smooth (square T) :=
  smooth_sub (bracket_smooth h _) (bracket_smooth h _)

/-- The two internal faces cancel without any hypothesis on labels. -/
lemma outer_faces (T : Data n 5) :
    boundary 2 (filling T) = square T +
      (triangle T 1 3 5 - triangle T 0 2 4) +
      (triangle T 0 1 5 - triangle T 2 3 5) +
      (triangle T 2 4 5 - triangle T 0 4 5) := by
  rw [filling, map_add, map_sub, boundary_tetra, boundary_tetra, boundary_tetra, square]
  abel

/-! ## Pulling a label on the triangular prism back to Δ⁵ -/

/-- The square is the side over the edge 01 of Δ². For all six weights
the first two base coordinates are u₀=w₀+w₁ and u₁=w₂+w₃.
The interval coordinate is the sum of the odd weights. -/
def loopParameter (w : Parameters 5) := 4 * (w 0 + w 1) * (w 2 + w 3)
def height (w : Parameters 5) := w 1 + w 3 + w 5

lemma loop_range :
    Set.MapsTo loopParameter (AffinePlot.domain 5) (Set.Icc (0 : ℝ) 1) := by
  intro w hw
  have hs : ∑ i : Fin 6, w i = 1 := hw.2
  rw [Fin.sum_univ_six] at hs
  have h (i : Fin 6) : 0 ≤ w i := hw.1 i
  have a : 0 ≤ w 0 + w 1 := add_nonneg (h _) (h _)
  have b : 0 ≤ w 2 + w 3 := add_nonneg (h _) (h _)
  have c : w 0 + w 1 + (w 2 + w 3) ≤ 1 := by linarith [h 4, h 5]
  unfold loopParameter
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (w 0 + w 1 - (w 2 + w 3))]

lemma height_range :
    Set.MapsTo height (AffinePlot.domain 5) (Set.Icc (0 : ℝ) 1) := by
  intro w hw
  have hs : ∑ i : Fin 6, w i = 1 := hw.2
  rw [Fin.sum_univ_six] at hs
  have h (i : Fin 6) : 0 ≤ w i := hw.1 i
  exact ⟨add_nonneg (add_nonneg (h _) (h _)) (h _), by unfold height; linarith [h 0, h 2, h 4]⟩

def label (Q H : Family n) (w : Parameters 5) : Diffeo n :=
  Q (loopParameter w) * H (height w)

def prism (Q H : Family n) : Data n 5 := ratio (label Q H)

theorem prism_valid {Q H : Family n} (hQ : SmoothFamily Q) (hH : SmoothFamily H) :
    Valid (prism Q H) := by
  have s : ContDiff ℝ ∞ loopParameter := by unfold loopParameter; fun_prop
  have t : ContDiff ℝ ∞ height := by unfold height; fun_prop
  exact ratio_valid ((hQ.precomp s loop_range).mul (hH.precomp t height_range))

/-! ## The top, bottom and two cancelling sides -/

/-- Equal labels up to one common right multiplier give equal transports. -/
lemma triangle_right (f : Parameters 5 → Diffeo n)
    (a b c i j l : Fin 6) (w : Diffeo n)
    (e : ∀ u : Δ 2,
      f (stdSimplex.map ![a, b, c] u).val = f (stdSimplex.map ![i, j, l] u).val * w) :
    triangle (ratio f) a b c = triangle (ratio f) i j l := by
  unfold triangle bracket
  apply congrArg atom
  funext x y z
  unfold reindex ratio
  rw [e y, e x, mul_inv_rev, ←mul_assoc, mul_inv_cancel_right]

/-- Barycentric weight of a specified vertex on one of the triangles. -/
lemma weight (a b c i : Fin 6) (u : Δ 2) :
    (stdSimplex.map ![a, b, c] u).val i =
      (if a = i then u.val 0 else 0) +
      (if b = i then u.val 1 else 0) +
      (if c = i then u.val 2 else 0) := by
  change FunOnFinite.linearMap ℝ ℝ ![a, b, c] u.val i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  rfl

variable (Q H : Family n)

/-- The top and bottom labels differ by the fixed right factor H(0)⁻¹H(1). -/
lemma caps :
    triangle (prism Q H) 1 3 5 = triangle (prism Q H) 0 2 4 := by
  refine triangle_right _ _ _ _ _ _ _ ((H 0)⁻¹ * H 1) ?_
  intro u
  have hs : u.val 0 + u.val 1 + u.val 2 = 1 :=
    (Fin.sum_univ_three u.val).symm.trans u.property.2
  simp only [label, loopParameter, height, weight]
  simp +decide [hs, ←mul_assoc]

/-- The two sides over the edges 02 and 12 have exactly the same labels. -/
lemma sides_first :
    triangle (prism Q H) 0 1 5 = triangle (prism Q H) 2 3 5 := by
  refine triangle_right _ _ _ _ _ _ _ 1 ?_
  intro u
  simp only [label, loopParameter, height, weight]
  simp +decide

lemma sides_second :
    triangle (prism Q H) 2 4 5 = triangle (prism Q H) 0 4 5 := by
  refine triangle_right _ _ _ _ _ _ _ 1 ?_
  intro u
  simp only [label, loopParameter, height, weight]
  simp +decide

theorem prism_boundary :
    boundary 2 (filling (prism Q H)) = square (prism Q H) := by
  rw [outer_faces, caps Q H, sides_first Q H, sides_second Q H]
  simp

/-! ## The remaining side is the square -/

def loop (Q : Family n) (s : ℝ) := Q (4 * s * (1 - s))

lemma triangle_labels (f : Parameters 5 → Diffeo n) (a b c : Fin 6)
    (g : Parameters 2 → Diffeo n)
    (e : ∀ u : Δ 2, f (stdSimplex.map ![a, b, c] u).val = g u.val) :
    triangle (ratio f) a b c = atom (ratio g) := by
  unfold triangle bracket
  apply congrArg atom
  funext x y z
  unfold reindex ratio
  rw [e y, e x]

lemma square_abc :
    triangle (prism Q H) 0 2 3 = atom (ratio (abc (loop Q) H)) := by
  refine triangle_labels _ _ _ _ _ ?_
  intro u
  have hs : u.val 0 + u.val 1 + u.val 2 = 1 :=
    (Fin.sum_univ_three u.val).symm.trans u.property.2
  have h : 1 - (u.val 1 + u.val 2) = u.val 0 := by linarith
  simp only [label, loopParameter, height, weight, abc, loop]
  simp +decide [h]
  ring_nf

lemma square_adc :
    triangle (prism Q H) 0 1 3 = atom (ratio (adc (loop Q) H)) := by
  refine triangle_labels _ _ _ _ _ ?_
  intro u
  have hs : u.val 0 + u.val 1 + u.val 2 = 1 :=
    (Fin.sum_univ_three u.val).symm.trans u.property.2
  have h : 1 - u.val 2 = u.val 0 + u.val 1 := by linarith
  simp only [label, loopParameter, height, weight, adc, loop]
  simp +decide [h]
  ring_nf

/-- The explicit filling uses no commutativity between the two families. -/
theorem three_tetrahedra :
    boundary 2 (filling (prism Q H)) = cycle (loop Q) H := by
  rw [prism_boundary, square, square_abc, square_adc, cycle]

/-- The two triangles are a nonzero smooth integral cycle and the
three displayed smooth tetrahedra fill it. The identity holds even
when the ambient dimension is one. -/
theorem example_filled (hQ : SmoothFamily Q) (hH : SmoothFamily H)
    (q₀ : Q 0 = 1) (h₀ : H 0 = 1) (h₁ : H 1 ≠ 1) :
    let z := cycle (loop Q) H
    let b := filling (prism Q H)
    Smooth z ∧ z ≠ 0 ∧ boundary 1 z = 0 ∧ Smooth b ∧ boundary 2 b = z := by
  have v := prism_valid hQ hH
  have b := filling_smooth v
  have e := three_tetrahedra Q H
  refine ⟨?_, cycle_ne_zero (by simp [loop, q₀]) h₀ (by simpa [loop, q₀] using h₁.symm),
    ?_, b, e⟩
  · rw [←e, prism_boundary]
    exact square_smooth v
  · exact cycle_closed _ _ (by simp [loop, q₀]) h₀ (by intros; simp [loop, q₀])

/-! ## Two genuine isotopies in disjoint balls -/

open Set Metric

/-- A compactly supported bump centered at c, linear in the time
parameter. The spatial derivative bound makes every slice invertible
even on the larger interval (-2, 2). -/
theorem bump_family [NeZero n] (c : E n) :
    ∃ G : Family n, SmoothFamily G ∧ G 0 = 1 ∧ G 1 ≠ 1 ∧
      Supported G (closedBall c 2) := by
  obtain ⟨u, hu, nu, su, du⟩ := Test.bump (E n)
  let v := fun x : E n => u (x - c)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_id.sub contDiff_const)
  have sv (x : E n) (hx : 2 + ‖c‖ < ‖x‖) : v x = 0 :=
    su _ (by linarith [norm_sub_norm_le x c])
  have dv (x : E n) : ‖fderiv ℝ v x‖ ≤ 1/4 := by
    change ‖fderiv ℝ (u ∘ (fun y => id y - c)) x‖ ≤ 1/4
    rw [fderiv_comp _ (hu.differentiable (by simp) _) (differentiableAt_id.sub_const c),
      fderiv_sub_const, fderiv_id]
    exact du _
  let U := Ioo (-2 : ℝ) 2
  have has (t : ℝ) : ∃ g : Diffeo n, t ∈ U →
      Rapid.Inside g.val (2 + ‖c‖) ∧ ∀ x, g • x = x + t • v x := by
    by_cases ht : t ∈ U
    · have sm : ContDiff ℝ ∞ (t • v) := contDiff_const.smul hv
      have bound (x : E n) : ‖fderiv ℝ (t • v) x‖ ≤ 1/2 := by
        rw [fderiv_const_smul (hv.differentiable (by simp) _), norm_smul]
        have b : ‖t‖ < 2 := by rw [Real.norm_eq_abs, abs_lt]; exact ht
        exact (mul_le_mul b.le (dv x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
      obtain ⟨g, ig, eg⟩ := AffinePlot.single_shift sm
        (r:=2 + ‖c‖) (fun x h => by simp [sv x h]) bound
      exact ⟨g, fun _ => ⟨ig, eg⟩⟩
    exact ⟨1, fun h => False.elim (ht h)⟩
  choose G law using has
  have interval : Icc (0 : ℝ) 1 ⊆ U :=
    fun _ e => ⟨lt_of_lt_of_le (by norm_num) e.1, lt_of_le_of_lt e.2 (by norm_num)⟩
  have op : IsOpen U := isOpen_Ioo
  have start : G 0 = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := E n)
    intro x
    simp [(law _ (interval (left_mem_Icc.mpr zero_le_one))).2 x]
  refine ⟨G, ⟨2 + ‖c‖, U, op, interval, fun t ht => (law t ht).1, ?_⟩, start, ?_, ?_⟩
  · intro z hz
    have smooth : ContDiff ℝ ∞ (fun p : ℝ × E n => p.2 + p.1 • v p.2) :=
      contDiff_snd.add (contDiff_fst.smul (hv.comp contDiff_snd))
    apply smooth.contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (op.mem_nhds hz)] with w hw
    exact (law w.1 hw).2 w.2
  · intro e
    have h := (law 1 (interval (right_mem_Icc.mpr zero_le_one))).2 c
    rw [e, one_smul, one_smul] at h
    apply nu
    simpa [v] using (add_left_cancel (h.symm.trans (add_zero c).symm))
  intro t ht x hx
  have a : 2 < ‖x - c‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
  rw [(law t (interval ht)).2, show v x = 0 from su _ a, smul_zero, add_zero]

/-- The specialized first path remains disjoint from the second.
It returns to the identity, but at its midpoint it equals Q(1). -/
lemma loop_family {Q : Family n} {A : Set (E n)}
    (hQ : SmoothFamily Q) (a : Supported Q A) (q₀ : Q 0 = 1) (q₁ : Q 1 ≠ 1) :
    SmoothFamily (loop Q) ∧ Supported (loop Q) A ∧
      loop Q 0 = 1 ∧ loop Q 1 = 1 ∧ loop Q (1/2) ≠ 1 := by
  let r := fun t : ℝ => 4 * t * (1 - t)
  have sr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hr : Set.MapsTo r (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    rintro t ⟨h, k⟩
    unfold r
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr k), by nlinarith [sq_nonneg (2*t-1)]⟩
  refine ⟨hQ.precomp sr hr, fun t ht => a _ (hr ht), ?_⟩
  norm_num [loop, q₀, q₁]

/-- For every n ≥ 1 the example can be taken with both Q and H
nonconstant and with the disjoint compact supports in the exposition. -/
theorem with_disjoint_balls (n : ℕ) [NeZero n] :
    ∃ (Q H : Family n) (A B : Set (E n)),
      SmoothFamily Q ∧ SmoothFamily H ∧
      Q 0 = 1 ∧ H 0 = 1 ∧ Q 1 ≠ 1 ∧ H 1 ≠ 1 ∧
      IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧ Supported Q A ∧ Supported H B ∧
      SmoothFamily (loop Q) ∧ Supported (loop Q) A ∧
      loop Q 0 = 1 ∧ loop Q 1 = 1 ∧ loop Q (1/2) ≠ 1 ∧
      let z := cycle (loop Q) H
      let b := filling (prism Q H)
      Smooth z ∧ z ≠ 0 ∧ boundary 1 z = 0 ∧ Smooth b ∧ boundary 2 b = z := by
  obtain ⟨c, hc⟩ := exists_norm_eq (E n) (by norm_num : (0 : ℝ) ≤ 5)
  obtain ⟨Q, sQ, q₀, q₁, a⟩ := bump_family (0 : E n)
  obtain ⟨H, sH, h₀, h₁, b⟩ := bump_family c
  have separate : Disjoint (closedBall (0 : E n) 2) (closedBall c 2) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have d := dist_triangle (0 : E n) x c
    rw [dist_zero_left, hc] at d
    rw [mem_closedBall, dist_comm] at hx
    rw [mem_closedBall] at hy
    linarith
  obtain ⟨sl, al, l₀, l₁, lm⟩ := loop_family sQ a q₀ q₁
  exact ⟨Q, H, _, _, sQ, sH, q₀, h₀, q₁, h₁, isCompact_closedBall .., isCompact_closedBall ..,
    separate, a, b, sl, al, l₀, l₁, lm, example_filled Q H sQ sH q₀ h₀ h₁⟩

/-! ## Axiom checks -/

#print axioms disjoint_cycle
#print axioms three_tetrahedra
#print axioms example_filled
#print axioms with_disjoint_balls

end SmoothTransport.Prism

