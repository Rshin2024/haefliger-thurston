import PathsSpectrum

/-!
# Actual bounded-ratio changes of coordinates

For each lifted vertex the data specifies mutually inverse continuous
linear maps. We decode the exponentials of the step functions directly,
so no choice of adapted basis is needed.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open Assembly.Frame Real
open scoped Classical

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : I → Space E} {vs : List (Space E)} {xs : List I}

abbrev Chart (I E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Vertex I (Space E)

def block (x : Chart I E) : Space E := sSup x.W

omit [FiniteDimensional ℝ E] in
lemma block_eq {x : Chart I E} {i : I} (e : x.W = lowers V i) : block x = V i := by
  rw [block,e]
  exact le_antisymm (sSup_le (fun _ a => a)) (le_sSup (show V i ∈ lowers V i from (le_refl (V i))))

def shrink (x : Chart I E) : End E := decode (fun U => exp (-x.log U))
def enlarge (x : Chart I E) : End E := decode (fun U => exp (x.log U))

def Realized (x : Chart I E) := ∃ vs, List.Pairwise (· ≤ ·) vs ∧ Step vs x.log

variable {x y : Chart I E}

lemma ratio_eq (a : vs.Pairwise (· ≤ ·)) (b : Step vs x.log) (c : Step vs y.log) :
    shrink y * enlarge x = decode (fun U => exp (x.log U - y.log U)) := by
  rw [shrink,enlarge,← decode_mul a (c.function (fun u => exp (-u))) (b.function exp)]
  congr 1
  ext U
  rw [Pi.mul_apply,← exp_add,add_comm,sub_eq_add_neg]

lemma shrink_enlarge (e : Realized x) : shrink x * enlarge x = 1 := by
  obtain ⟨vs,a,b⟩ := e
  rw [ratio_eq a b b]
  simp only [sub_self,exp_zero]
  exact decode_one

lemma enlarge_shrink (e : Realized x) : enlarge x * shrink x = 1 := by
  obtain ⟨vs,a,b⟩ := e
  rw [← shrink_enlarge (x:=x) ⟨vs,a,b⟩]
  rw [shrink,enlarge,← decode_mul a (b.function exp) (b.function (fun u => exp (-u))),
    ← decode_mul a (b.function (fun u => exp (-u))) (b.function exp),mul_comm]

def realize (e : Realized x) : E ≃L[ℝ] E where
  toFun := shrink x
  invFun := enlarge x
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := fun u => by
    rw [← mul_apply_eq_comp,enlarge_shrink e,one_apply_eq_self]
  right_inv := fun u => by
    rw [← mul_apply_eq_comp,shrink_enlarge e,one_apply_eq_self]
  continuous_toFun := (shrink x).continuous
  continuous_invFun := (enlarge x).continuous

def frame (x : Chart I E) : E ≃L[ℝ] E :=
  if h : Realized x then realize h else ContinuousLinearEquiv.refl ℝ E

lemma frame_to (e : Realized x) : (frame x).toContinuousLinearMap = shrink x := by
  rw [frame,dite_eq_left e];rfl

lemma frame_from (e : Realized x) : (frame x).symm.toContinuousLinearMap = enlarge x := by
  rw [frame,dite_eq_left e];rfl

lemma frame_apply (e : Realized x) (v : E) : frame x v = shrink x v :=
  DFunLike.congr_fun (frame_to e) v

lemma frame_inverse (e : Realized x) (v : E) : (frame x).symm v = enlarge x v :=
  DFunLike.congr_fun (frame_from e) v

def ratio (x y : Chart I E) := (frame x).symm.trans (frame y)

lemma ratio_bound (a : vs.Pairwise (· ≤ ·)) (b : Step vs x.log) (c : Step vs y.log)
    {r : ℝ} (e : ∀ U, x.log U-y.log U ≤ r) :
    ‖(ratio x y).toContinuousLinearMap‖ ≤ (2*(vs.length:ℝ)+1)*exp r := by
  change ‖(frame y).toContinuousLinearMap * (frame x).symm.toContinuousLinearMap‖ ≤ _
  rw [frame_to ⟨vs,a,c⟩,frame_from ⟨vs,a,b⟩,ratio_eq a b c]
  apply decode_bound a ((b.pair c (· - ·)).function exp)
  intro U
  rw [abs_of_pos (exp_pos _),exp_le_exp]
  exact e _

lemma frame_bound (a : vs.Pairwise (· ≤ ·)) (b : Step vs x.log)
    {r : ℝ} (e : ∀ U, 0 ≤ x.log U ∧ x.log U ≤ r) :
    ‖(frame x).toContinuousLinearMap‖ ≤ (2*(vs.length:ℝ)+1) ∧
    ‖(frame x).symm.toContinuousLinearMap‖ ≤ (2*(vs.length:ℝ)+1)*exp r := by
  rw [frame_to ⟨vs,a,b⟩,frame_from ⟨vs,a,b⟩,shrink,enlarge]
  constructor
  · rw [← mul_one (2*(vs.length:ℝ)+1)]
    apply decode_bound a (b.function (fun u => exp (-u)))
    intro U
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (e U).1
  · apply decode_bound a (b.function exp)
    intro U
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    exact (e U).2

lemma frame_fixed (a : vs.Pairwise (· ≤ ·)) (b : Step vs x.log)
    {U : Space E} (u : U ∈ vs) (e : ∀ B, ¬ B ≤ U → x.log B = 0) (z : E) :
    frame x z - z ∈ U ∧ (frame x).symm z - z ∈ U := by
  rw [frame_apply ⟨vs,a,b⟩,frame_inverse ⟨vs,a,b⟩,shrink,enlarge]
  exact ⟨supported a (b.function (fun u => exp (-u))) u (fun B h => by rw [e B h,neg_zero,exp_zero]) z,
    supported a (b.function exp) u (fun B h => by rw [e B h,exp_zero]) z⟩

end HaefligerThurston.Paths.Spectrum
