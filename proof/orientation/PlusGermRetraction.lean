import PlusGermContinuity
import LiftFrame

/-!
# A continuous retraction onto the oriented framed fiber

The chosen individual frame lifts enter through their signs only.
This constructs a retraction on the whole path-space fiber.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
open Filter ReadCut
variable {n : ℕ}

def initialFrame (z : Framed n) : Frame (normalBundle n z.val.1) :=
  ((chosen z).F 0).rebase (path_zero z)

def base (n : ℕ) : C(Framed n,BGammaPlus n) where
  toFun z := orientGerm z.val.1 (initialFrame z)
  continuous_toFun := by
    refine (germSystem n).correct_cont (positiveOrigin n) (X:=Framed n)
      (z:=fun x : Framed n => x.val.1) (M:=fun x => (initialFrame x).M)
      (by fun_prop) (fun x => coherent_germ (initialFrame x)) ?_
    intro x r hr
    have h : LiveAt r (path x 0) := by
      rw [path_zero]
      exact (live_normal _ _).mpr hr
    exact sign_stable x 0 r h

def liftLine (n : ℕ) : C(Framed n × I,BGLPlus n) where
  toFun p := orientLinear (path p.1 p.2) ((chosen p.1).F p.2)
  continuous_toFun := by
    refine (linearSystem n).correct_cont (pole n) (X:=Framed n × I)
      (z:=fun p : Framed n × I => path p.1 p.2) (M:=fun p => ((chosen p.1).F p.2).M)
      (path_cont _) (fun p => coherent_linear _) ?_
    rintro ⟨x,s⟩ r h
    exact joint_sign h

lemma orient_rebase {a b : BGL n} (F : Frame a) (e : a = b) :
    orientLinear a F = orientLinear b (F.rebase e) := by cases e; rfl

lemma line_zero (z : Framed n) : liftLine n (z,0) = classifier n (base n z) :=
  (orient_rebase ((chosen z).F 0) (path_zero z)).trans
    (normal_correct z.val.1 (initialFrame z)).symm

lemma line_one (z : Framed n) : liftLine n (z,1) = pole n :=
  orientLinear_fixed ((chosen z).F 1) (pole n) (path_one z) (agrees_end z)

def retract (n : ℕ) : C(Framed n,Fiber n) where
  toFun z := ⟨(base n z,(liftLine n).curry z),line_zero z,line_one z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (base n).continuous.prodMk (liftLine n).curry.continuous

lemma initial_positive (z : Fiber n) : AllPositive (initialFrame (forget n z)) := by
  intro r hr
  have h : LiveAt r (path (forget n z) 0) := by rw [path_zero]; exact hr
  exact positive_path z 0 r h

lemma retract_forget (z : Fiber n) : retract n (forget n z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · exact orientGerm_fixed (initialFrame (forget n z)) z.val.1 rfl (initial_positive z)
  apply ContinuousMap.ext
  intro t
  exact orientLinear_fixed ((chosen (forget n z)).F t) (z.val.2 t) rfl (positive_path z t)

theorem embedding (n : ℕ) : Topology.IsEmbedding (forget n) := by
  apply Topology.IsEmbedding.of_comp (forget n).continuous (retract n).continuous
  have e : retract n ∘ forget n = id := funext retract_forget
  rw [e]
  exact .id

lemma retract_point (n : ℕ) : retract n (basepoint n) = point n :=
  retract_forget (point n)

end HaefligerThurston.Geometric.Plus
