import PlusGermTravel
import PlusGermRetraction

/-!
# A simultaneous deformation of the two coordinates of the full path fiber

Use exactly the same choice of signs and weights on the germ point and
the first endpoint of the linear path. The terminal vertex never moves.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
open Filter ReadCut
variable {n : ℕ}

lemma travel_square (a : BGamma n) (F : Frame (normalBundle n a)) (s : I) :
    normalBundle n ((germIndices n).travel a F.M s) =
      (linearIndices n).travel (normalBundle n a) F.M s := by
  induction a using Quot.ind with
  | mk p =>
    obtain ⟨k,t,A⟩ := p
    obtain ⟨q,i,hi⟩ := exists_live (gamma (Model n)) ((gamma _).cell t A)
    have e := (germIndices n).travel_cell A (coherent_germ F) s hi
    have f := (linearIndices n).travel_cell (normalSimplex _ _ A) (coherent_linear F) s hi
    refine (congrArg (normalBundle n) e).trans (Eq.trans ?_ f.symm)
    let U := (germSystem n).adjust A i (F.M q)
    apply congrArg ((bar (G n)).cell (Duplicate.weights t U s))
    exact Subtype.ext (funext fun j => funext fun l =>
      (germSystem n).act_linear _ (Duplicate.lift U)
        (restrictΓ (Model n) Duplicate.old A) j l)

def germTrack (n : ℕ) : C(I × Framed n,BGamma n) where
  toFun p := (germIndices n).travel p.2.val.1 (initialFrame p.2).M p.1
  continuous_toFun := by
    refine (germIndices n).travel_cont (X:=I × Framed n)
      (z:=fun p => p.2.val.1) (M:=fun p => (initialFrame p.2).M)
      (by fun_prop) (fun p => coherent_germ _) ?_ continuous_fst
    intro p r hr
    have h : LiveAt r (path p.2 0) := by
      rw [path_zero]
      exact (live_normal _ _).mpr hr
    exact (continuous_snd.tendsto p).eventually (sign_stable _ _ _ h)

def lineTrack (n : ℕ) : C((I × Framed n) × I,BGL n) where
  toFun p := (linearIndices n).travel (path p.1.2 p.2) ((chosen p.1.2).F p.2).M p.1.1
  continuous_toFun := by
    let v (p : (I × Framed n) × I) := (p.1.2,p.2)
    have cv : Continuous v := continuous_fst.snd.prodMk continuous_snd
    refine (linearIndices n).travel_cont
      (z:=fun p => path (v p).1 (v p).2) (M:=fun p => ((chosen (v p).1).F (v p).2).M)
      ((path_cont _).comp cv) (fun _ => coherent_linear _) ?_ continuous_fst.fst
    intro p r h
    exact (cv.tendsto p).eventually (joint_sign h)

lemma track_zero (p : I × Framed n) :
    lineTrack n (p,0) = normalBundle n (germTrack n p) := by
  have he : (linearIndices n).travel (path p.2 0) ((chosen p.2).F 0).M p.1 =
      (linearIndices n).travel (normalBundle n p.2.val.1) (initialFrame p.2).M p.1 :=
    congrArg (fun z => (linearIndices n).travel z ((chosen p.2).F 0).M p.1) (path_zero p.2)
  exact he.trans (travel_square _ (initialFrame p.2) _).symm

lemma track_end (p : I × Framed n) : lineTrack n (p,1) = vertex n := by
  let M := ((chosen p.2).F 1).M
  have hm : (linearSystem n).Coherent (vertex n) M := by
    rw [← path_one p.2]
    exact coherent_linear _
  have hp (r : ℝ) (h : LiveAt r (vertex n)) : Positive (M r) :=
    agrees_end p.2 r (by rw [path_one]; exact h)
  exact (congrArg (fun z => (linearIndices n).travel z M p.1) (path_one p.2)).trans
    ((linearIndices n).travel_fixed (pole n) hm hp p.1)

lemma germTrack_fixed (z : Fiber n) (s : I) :
    germTrack n (s,forget n z) = (forget n z).val.1 :=
  (germIndices n).travel_fixed z.val.1 (coherent_germ (initialFrame (forget n z)))
    (fun r h => initial_positive z r ((live_normal _ _).mpr h)) s

lemma lineTrack_fixed (z : Fiber n) (s t : I) :
    lineTrack n ((s,forget n z),t) = path (forget n z) t :=
  (linearIndices n).travel_fixed (z.val.2 t) (coherent_linear ((chosen (forget n z)).F t))
    (positive_path z t) s

end HaefligerThurston.Geometric.Plus
