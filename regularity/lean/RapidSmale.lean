import RapidDisk
import RapidCriterion

/-! Reduction to one ordinary disk via compactly supported conjugation.
The use of Smale's theorem is explicit as the SmaleDisk hypothesis. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Shifts
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric Set Topology

def unitPiece (h : SmaleDisk) : PlaneScale.Piece where
  H := collar
  top := diskBasis.topology
  tgroup := diskBasis.isTopologicalGroup
  shrink := h
  b := 1
  neighborhood m := by
    rw [show {x : collar | x.val ∈ PlaneScale.U 1 m} = disks m from
      Set.ext (fun x => (disks_iff m x).symm)]
    exact diskBasis.mem_nhds_one ⟨m,rfl⟩

lemma square_disk : ball (0:Plane) (1/2) ⊆ disk (1/2) := by
  rintro ⟨x,y⟩ h
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,
    abs_lt,abs_lt] at h
  change x^2 + y^2 ≤ 1/2
  nlinarith [mul_pos (sub_pos.mpr h.1.2) (sub_pos.mpr h.1.1),
    mul_pos (sub_pos.mpr h.2.2) (sub_pos.mpr h.2.1)]

theorem compress_pairs (s : Finset (PlaneGroup × PlaneGroup)) :
    ∃ g : PlaneGroup, ∀ a ∈ s,
      MulAut.conj g a.1 ∈ collar ∧ MulAut.conj g a.2 ∈ collar := by
  choose b hb using fun x : PlaneGroup => support x
  obtain ⟨r,hr⟩ := (s.finite_toSet.image (fun a => max (b a.1) (b a.2))).exists_le
  obtain ⟨g,hg⟩ := compress r (V:=ball (0:Plane) (1/2))
    isOpen_ball ⟨0,mem_ball_self (by norm_num)⟩
  have hx (u : PlaneGroup) (e : b u ≤ r) : MulAut.conj g u ∈ collar := by
    have hi := Inside.fixes (u:=u) ((hb u).enlarge e)
    exact ⟨1/2,by norm_num,(hi.image (g:=g)).mono (hg.mono_right square_disk).image_subset⟩
  refine ⟨g,fun a ha => ?_⟩
  have e : max (b a.1) (b a.2) ≤ r := hr _ ⟨a,ha,rfl⟩
  exact ⟨hx _ ((le_max_left _ _).trans e),hx _ ((le_max_right _ _).trans e)⟩

def pull {A G : Type} [Group G] [AddCommGroup A] (C : Cocycle G A) (a : MulAut G) :
    Cocycle G A where
  c x y := C.c (a x) (a y)
  left _ := by rw [map_one,C.left]
  right _ := by rw [map_one,C.right]
  law _ _ _ := by rw [map_mul,map_mul,C.law]

theorem disk_primitive {A : Type} [AddCommGroup A]
    (smale : SmaleDisk) (W : PlaneScale.Splitting) {b : ℕ} (h : Rewrites Plane b)
    (C : Cocycle PlaneGroup A) (s : Finset (PlaneGroup × PlaneGroup)) :
    ∃ f : PlaneGroup → A, ∀ a ∈ s, f (a.1*a.2) = f a.1 + f a.2 + C.c a.1 a.2 := by
  obtain ⟨B,e⟩ := plane_box W b
  obtain ⟨g,hg⟩ := compress_pairs s
  let α := MulAut.conj g
  obtain ⟨f,hf⟩ := (unitPiece smale).primitive W PlaneGroup (B.traces (evolution h B e))
    (pull C α.symm)
  refine ⟨f ∘ α,fun a ha => ?_⟩
  have u := hf (α a.1) (hg a ha).1 (α a.2) (hg a ha).2
  simp only [Function.comp_apply,map_mul]
  simpa only [pull,MulEquiv.symm_apply_apply] using u

open groupHomology
theorem disk_vanish (smale : SmaleDisk) (W : PlaneScale.Splitting)
    {b : ℕ} (h : Rewrites Plane b)
    (x : groupHomology (Rep.trivial ℤ PlaneGroup ℤ) 2) : x = 0 := by
  apply H2_induction_on (C:=fun a => a = 0) x
  intro v
  apply (H2π_eq_zero_iff v).mpr
  obtain ⟨f,hf⟩ := disk_primitive smale W h (Integral.universal PlaneGroup) v.val.support
  exact Integral.bounds_of_primitive v f hf

end HaefligerThurston.Rapid
