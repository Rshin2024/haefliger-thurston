import Range.BRestrict
import Range.BPartition
import TransportCore.PlaceAWBinary

/-! # Binary assembly on complementary clopen carriers -/
noncomputable section
namespace HTRange

open FiniteTransport Critical.Component Critical.Shift Equiv
open FiniteOrderTools.Placement.Linear

variable {n r k m : ℕ} {M : Marks} {U W : Set (E n)}

private theorem splice_support (x : XObj n r W k) (s : Δ k) :
    Supported W (x.val.val s) := by
  obtain ⟨_,_,h,hx⟩ := x.property
  exact (hx s).mono h

private theorem splice_support_compl (x : XObj n r (U \ W) k) (s : Δ k) :
    Supported Wᶜ (x.val.val s) :=
  (splice_support x s).mono (fun _ ha => ha.2)

private theorem splice_comm {f g : Perm (E n)} (hf : Supported W f) (hg : Supported Wᶜ g) :
    f * g = g * f := by
  apply Equiv.ext
  intro a
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases ha : a ∈ W
  · rw [hg a (fun h => h ha),hg _ (fun h => h (hf.maps ha))]
  · rw [hf _ (hg.maps ha),hf _ ha]

namespace XObj

/-- Pointwise product with compact support in the union of the given supports. -/
def splice (x : XObj n r W k) (y : XObj n r (U \ W) k) (h : Split U W) :
    XObj n r U k := by
  refine ⟨⟨fun s => x.val.val s * y.val.val s,x.val.regular.mul y.val.regular,?_⟩,?_⟩
  · rw [x.val.start,y.val.start,mul_one]
  · obtain ⟨K,hK,hKW,hx⟩ := x.property
    obtain ⟨L,hL,hLU,hy⟩ := y.property
    exact ⟨K ∪ L,hK.union hL,Set.union_subset (hKW.trans h.sub)
      (fun _ ha => (hLU ha).1),fun s =>
        ((hx s).mono Set.subset_union_left).mul ((hy s).mono Set.subset_union_right)⟩

theorem splice_val (x : XObj n r W k) (y : XObj n r (U \ W) k) (h : Split U W)
    (s : Δ k) : (x.splice y h).val.val s = x.val.val s * y.val.val s := rfl

theorem splice_in (x : XObj n r W k) (y : XObj n r (U \ W) k) (h : Split U W)
    (s : Δ k) {a : E n} (ha : a ∈ W) :
    (x.splice y h).val.val s a = x.val.val s a := by
  rw [splice_val,Perm.mul_apply,splice_support_compl y s a (fun e => e ha)]

theorem splice_out (x : XObj n r W k) (y : XObj n r (U \ W) k) (h : Split U W)
    (s : Δ k) {a : E n} (ha : a ∉ W) :
    (x.splice y h).val.val s a = y.val.val s a := by
  rw [splice_val,Perm.mul_apply,splice_support x s _ ((splice_support_compl y s).maps ha)]

theorem splice_base (h : Split U W) :
    (xBase n r W k).splice (xBase n r (U \ W) k) h = xBase n r U k := by
  apply XObj.ext
  intro s
  exact mul_one (1 : Perm (E n))

private theorem splice_ratio (x : XObj n r W k) (y : XObj n r (U \ W) k)
    (h : Split U W) (s t : Δ k) :
    (x.splice y h).val.val s * ((x.splice y h).val.val t)⁻¹ =
      x.val.val s * (x.val.val t)⁻¹ * (y.val.val s * (y.val.val t)⁻¹) := by
  have hc := splice_comm (splice_support x t).inv
    ((splice_support_compl y s).mul (splice_support_compl y t).inv)
  rw [splice_val,splice_val,mul_inv_rev,mul_assoc,← mul_assoc (y.val.val s),← hc]
  rw [mul_assoc]

end XObj

theorem XObj.splice_pull (x : XObj n r W k) (y : XObj n r (U \ W) k) (h : Split U W)
    (u : Fin (m+1) → Fin (k+1)) :
    (x.splice y h).pull u = (x.pull u).splice (y.pull u) h := by
  apply XObj.ext
  intro s
  exact XObj.splice_ratio x y h (stdSimplex.map u s) (stdSimplex.map u (origin m))

namespace YObj

/-- On each of the two regions all coordinates are read from the same tuple. -/
def splice (x : YObj n r M W k) (y : YObj n r M (U \ W) k) (h : Split U W) :
    YObj n r M U k where
  base := x.base.splice y.base h
  entry i l := (x.entry i l).splice (y.entry i l) h
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro a hai haj
    by_cases ha : a ∈ W
    · simp only [moved,Set.mem_ofPred_eq,XObj.splice_in _ _ h _ ha] at hai haj
      exact Set.disjoint_left.mp (x.disjoint hij) hai haj
    · simp only [moved,Set.mem_ofPred_eq,XObj.splice_out _ _ h _ ha] at hai haj
      exact Set.disjoint_left.mp (y.disjoint hij) hai haj

theorem splice_base (h : Split U W) :
    (yBase n r M W k).splice (yBase n r M (U \ W) k) h = yBase n r M U k :=
  YObj.ext (XObj.splice_base h) (fun _ _ => XObj.splice_base h)

theorem splice_pull (x : YObj n r M W k) (y : YObj n r M (U \ W) k) (h : Split U W)
    (u : Fin (m+1) → Fin (k+1)) :
    (x.splice y h).pull u = (x.pull u).splice (y.pull u) h :=
  YObj.ext (x.base.splice_pull y.base h u)
    (fun i l => (x.entry i l).splice_pull (y.entry i l) h u)

theorem splice_w (x : YObj n r M W k) (y : YObj n r M (U \ W) k) (h : Split U W)
    (i : M.B) (l : Fin (M.len i)) (s : Δ k) :
    (x.splice y h).w i l s = x.w i l s * y.w i l s := by
  have hc := splice_comm
    ((splice_support x.base s).inv.mul (splice_support (x.entry i l) s))
    (splice_support_compl y.base s).inv
  change (x.base.val.val s * y.base.val.val s)⁻¹ *
      ((x.entry i l).val.val s * (y.entry i l).val.val s) =
      ((x.base.val.val s)⁻¹ * (x.entry i l).val.val s) *
      ((y.base.val.val s)⁻¹ * (y.entry i l).val.val s)
  rw [mul_inv_rev,← mul_assoc,mul_assoc _ _ ((x.entry i l).val.val s),← hc,mul_assoc]

theorem Same.splice {x x' : YObj n r M W k} {y y' : YObj n r M (U \ W) k}
    (hx : x.Same x') (hy : y.Same y') (h : Split U W) :
    (x.splice y h).Same (x'.splice y' h) := by
  constructor
  · intro i l s
    rw [splice_w,splice_w,hx.1,hy.1]
  · rintro s a ⟨i,l,t,ha⟩
    change ((x.entry i l).splice (y.entry i l) h).val.val t a ≠
      (x.base.splice y.base h).val.val t a at ha
    change (x.base.splice y.base h).val.val s a = (x'.base.splice y'.base h).val.val s a
    by_cases hw : a ∈ W
    · rw [XObj.splice_in _ _ _ _ hw,XObj.splice_in _ _ _ _ hw] at ha ⊢
      exact hx.2 s ⟨i,l,t,ha⟩
    · rw [XObj.splice_out _ _ _ _ hw,XObj.splice_out _ _ _ _ hw] at ha ⊢
      exact hy.2 s ⟨i,l,t,ha⟩

end YObj

def zSplice (h : Split U W) (x : ZObj n r M W k) (y : ZObj n r M (U \ W) k) :
    ZObj n r M U k :=
  Quotient.lift₂ (fun a b => (a.splice b h).cls)
    (fun _ _ _ _ ha hb => YObj.cls_eq.mpr (YObj.Same.splice ha hb h)) x y

theorem zSplice_cls (h : Split U W) (x : YObj n r M W k) (y : YObj n r M (U \ W) k) :
    zSplice h x.cls y.cls = (x.splice y h).cls := rfl

def zPairing (n r : ℕ) (M : Marks) {U W : Set (E n)} (h : Split U W) :
    Pairing (Z n r M W) (Z n r M (U \ W)) (Z n r M U) where
  pair := zSplice h
  based _ := congrArg YObj.cls (YObj.splice_base h)
  natural x y u := by
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact congrArg YObj.cls (a.splice_pull b h u)

theorem XObj.splice_restrict (x : XObj n r U k) (h : Split U W) :
    (x.restrict h).splice (x.restrict h.compl) h = x := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ W
  · rw [splice_in _ _ _ _ ha,x.restrict_in h s ha]
  rw [splice_out _ _ _ _ ha]
  by_cases hu : a ∈ U
  · exact x.restrict_in h.compl s ⟨hu,ha⟩
  rw [x.restrict_out h.compl s (fun e => hu e.1),splice_support x s a hu]

theorem YObj.splice_restrict (x : YObj n r M U k) (h : Split U W) :
    (x.restrict h).splice (x.restrict h.compl) h = x :=
  YObj.ext (x.base.splice_restrict h) (fun i l => (x.entry i l).splice_restrict h)

theorem XObj.restrict_splice_left (x : XObj n r W k) (y : XObj n r (U \ W) k)
    (h : Split U W) : (x.splice y h).restrict h = x := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ W
  · rw [restrict_in _ _ _ ha,splice_in _ _ _ _ ha]
  rw [restrict_out _ _ _ ha,splice_support x s a ha]

theorem XObj.restrict_splice_right (x : XObj n r W k) (y : XObj n r (U \ W) k)
    (h : Split U W) : (x.splice y h).restrict h.compl = y := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ U \ W
  · rw [restrict_in _ _ _ ha,splice_out _ _ _ _ ha.2]
  rw [restrict_out _ _ _ ha,splice_support y s a ha]

theorem YObj.restrict_splice_left (x : YObj n r M W k) (y : YObj n r M (U \ W) k)
    (h : Split U W) : (x.splice y h).restrict h = x :=
  YObj.ext (x.base.restrict_splice_left y.base h)
    (fun i l => (x.entry i l).restrict_splice_left (y.entry i l) h)

theorem YObj.restrict_splice_right (x : YObj n r M W k) (y : YObj n r M (U \ W) k)
    (h : Split U W) : (x.splice y h).restrict h.compl = y :=
  YObj.ext (x.base.restrict_splice_right y.base h)
    (fun i l => (x.entry i l).restrict_splice_right (y.entry i l) h)

theorem zRestrict_zSplice_left (h : Split U W) (x : ZObj n r M W k)
    (y : ZObj n r M (U \ W) k) : (zRestrict n r M h).f (zSplice h x y) = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact congrArg YObj.cls (a.restrict_splice_left b h)

theorem zRestrict_zSplice_right (h : Split U W) (x : ZObj n r M W k)
    (y : ZObj n r M (U \ W) k) : (zRestrict n r M h.compl).f (zSplice h x y) = y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact congrArg YObj.cls (a.restrict_splice_right b h)

/-- Restrict to each carrier and recover the original by the based pairing. -/
def zBinary (n r : ℕ) (M : Marks) {U W : Set (E n)} (h : Split U W) :
    Binary (Z n r M W) (Z n r M (U \ W)) (Z n r M U) where
  mix := zPairing n r M h
  first := zRestrict n r M h
  second := zRestrict n r M h.compl
  reconstruct x := by
    induction x using Quotient.inductionOn with
    | _ y => exact congrArg YObj.cls (y.splice_restrict h)

theorem XObj.splice_left (x : XObj n r W k) (h : Split U W) :
    x.splice (xBase n r (U \ W) k) h = x.incl h.sub := by
  apply XObj.ext
  intro s
  exact mul_one (x.val.val s)

theorem XObj.splice_right (y : XObj n r (U \ W) k) (h : Split U W) :
    (xBase n r W k).splice y h = y.incl h.compl.sub := by
  apply XObj.ext
  intro s
  exact one_mul (y.val.val s)

theorem YObj.splice_left (x : YObj n r M W k) (h : Split U W) :
    x.splice (yBase n r M (U \ W) k) h = x.incl h.sub :=
  YObj.ext (x.base.splice_left h) (fun i l => (x.entry i l).splice_left h)

theorem YObj.splice_right (y : YObj n r M (U \ W) k) (h : Split U W) :
    (yBase n r M W k).splice y h = y.incl h.compl.sub :=
  YObj.ext (y.base.splice_right h) (fun i l => (y.entry i l).splice_right h)

private theorem splice_map_ext {A B : Model} {F G : Model.Map A B}
    (h : ∀ k (x : A.obj k), F.f x = G.f x) : F = G := by
  cases F with
  | mk f _ _ =>
    cases G with
    | mk g _ _ =>
      have e : @f = @g := by
        funext k x
        exact h k x
      cases e
      rfl

theorem zBinary_left (n r : ℕ) (M : Marks) {U W : Set (E n)} (h : Split U W) :
    (zBinary n r M h).left = zKeep n r M h := by
  apply splice_map_ext
  intro k x
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls ((y.restrict h).splice_left h)

theorem zBinary_right (n r : ℕ) (M : Marks) {U W : Set (E n)} (h : Split U W) :
    (zBinary n r M h).right = zKeep n r M h.compl := by
  apply splice_map_ext
  intro k x
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls ((y.restrict h.compl).splice_right h)

end HTRange
