import Orbit.BFacesSuffix
import Orbit.BTelescope
import Orbit.BSummable

/-! The alternating boundary of the determinant cup after aligning the endpoints. -/
noncomputable section
namespace HTOrbit.B.Test

variable {d : Shape} {G : Type} [Group G] {F : I d → G} {flatG : G → Prop}
    (T : Test (d := d) F flatG)

private def incAt (b : Fin (d.p+1) → G) (x : T.Q) (i : I d) (a : ℕ) : Tensor d :=
  T.W (suffix b a) i x - T.W (suffix b (a+1)) i x

private theorem entries_face (b : Fin (d.p+1) → G) (j : Fin (d.p+2))
    (x : T.Q) (i : I d) :
    T.W (suffix (M.face j b) i.val * faceTail b j) i x -
      T.W (suffix (M.face j b) (i.val+1) * faceTail b j) i x =
    if j.val ≤ i.val then T.incAt b x i (i.val+1)
    else if j.val = i.val+1 then T.incAt b x i i.val + T.incAt b x i (i.val+1)
    else T.incAt b x i i.val := by
  rw [suffix_face b j i.val i.isLt.le, suffix_face b j (i.val+1) i.isLt]
  by_cases hj : j.val ≤ i.val
  · have hj' : j.val ≤ i.val+1 := by omega
    simp only [ite_eq_left hj, ite_eq_left hj', incAt]
  by_cases hs : j.val = i.val+1
  · rw [ite_eq_right hj, ite_eq_left hs.le, ite_eq_right hj, ite_eq_left hs]
    unfold incAt
    abel
  · have hj' : ¬j.val ≤ i.val+1 := by omega
    simp only [ite_eq_right hj, ite_eq_right hj', ite_eq_right hs, incAt]

private theorem transport_diff
    (hsub : ∀ (A : Matrix d) (v w : Tensor d),
      transport A (v-w) = transport A v - transport A w)
    (x : T.Q) (g k h : G) (i : I d) :
    transport (T.A h x) (T.W g i (T.ρ h x) - T.W k i (T.ρ h x)) =
      T.W (g*h) i x - T.W (k*h) i x := by
  rw [hsub, T.law, T.law, add_sub_add_left_eq_sub]

theorem term_face_of_transport
    (hsub : ∀ (A : Matrix d) (v w : Tensor d),
      transport A (v-w) = transport A v - transport A w)
    (hdet : ∀ (A : Matrix d), 0 < A.det → ∀ v : I d → Tensor d,
      detCup (fun i => transport A (v i)) = detCup v)
    (b : Fin (d.p+1) → G) (x : T.Q) :
    (∑ j : Fin (d.p+2), (-1:ℝ)^j.val * T.term (M.face j b) (T.ρ (faceTail b j) x)) = 0 := by
  refine Eq.trans ?_ (cup_telescope (d := d)
    (fun i => T.incAt b x i i.val) (fun i => T.incAt b x i (i.val+1)))
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg ((-1:ℝ)^j.val * ·)
  unfold term
  rw [← hdet _ (T.pos (faceTail b j) x)]
  apply congrArg (detCup (d := d))
  funext i
  rw [T.transport_diff hsub]
  exact T.entries_face b j x i

theorem sum_reindexed {X ι : Type} [Fintype ι]
    (c : ι → ℝ) (f : ι → X → ℝ) (e : ι → Equiv.Perm X)
    (hs : ∀ j, Summable (f j))
    (hz : ∀ x, ∑ j, c j * f j (e j x) = 0) :
    (∑ j, c j * ∑' x, f j x) = 0 := by
  have h (j : ι) : HasSum (fun x => c j * f j (e j x)) (c j * ∑' x, f j x) := by
    have he := (e j).hasSum_iff.mpr (hs j).hasSum
    exact he.mul_left (c j)
  have hg := hasSum_sum (s := Finset.univ) (f := fun j x => c j * f j (e j x))
    (a := fun j => c j * ∑' x, f j x) (fun j _ => h j)
  simpa only [hz,tsum_zero] using hg.tsum_eq.symm

end HTOrbit.B.Test
