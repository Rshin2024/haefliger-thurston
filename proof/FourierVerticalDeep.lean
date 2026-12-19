import FourierVerticalExecute
/-!
# Characterization of the physical chambers by period index and distance to the retained walls
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι}

open Graph

structure Deep (X : Stage ι I) (δ : ℝ) (x : Space ι) : Prop where
  index : ∀ j∈X.reserved, Sheet.index X.anchor x j=0
  away : ∀ j∈X.reserved, ¬hit X j (X.gap+δ) x

namespace Deep

lemma mono (b : Deep X δ x) (e : ε≤δ) : Deep X ε x :=
  ⟨b.index,fun j h a => b.away _ h (a.mono (by linarith))⟩

lemma basic (b : Deep X δ x) (h : j∈X.reserved) :
    X.anchor j ≤ x j ∧ x j < X.anchor j+1 := by
  have a := Int.floor_eq_iff.mp (b.index _ h)
  rw [Int.cast_zero] at a
  constructor <;> linarith [a.1,a.2]

lemma translated (b : Deep X δ x) (h : j∈X.reserved) {k : Cuts X.N}
    (e : (j,k)∈X.tag.walls) (m : ℤ) :
    X.gap+δ < |x j-Graph.center X.N k-m| := by
  by_contra! v
  exact b.away _ h ⟨k,e,x j-m,circle_sub ..,by rw [sub_right_comm];exact v⟩

lemma band (b : Deep X δ x) (h : j∈X.reserved) {k : Cuts X.N}
    (e : (j,k)∈X.tag.walls) :
    let a := Graph.center X.N k
    let l := (⌊x j-a⌋:ℝ)
    a+l+(X.gap+δ)<x j ∧ x j<a+l+1-(X.gap+δ) := by
  let a := Graph.center X.N k
  have u := Int.floor_le (x j-a)
  have v := Int.lt_floor_add_one (x j-a)
  have w := b.translated h e ⌊x j-a⌋
  have r := b.translated h e (⌊x j-a⌋+1)
  change X.gap+δ < |x j-a-_| at w r
  rw [abs_of_nonneg (by linarith)] at w
  rw [Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith)] at r
  change a+_+_<_ ∧ _<a+_+1-_
  constructor <;> linarith

lemma buffered (b : Deep X δ x) (h : j∈X.reserved) :
    X.anchor j+(X.gap+δ)<x j ∧ x j<X.anchor j+1-(X.gap+δ) := by
  have v := b.band h (X.covers _ trivial)
  change X.anchor j+(Sheet.index X.anchor x j:ℝ)+_<_ ∧
    _<X.anchor j+(Sheet.index X.anchor x j:ℝ)+1-_ at v
  rwa [b.index _ h,Int.cast_zero,add_zero] at v

lemma exists_code (b : Deep X δ x) :
    ∃ c : Code X.tag.walls X.reserved, x∈cell X.anchor (X.gap+δ) c := by
  have w (p : Probe X.tag.walls X.reserved) :
      ∃ r : Fin 3, (r.val:ℤ)-1=⌊x p.val.1-Graph.center X.N p.val.2⌋ := by
    have e := b.basic p.property.2
    have f : X.anchor p.val.1∈Set.Ioc (-1:ℝ) 0 := Color.primary X.tag _
    have u := Graph.range X.N p.val.2
    have v : (-1:ℤ)≤⌊x p.val.1-Graph.center X.N p.val.2⌋ := by
      rw [Int.le_floor];push_cast;linarith [e.1,f.1,u.2]
    have y : ⌊x p.val.1-Graph.center X.N p.val.2⌋<(2:ℤ) := by
      rw [Int.floor_lt];push_cast;linarith [e.2,f.2,u.1]
    exact ⟨⟨(⌊x p.val.1-Graph.center X.N p.val.2⌋+1).toNat,by omega⟩,by dsimp;omega⟩
  choose c e using w
  refine ⟨c,fun _ h => b.buffered h,fun p => ?_⟩
  have g := b.band p.property.2 p.property.1
  dsimp only at g
  rw [Set.mem_Ioo,bottom]
  rw [←e p] at g
  push_cast at g
  constructor <;> linarith [g.1,g.2]

lemma of_code {c : Code X.tag.walls X.reserved} (v : 0≤δ)
    (h : x∈cell X.anchor (X.gap+δ) c) : Deep X δ x := by
  constructor
  · intro i e
    have b := h.1 i e
    rw [Sheet.index,Int.floor_eq_iff,Int.cast_zero]
    constructor <;> linarith [b.1,b.2,X.gap_pos]
  intro i e
  rintro ⟨j,t,r,hr,m⟩
  let p : Probe X.tag.walls X.reserved := ⟨(i,j),t,e⟩
  have u := h.2 p
  change x i∈Set.Ioo (Graph.center X.N j+(↑(c p).val:ℝ)-1+(X.gap+δ))
    (Graph.center X.N j+↑(c p).val-1+1-(X.gap+δ)) at u
  obtain ⟨k,a⟩ := Graph.integers (x:=x i) hr.symm
  have q := abs_le.mp m
  by_cases l : k ≤ (c p).val-1
  · have w : (k:ℝ)≤(c p).val-1 := by exact_mod_cast l
    linarith [u.1,q.2]
  have w : ((c p).val:ℝ)≤k := by exact_mod_cast (show ((c p).val:ℤ)≤k by omega)
  linarith [u.2,q.1]

lemma room_iff : x∈X.room.total ↔ Deep X 0 x := by
  constructor
  · intro h
    obtain ⟨c,b⟩ := Set.mem_iUnion.mp h
    exact of_code (c:=c.val) le_rfl (by rw [add_zero];exact b)
  intro h
  obtain ⟨c,v⟩ := h.exists_code
  rw [add_zero] at v
  exact Set.mem_iUnion.mpr ⟨⟨c,x,v⟩,v⟩

end Deep

end HaefligerThurston.Fourier.Vertical
