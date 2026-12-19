import FourierVerticalDeep
/-!
# Moving a positive chamber margin between physical coordinates and rectangular tests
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

namespace Deep
variable {T : ℝ}

lemma from_inner (h : x∈region X.tag T δ) (d : 0<δ) : Deep X (δ/4) x := by
  obtain ⟨_,k,e⟩ := h
  let c := k.val
  have v (j : ι) (a : j∈X.reserved) :
      left X.anchor c j + δ/4 < x j ∧ x j < right X.anchor c j-δ/4 := by
    have b := e ⟨j,a⟩
    rw [frame,Slot.Boxes.value] at b
    change |coord X.anchor x j-midpoint X.anchor c j|+δ≤radius X.anchor c j at b
    rw [←le_sub_iff_add_le,abs_le,coord,Slot.Boxes.midpoint,radius] at b
    constructor <;> linarith [b.1,b.2]
  apply of_code (c:=c) (by positivity)
  constructor
  · intro i a
    have b := initial X.anchor c i
    have u := v i a
    change x i∈Set.Ioo (X.anchor i+(width X.N+δ/4)) (X.anchor i+1-(width X.N+δ/4))
    constructor <;> linarith [b.1,b.2,u.1,u.2]
  intro p
  have b := bounds X.anchor c (p:=p) rfl
  have u := v _ p.property.2
  change x p.val.1∈Set.Ioo (bottom c p+(width X.N+δ/4)) (bottom c p+1-(width X.N+δ/4))
  constructor <;> linarith [b.1,b.2,u.1,u.2]

lemma interior (h : Deep X δ x) (a : 0≤δ) :
    ∃ c : Key X.tag, ∀ j : X.reserved,
      |(frame X.tag x).2.1 j-midpoint X.anchor c.val j.val|+2*δ≤radius X.anchor c.val j.val := by
  obtain ⟨c,v⟩ := h.exists_code
  have u : x∈cell X.anchor (width X.N) c := by
    constructor
    · intro i e
      have y := v.1 _ e
      change X.anchor i+(width X.N+δ)<x i ∧ x i<X.anchor i+1-(width X.N+δ) at y
      constructor <;> linarith [y.1,y.2]
    intro p
    have y := v.2 p
    change bottom c p+(width X.N+δ)<x p.val.1 ∧ x p.val.1<bottom c p+1-(width X.N+δ) at y
    constructor <;> linarith [y.1,y.2]
  refine ⟨⟨c,x,u⟩,fun j => ?_⟩
  have g (i : ι) (e : i∈X.reserved) :
      left X.anchor c i+δ≤x i ∧ x i≤right X.anchor c i-δ := by
    have q := v.1 i e
    have b := v.2
    change ∀ p, x p.val.1∈Set.Ioo (bottom c p+(width X.N+δ))
      (bottom c p+1-(width X.N+δ)) at b
    change x i∈Set.Ioo (X.anchor i+(width X.N+δ)) (X.anchor i+1-(width X.N+δ)) at q
    constructor
    · rcases eq_left X.anchor c i with l|⟨p,rfl,l⟩
      · linarith [q.1]
      linarith [(b p).1]
    rcases eq_right X.anchor c i with l|⟨p,rfl,l⟩
    · linarith [q.2]
    linarith [(b p).2]
  have k := g _ j.property
  rw [frame,Slot.Boxes.value]
  change |coord X.anchor x j.val-midpoint X.anchor c j.val|+2*δ≤radius X.anchor c j.val
  rw [←le_sub_iff_add_le,abs_le,coord,Slot.Boxes.midpoint,radius]
  constructor <;> linarith [k.1,k.2]

lemma to_inner (h : Deep X δ x) (a : 0≤δ) (v : ‖frame X.tag x‖ ≤ T) :
    x∈region X.tag T (2*δ) := ⟨v,h.interior a⟩

lemma travel (h : Deep X δ x) (e : 0≤δ) (b : Link X Y) {y : Space ι}
    (u : ∀ j∈Y.reserved, |y j-Graph.Sheet.change X.anchor Y.anchor x j|≤X.gap-Y.gap) :
    Deep Y δ y := by
  let z := Graph.Sheet.change X.anchor Y.anchor x
  have m (j : ι) (a : j∈Y.reserved) : ¬ hit Y j (X.gap+δ) z := by
    intro k
    apply h.away j (b.reserve a)
    obtain ⟨l,t,q⟩ := k.left b
    exact ⟨l,t,by rw [←Graph.Sheet.preserve X.anchor Y.anchor x];exact q⟩
  constructor
  · intro j a
    have q : Graph.Sheet.index Y.anchor z j=0 :=
      (congrFun (Graph.Sheet.keeps ..) j).trans (h.index _ (b.reserve a))
    by_contra c
    apply m j a
    exact hit.first (Graph.Sheet.near_coordinate (x:=y j) (y:=z j) (fun d => c (d.trans q))
      ((abs_sub_comm ..).le.trans ((u j a).trans (by linarith [Y.gap_pos]))))
  intro j a k
  apply m _ a
  have v : |z j-y j|≤X.gap-Y.gap := (abs_sub_comm ..).le.trans (u j a)
  exact (k.move v).mono (by linarith)

end Deep

end HaefligerThurston.Fourier.Vertical
