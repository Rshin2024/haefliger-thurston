import FourierCenterBounds
/-!
# Rectangle, reassembly and base-face estimates

The estimates use only pairwise field variation and the linear
Fourier controls. They do not assume a smallness bound on the
individual reference values or on their intermediate translates.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N k : ℕ}
  {t h R B : ℝ} {S : Set (Space ι)}
  (b : UpperBlock ι H n)

variable {x y u v : High ι H n} {a c d : Low ι H n} {z w : b.space}

lemma central_sum (p : Vertex N t h B S (inject b z) (inject b w))
    (q : Vertex N t h R S x y) :
    Vertex N t h (B+R) S (inject b z * x) (inject b w * y) := by
  refine ⟨supported_mul p.1 q.1,supported_mul p.2.1 q.2.1,?_,?_,?_⟩
  · intro i j hj
    rw [add_jet,table,Pi.add_apply]
    exact cut_add ((inject b z).valid.regular j).smooth.continuous (x.valid.regular j).smooth.continuous
      (p.2.2.left i j hj) (q.2.2.left i j hj)
  · intro i j hj
    rw [add_jet,table,Pi.add_apply]
    exact cut_add ((inject b w).valid.regular j).smooth.continuous (y.valid.regular j).smooth.continuous
      (p.2.2.right i j hj) (q.2.2.right i j hj)
  · intro f
    rw [field_add,field_add,Pi.add_apply,Pi.add_apply,add_sub_add_comm,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (p.2.2.near f) (q.2.2.near f))

def restoredCost (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) (B R : ℝ) :=
  loss ι (Stage.topRadius H (n+1))*B + sectionCost n R

theorem restore_pair (ht : 0<t) (hr : 0≤R) (hb : 0≤B) (hh : 0≤h) (hn : n+2≤N)
    (p : NearTop b N t h B S z w)
    (q : Vertex N t h R S a c) (l : Vertex N t h R S a d) :
    Vertex N t h (restoredCost ι H n B R) S (restore b t z a c) (restore b t w a d) := by
  rw [restore,restore,restored,restored]
  exact central_sum b (inject_vertex b ht hb p) (section_pair ht hr hh hn q l)

lemma translated (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (p : NearTop b N t h B S z w) (q : Vertex N t h R S a c) :
    NearTop b N t h (B+sectionCost n R) S (z*offset b t a c) (w*offset b t a c) := by
  have h₁ := (top_cube b z).smooth.continuous
  have h₂ := (top_cube b w).smooth.continuous
  have h₃ := (top_cube b (offset b t a c)).smooth.continuous
  rw [NearTop,top_mul,top_mul]
  exact Label.add p (offset_bound b ht hr hh hn q) h₁ h₂ h₃ h₃

lemma translated_step (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (e : sectionCost n R ≤ B)
    (p : NearTop b N t h (amount B k) S z w) (q : Vertex N t h R S a c) :
    NearTop b N t h (amount B (k+1)) S (z*offset b t a c) (w*offset b t a c) := by
  have hb := hr.trans ((section_ge _ hr).trans e)
  have h₀ := amount_mono hb (Nat.zero_le k)
  rw [amount_zero] at h₀
  rw [amount_succ]
  exact Label.mono ht.le (add_le_add_right (e.trans h₀) _)
    (translated b ht hr hh hn p q)

lemma rectangle_vertex (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (p : Vertex N t h R S x y) :
    supported S (rectangle b t x y) ∧
      Stage.Bound N t h (centerCost ι H n R) (rectangle b t x y) := by
  have e := centered_vertex b ht hu hr hh hn p
  have h₁ := (p.2.2.right.enlarge ht.le (center_ge ι H n hr))
  have h₂ : ∀ j, (rectangle b t x y).jet j =
      if j=n+2 then top b (adjusted b t x (lower ι H n y)) else (lower ι H n y).jet j := by
    intro j
    rw [rectangle_jet,Pi.add_apply]
    split
    next hj =>
      subst j
      change _ + (lower ι H n y).jet (n+2) = _
      rw [(lower ι H n y).valid.outside _ (by simp),add_zero];rfl
    next hj =>
      rw [inject_apply,Stage.Last.off _ _ hj,zero_add];rfl
  constructor
  · intro f hf j hj
    rw [h₂]
    split
    · exact e.left f hf
    next hneq =>
      exact (p.2.1 f hf).lower (Nat.le_succ n) j (mem_Ico.mpr (by rw [mem_Ico] at hj;omega))
  · intro i j hj
    rw [table,h₂]
    split
    next hje => subst j;exact e.size.1 i
    next hneq =>
      have h : j ∈ Ico 1 (n+2) := by rw [mem_Ico] at hj ⊢;omega
      rw [lower,Stage.lower_in _ _ j h]
      exact h₁ i j hj

theorem rectangle_pair (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (p : Vertex N t h R S x y) (q : Vertex N t h R S u v) (e : Vertex N t h R S x u) :
    Vertex N t h (centerCost ι H n R) S (rectangle b t x y) (rectangle b t u v) := by
  obtain ⟨ha,hx⟩ := rectangle_vertex b ht hu hr hh hn p
  obtain ⟨hb,hy⟩ := rectangle_vertex b ht hu hr hh hn q
  refine ⟨ha,hb,hx,hy,?_⟩
  rw [field_rectangle b ht,field_rectangle b ht]
  exact (e.2.2.enlarge ht.le (center_ge _ _ _ hr)).near

end HaefligerThurston.Fourier.Center
