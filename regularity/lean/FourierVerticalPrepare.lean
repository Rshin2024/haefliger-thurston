import FourierVerticalPatch
/-!
# Uniform all-order extension of displacement transport across a change of deck
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι} {U : Joint ι n}
open Graph

structure Prepared (X Y : Stage ι I) (s : Finset ι) (ρ : ℝ) (n : ℕ) where
  op : Joint ι n → Joint ι n
  cost : ℕ→ℝ
  pos : ∀ r, 0<cost r
  smooth : ∀ U, ContDiff ℝ ∞ U → ContDiff ℝ ∞ (op U)
  size : ∀ U, ContDiff ℝ ∞ U → ∀ r b, Rapid.Size U r b → Rapid.Size (op U) r (cost r*b)
  exactAt : ∀ U t, Deckwise X ρ (fun z => U (t,z)) → ∀ z, op U (t,z)=U (t,relay X Y s z)

theorem prepare (f : Link X Y) (s : Finset ι) (h : 0<ρ) (b : ρ≤1/4) (n : ℕ) :
    Nonempty (Prepared X Y s ρ n) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,fun _ => 1,fun _ => zero_lt_one,fun _ k => k,fun _ _ _ _ k => by rw [one_mul];exact k,
      fun U t _ z => by rw [relay_empty];rfl⟩
  | @insert j s e ih =>
    obtain ⟨q⟩ := ih
    choose d w using gate_bound X Y j h b
    refine ⟨fun U => patch X Y j ρ (q.op U),fun r => (1+2^r*d r*2)*q.cost r,?_,?_,?_,?_⟩
    · intro r
      have := (w r 0).nonneg
      have := q.pos r
      positivity
    · exact fun U k => patch_smooth _ _ _ h b (q.smooth U k)
    · intro U k r a u
      rw [mul_assoc]
      exact patch_bound _ _ _ h b (q.smooth U k) (w r) (q.size U k _ _ u)
    · intro U t k z
      have a : Deckwise X ρ (fun z => q.op U (t,z)) := by
        have u : (fun z => q.op U (t,z))=(fun z => U (t,z)) ∘ relay X Y s :=
          funext (q.exactAt U t k)
        rw [u]
        exact k.relay Y s
      rw [patch_exact f j a,q.exactAt U t k,relay_insert _ _ e,relay_along]

variable {W : Witness a} {p : I→Point n→Space ι→Space ι}

lemma Prepared.rapid (q : Prepared X Y Finset.univ ρ n) (u : Extension W p)
    (e : ∀ᶠ i in cofinite, ∀ t, Deckwise X ρ (p i t)) :
    Extension W (fun i t => p i t ∘ Sheet.change Y.anchor X.anchor) := by
  obtain ⟨v,k,b⟩ := u
  refine ⟨fun i => q.op (v i),⟨fun i => q.smooth _ (k.smooth _),?_⟩,?_⟩
  · intro r
    obtain ⟨d,hd,t⟩ := k.norm r
    exact ⟨_,Rapid.rate_scale (q.pos r).le hd,fun i => q.size _ (k.smooth i) _ _ (t i)⟩
  filter_upwards [b,e] with i g m
  intro t z
  have o : Deckwise X ρ (fun z => v i (t.val,z)) := by
    rw [show (fun z => v i (t.val,z))=p i t from funext (g t)]
    exact m t
  rw [q.exactAt _ t.val o,relay_all,g]
  rfl

def slack (X : Stage ι I) := min (X.gap/4) (1/4)

lemma slack_pos (X : Stage ι I) : 0<slack X :=
  lt_min (div_pos X.gap_pos (by norm_num)) (by norm_num)

lemma slack_bound (X : Stage ι I) : 4*slack X ≤ X.gap :=
  by unfold slack;linarith [min_le_left (X.gap/4) (1/4)]

def choice (f : Link X Y) (n : ℕ) : Prepared X Y Finset.univ (slack X) n :=
  Classical.choice (prepare f _ (slack_pos X) (min_le_right ..) n)

lemma choice_eq (f : Link X Y) (t : Param n) (e : Deckwise X (slack X) (fun z => U (t,z)))
    (z : Space ι) :
    (choice f n).op U (t,z)=U (t,Sheet.change Y.anchor X.anchor z) := by
  rw [(choice f n).exactAt U _ e,relay_all]


end HaefligerThurston.Fourier.Vertical
