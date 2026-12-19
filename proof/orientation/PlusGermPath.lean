import PlusGermSquare
import LiftFrameLift

/-!
# Signs over individual based paths

A matrix lift is chosen separately on each interval. Continuity of the
lift in the family variable will not be required. Its signs are locally
constant on each live interval and equal to the positive sign at time one.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
open Set Filter ReadCut

variable {n : ℕ}

lemma interval_all (P : I → Prop) (h₁ : P 1) (h : ∀ s, ∀ᶠ t in 𝓝 s, P t ↔ P s) :
    ∀ s, P s := by
  have e : IsClopen {s | P s} := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro s hs
      filter_upwards [h s] with t ht
      exact mt ht.mp hs
    · apply isOpen_iff_mem_nhds.mpr
      intro s hs
      filter_upwards [h s] with t ht
      exact ht.mpr hs
  intro s
  exact (show s ∈ {t | P t} by rw [e.eq_univ ⟨1,h₁⟩]; exact mem_univ _)

lemma positive_near (a : G n) : ∀ᶠ b in 𝓝 a, Positive b ↔ Positive a := by
  by_cases h : Positive a
  · filter_upwards [(positive_clopen n).isOpen.mem_nhds h] with b hb
    exact iff_of_true hb h
  filter_upwards [(positive_clopen n).isClosed.isOpen_compl.mem_nhds h] with b hb
  exact iff_of_false hb h

def path (z : Framed n) (s : I) : BGL n := z.val.2 s

lemma path_zero (z : Framed n) : path z 0 = normalBundle n z.val.1 := z.property.1
lemma path_one (z : Framed n) : path z 1 = vertex n := z.property.2

lemma path_cont (n : ℕ) : Continuous (fun p : Framed n × I => path p.1 p.2) :=
  continuous_fst.subtype_val.snd.eval continuous_snd

structure Along (z : Framed n) where
  F : ∀ s, Frame (path z s)
  cont : ∀ r, ContinuousOn (fun s => (F s).M r) {s | LiveAt r (path z s)}
  terminal : ∀ r, LiveAt r (path z 1) → (F 1).M r = 1

theorem along_exists (z : Framed n) : Nonempty (Along z) := by
  let p : Unit × I → BGL n := fun x => path z x.2
  have c : Continuous p := z.val.2.continuous.comp continuous_snd
  obtain ⟨F,hF,h₁⟩ := LiftFrame.lift_paths c (fun _ => path_one z)
  let u : I → Unit × I := fun t => ((),t)
  have cu : Continuous u := continuous_const.prodMk continuous_id
  exact ⟨fun s => F (u s),fun r => (hF r).comp cu.continuousOn (fun _ h => h),
    fun r h => h₁ (u 1) rfl r h⟩

def chosen (z : Framed n) : Along z := (along_exists z).some

def agreesAt (z : Framed n) (s : I) (r : ℝ) : Prop :=
  Positive (((chosen z).F s).M r)

lemma agrees_end (z : Framed n) (r : ℝ) (h : LiveAt r (path z 1)) : agreesAt z 1 r := by
  unfold agreesAt
  rw [(chosen z).terminal r h]
  exact positive_one _

lemma agrees_near (z : Framed n) (s : I) (r : ℝ) (h : LiveAt r (path z s)) :
    ∀ᶠ t in 𝓝 s, agreesAt z t r ↔ agreesAt z s r :=
  (((chosen z).cont r).continuousAt
    (((isOpen_live _ r).preimage z.val.2.continuous).mem_nhds h)).eventually (positive_near _)

lemma compare_cuts (z : Framed n) (s : I) {r t : ℝ}
    (hr : LiveAt r (path z s)) (ht : LiveAt t (path z s)) :
    agreesAt z s t ↔ (Positive (edge (G n) r t (path z s)) ↔ agreesAt z s r) := by
  unfold agreesAt
  rw [← ((chosen z).F s).agrees hr ht,positive_iff_mul]

lemma positive_path (z : Fiber n) (s : I) : AllPositive ((chosen (forget n z)).F s) := by
  let x := forget n z
  have h (t : I) (r : ℝ) (hr : LiveAt r (path x t)) :
      AllPositive ((chosen x).F t) ↔ agreesAt x t r :=
    ⟨fun g => g r hr,fun g => propagate _ (z.val.2 t) rfl hr g⟩
  refine interval_all (fun t => AllPositive ((chosen x).F t)) (agrees_end x) ?_ s
  intro t
  obtain ⟨r,hr⟩ := exists_live _ (path x t)
  have e : ∀ᶠ v in 𝓝 t, LiveAt r (path x v) :=
    ((isOpen_live _ r).preimage x.val.2.continuous).mem_nhds hr
  filter_upwards [e,agrees_near x t r hr] with v hv he
  exact (h v r hv).trans (he.trans (h t r hr).symm)

end HaefligerThurston.Geometric.Plus
