import PathsScaleCompare

/-!
# The actual physical address schedule

The same reservation is used by the original seed and every one of
its copies. Any injectively selected station family also has bounded
growth at the enlarged weight.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
open Placement.Linear (Relabel Rows)

lemma more {f : U → I} {x y : U → ℝ} (h : Growth f x) (e : x≤y) : Growth f y := by
  obtain ⟨C,D,c,d,g⟩ := h
  refine ⟨C,D,c,d,fun u i t ht v => g u i t ht ?_⟩
  exact fun z hz => ⟨(v z hz).1,(e _).trans (v z hz).2⟩

lemma fewer {V : Type} {f : U → I} {x : U → ℝ} (h : Growth f x)
    {g : V → U} (e : Function.Injective g) : Growth (f ∘ g) (x ∘ g) := by
  obtain ⟨C,D,c,d,w⟩ := h
  refine ⟨C,D,c,d,fun u i t ht v => ?_⟩
  rw [←Finset.card_image_of_injective u e]
  apply w _ _ _ ht
  intro z hz
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  exact v k hk

lemma place_growth : Growth B.owner s.placeWeight.val :=
  more B.place_growth s.raised_place

lemma outer_counts : Growth (fun d : B.Station => d.1) s.weight.val :=
  more B.outer_counts s.raised

lemma selected_counts (f : U → B.Station) (h : Function.Injective f) :
    Growth (fun i => (f i).1) (s.take f h.tendsto_cofinite).val :=
  fewer s.outer_counts h

def rows : Rows s.placeWeight I where
  owner := B.owner
  L := s.L₀
  D := s.D
  low := s.low
  mid := s.middle
  floor _ := (s.lower _).trans (s.bound_place _)
  cap _ := (s.cap _).trans (s.bound_place _)
  growth := s.place_growth

def stations : Rows s.weight I where
  owner := Sigma.fst
  L := s.L₀
  D := s.D
  low := s.low
  mid := s.middle
  floor _ := (s.lower _).trans (s.bound _)
  cap _ := (s.cap _).trans (s.bound _)
  growth := s.outer_counts

def selected (f : U → B.Station) (h : Function.Injective f) :
    Rows (s.take f h.tendsto_cofinite) I where
  owner i := (f i).1
  L := s.L₀
  D := s.D
  low := s.low
  mid := s.middle
  floor _ := (s.lower _).trans (s.bound _)
  cap _ := (s.cap _).trans (s.bound _)
  growth := s.selected_counts f h

def number := s.rows.number (Set.range B.zero)
def plan := s.rows.plan (Z:=Set.range B.zero) B.origin_unique
def numbered := s.rows.numbered (Z:=Set.range B.zero) B.origin_unique

theorem suitable : s.plan.Suitable s.placeWeight := s.rows.suitable _

lemma number_zero (i : I) : s.number (B.zero i)=0 := s.rows.reserved (Set.mem_range_self i)
lemma number_root (i : I) : s.number (B.first (B.root i))=0 := s.number_zero _
lemma separated {p q : B.Place} (h : B.owner p=B.owner q) (e : p≠q) :
    s.number p+10≤s.number q ∨ s.number q+10≤s.number p :=
  s.rows.apart B.origin_unique _ _ h e

theorem cost : Cost s.placeWeight.val (fun i => (s.number i:ℝ)+2) := s.rows.cost _

lemma owner_first (d : B.Station) : B.owner (B.first d)=d.1 := rfl

theorem address_cost : Cost s.weight.val (fun d => (s.number (B.first d):ℝ)+2) := by
  obtain ⟨C,D,c,d,h⟩ := s.cost
  have f : 0 < factor Q := pow_pos (Weight.factor_pos (growth Q)) _
  refine ⟨C,D*factor Q,c,mul_nonneg d f.le,fun u => ?_⟩
  rw [mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (s.comparable (B.touches_first u)).2 d)) c)

end HaefligerThurston.Paths.Batch.Scale
