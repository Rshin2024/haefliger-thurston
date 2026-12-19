import FourierPassSeed
/-!
# The initial rank-one module and constant-right classes
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

def matrix (G : Type) [Group G] : Matrix (shape G) (fun _ : Unit => 0) where
  row _ := 0
  small _ := AddSubgroup.zero_mem _
  homogeneous _ := AddSubgroup.zero_mem _
  flat _ := map_zero _

def root (G : Type) [Group G] : Mark (matrix G) where
  at0 := ()
  unique _ := by simp
  cycles _ _ _ := map_zero _

def attach (G : Type) [Group G] : Normal G →+ Col Unit G := singleAddHom ()

lemma chain {G : Type} [Group G] (z : Normal G) :
    (matrix G).d (attach G z) = attach G (Tuples.d G z) := by
  change Wall.total (ringData G) (fun _ : Unit => 0) (matrix G).row (single () z) = _
  rw [total_single,Refinement.sign_zero]
  change _ + Wall.act _ (0 : Col Unit G) = _
  rw [map_zero,add_zero]
  rfl

lemma right (G : Type) [Group G] :
    RightLinear (Refinement.Tuples.translations G) (Paired.translations Unit G) (attach G) := by
  intro g z
  change single () (induced (fun x => x*g) z) = Coords.shift g (single () z)
  rw [Coords.shift,act_single]
  exact congrArg (single ()) (product_right z g).symm

lemma cycle {G : Type} [Group G] {z : Normal G}
    (e : (Refinement.Tuples.translations G).q (Tuples.d G z)=0) :
    classes ((matrix G).d (attach G z))=0 := by
  rw [chain];exact (right G).preserves_zero e

def simplex (U : Set (Lifts ι)) (d : ℕ) (x : Normal (Actual ι)) :=
  ∃ v : List (Lifts ι), v.length=d+1 ∧ Prelim.Ratios U v ∧
    x=Tuples.simplex (v.map (torus ι).ρ)

def centered (U : Set (Lifts ι)) (d : ℕ) (y : Col Unit (Actual ι)) :=
  ∃ v : List (Lifts ι), v.length=d+1 ∧ last v=1 ∧ Prelim.Ratios U v ∧
    y=atList () (v.map (torus ι).ρ)

lemma normal_ratio {G : Type} [Group G] {V : Set G} {v : List G}
    (e : Prelim.Ratios V v) : Prelim.Ratios V (normal v) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  simp only [mul_inv_rev,inv_inv,←mul_assoc,inv_mul_cancel_right]
  exact e _ hx _ hy

lemma last_hom {G H : Type} [Group G] [Group H] (f : G →* H) (v : List G) :
    last (v.map f) = f (last v) := by
  cases v with
  | nil => exact (map_one _).symm
  | cons x xs => rw [last_map,last,List.getLastD_cons]

lemma normal_hom {G H : Type} [Group G] [Group H] (f : G →* H) (v : List G) :
    normal (v.map f) = (normal v).map f := by
  simp only [normal,Refinement.Tuples.normalize,List.map_map,last_hom]
  exact List.map_congr_left (fun _ _ => by simp)

lemma normalize (u : Terms (simplex U d) m x) :
    ∃ y, Terms (centered U d) m y ∧ classes (attach _ x) = classes y := by
  have hx := u.change (attach _) (Q:=fun z => ∃ a, simplex U d a ∧ attach _ a=z)
    (fun g h => ⟨_,h,rfl⟩)
  apply Prelim.replace_terms hx
  rintro _ ⟨_,⟨v,hv,f,rfl⟩,rfl⟩
  refine ⟨_,⟨normal v,(normal_length v).trans hv,normal_last _,normal_ratio f,rfl⟩,?_⟩
  rw [←normal_hom]
  exact (Prelim.classes_at () _ _).symm

end HaefligerThurston.Fourier.Tower.Seed
