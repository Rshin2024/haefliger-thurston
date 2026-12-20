import FiniteSlotColumns

/-!
# The finite-exception kernel in diagonal chains

In addition to the compact mark and the selected sheets impose a
zero projection onto the other slots. All labels meet the period
identifications. For a cut, require an inside gap and replace the
compact test on the finite slot by the outer field.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open AffinePlot (Point corner)
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U V : Set E}

def periodic (R : E → E → Prop) : Sector (slotAction E) :=
  (Exterior.seams ∅ R (fun _ _ _ => ⟨notMem_empty _,notMem_empty _⟩)).toSector

def impose (P Q : Sector A) : Sector A where
  fits x := P.fits x ∧ Q.fits x
  base n := ⟨P.base n,Q.base n⟩
  sample e v := ⟨P.sample e.1 v,Q.sample e.2 v⟩

def withGap (U : Set E) : Sector (slotAction E) where
  fits x := Gap U x
  base _ := (inner_base _).gap
  sample h v := h.pull v

lemma span_d (P : Sector A) {z : M.A} (h : z ∈ span M (n+1) P.fits) :
    M.d z ∈ span M n P.fits := by
  apply map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [d_succ]
  exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _
    (span_gen (P:=P.fits) (P.pull hx i.succAbove)) _)

structure System (A : Action M) (E J : Type) where
  tail : Equations A J
  seam : E → E → Prop
  sheet : J → Set E

namespace System

variable (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W))

def checks (Q : Test (slotAction E)) : Equations (Trees.combined (E:=E) A) J where
  compact := Q.product D.tail.compact
  sheet j := (see (D.sheet j)).product (D.tail.sheet j)

def drop (A : Action M) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Test (Trees.combined (E:=E) A) :=
  (Test.blind (slotAction E)).product (Test.exactly A)

def group (P : Sector (slotAction E)) (Q : Test (slotAction E)) (n : ℕ) :
    AddSubgroup (Col W (slots E M)) :=
  (D.checks Q).fit H n ⊓ allIn W ((drop A E).ker n) ⊓
    allIn W (span (slots E M) n (fun x => P.fits x.1))

variable {z : Col W (slots E M)}

lemma mem {P : Sector (slotAction E)} {Q : Test (slotAction E)} :
    z ∈ D.group H P Q n ↔
      (∀ w, z w ∈ (Q.product D.tail.compact).ker n) ∧
      (∀ j, ∀ w ∈ H j, z w ∈ ((see (D.sheet j)).product (D.tail.sheet j)).ker n) ∧
      (∀ w, z w ∈ (drop A E).ker n) ∧
      ∀ w, z w ∈ span (slots E M) n (fun x => P.fits x.1) := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := ((D.checks Q).mem H).mp h.1.1
    exact ⟨a,b,h.1.2,h.2⟩
  rintro ⟨a,b,e,p⟩
  exact ⟨⟨((D.checks Q).mem H).mpr ⟨a,b⟩,e⟩,p⟩

def system (P : Sector (slotAction E)) (Q : Test (slotAction E)) :
    Assembly.Domain (columns W (slots E M)) where
  fit := D.group H P Q
  small _ _ h w := (drop A E).ker_grade (h.1.2 w)
  down := by
    intro n z h
    obtain ⟨a,b,e,p⟩ := (D.mem H).mp h
    refine (D.mem H).mpr ⟨fun w => (Q.product D.tail.compact).ker_d (a w),
      fun j w hw => ((see _).product _).ker_d (b j w hw),fun w => (drop A E).ker_d (e w),?_⟩
    intro w
    have hp := span_mono (M:=slots E M) (Q:=(P.product (Sector.all A)).fits)
      (fun _ hx => ⟨hx,True.intro⟩) (p w)
    exact span_mono (fun _ hx => hx.1) (span_d (P.product (Sector.all A)) hp)

def full (U : Set E) := D.system H (periodic D.seam) (mark U)

def atGap (U : Set E) := D.system H (impose (periodic D.seam) (withGap U)) (see Uᶜ)

def Allows (U : Set E) : Prop :=
  (∀ x y, D.seam x y → x ∉ U ∧ y ∉ U) ∧ ∀ j, U ⊆ D.sheet j

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Allows.mono {D : System A E J} (h : D.Allows U) (e : V ⊆ U) : D.Allows V :=
  ⟨fun _ _ hxy => ⟨fun hx => (h.1 _ _ hxy).1 (e hx),fun hy => (h.1 _ _ hxy).2 (e hy)⟩,
    fun j => e.trans (h.2 j)⟩

lemma gap_full (hk : IsCompact (closure V)) (e : closure V ⊆ U)
    (hz : z ∈ (D.atGap H V).fit n) : z ∈ (D.full H U).fit n := by
  obtain ⟨a,b,k,p⟩ := (D.mem H).mp hz
  exact (D.mem H).mpr ⟨fun w =>
    supported_mark _ hk e (supported_larger _ subset_closure (a w)),b,k,
    fun w => span_mono (fun _ h => h.1) (p w)⟩

end System
end HaefligerThurston.FiniteSlot
