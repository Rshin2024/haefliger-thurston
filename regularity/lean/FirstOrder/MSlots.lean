import FirstOrder.MIndex
import FirstOrder.MMasks
import TransportCore.AssemblyArrays

/-! # Restriction to auxiliary slots in a first-order array

Each slot retains the original row index.  A raw label remembers both
the degree and the entire array in that slot. -/

noncomputable section
namespace HTFirst

open FiniteOrderTools FiniteOrderTools.Placement.Linear
open Model FiniteOrderTools.Refinement FreeAbelianGroup

variable {n k : ℕ} {I T : Type}

/-- Mask the auxiliary coordinate, keeping or discarding all rows at once. -/
def tmasks (n : ℕ) (I T : Type) : Assembly.Masks (X n (I × T)).complex T where
  cut U := (masks n (I × T)).cut (Prod.snd ⁻¹' U)
  empty := (masks n (I × T)).empty
  full := (masks n (I × T)).full
  meet S U := (masks n (I × T)).meet (Prod.snd ⁻¹' S) (Prod.snd ⁻¹' U)

def readSlots : (X n (I × T)).A →+ (T → (X n I).A) :=
  AddMonoidHom.pi (fun t => (read n I t).linear)

lemma readSlots_gen (x : (X n (I × T)).obj k) (t : T) :
    readSlots (gen x) t = gen ((read n I t).f x) :=
  Map.linear_gen _ _

private lemma kept (U : Set T) (x : (X n (I × T)).obj k) {t : T} (ht : t ∈ U) :
    (read n I t).f ((mask n (Prod.snd ⁻¹' U)).f x) = (read n I t).f x := by
  apply Subtype.ext
  funext i
  exact mask_mem (U := Prod.snd ⁻¹' U) x (i := (i,t)) ht

private lemma dropped (U : Set T) (x : (X n (I × T)).obj k) {t : T} (ht : t ∉ U) :
    (read n I t).f ((mask n (Prod.snd ⁻¹' U)).f x) = (X n I).base k := by
  apply Subtype.ext
  funext i
  exact mask_out (U := Prod.snd ⁻¹' U) x (i := (i,t)) ht

private abbrev SlotLabel (n : ℕ) (I : Type) := Σ k, (X n I).obj k

private def label (x : Σ k, (X n (I × T)).obj k) (t : T) : SlotLabel n I :=
  ⟨x.1, (read n I t).f x.2⟩

private lemma label_inj (t : T) : Function.Injective (label (n := n) (I := I) (T := T)) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ e
  have he : k = l := congrArg Sigma.fst (congrFun e t)
  subst l
  have hs : x = y := by
    apply Subtype.ext
    funext p
    have h : (read n I p.2).f x = (read n I p.2).f y :=
      eq_of_heq (Sigma.mk.inj (congrFun e p.2)).2
    exact congrArg (fun a : Arr n I k => a.val p.1) h
  rw [hs]

private def encode : (X n (I × T)).A →+ FreeAbelianGroup (T → SlotLabel n I) :=
  FreeAbelianGroup.map label

private lemma encode_gen (x : (X n (I × T)).obj k) :
    encode (gen x) = of (label ⟨k,x⟩) :=
  FreeAbelianGroup.map_of _ _

private lemma encode_inj (t : T) : Function.Injective (encode (n := n) (I := I) (T := T)) := by
  let f := label (n := n) (I := I) (T := T)
  have hs : Function.Injective f := label_inj t
  let _ : Nonempty (Σ k, (X n (I × T)).obj k) := ⟨⟨0,(X n (I × T)).base 0⟩⟩
  apply Function.LeftInverse.injective (g := FreeAbelianGroup.map (Function.invFun f))
  intro z
  change FreeAbelianGroup.map _ (FreeAbelianGroup.map f z) = z
  have e : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun hs)
  rw [Assembly.Patterns.map_map, e]
  exact FreeAbelianGroup.map_id_apply _

private lemma read_encode (z : (X n (I × T)).A) (t : T) :
    Assembly.Patterns.read t (encode z) = readSlots z t := by
  apply on_gen (f := (Assembly.Patterns.read t).comp encode) (g := (read n I t).linear)
  intro k x
  rw [AddMonoidHom.comp_apply, encode_gen, Map.linear_gen]
  exact FreeAbelianGroup.map_of _ _

private lemma encode_mask (U : Set T) {z : (X n (I × T)).A} (hz : z ∈ (X n (I × T)).block k) :
    encode ((mask n (Prod.snd ⁻¹' U)).linear z) =
      FreeAbelianGroup.map (Assembly.Patterns.rawCut (⟨k,(X n I).base k⟩ : SlotLabel n I) U)
        (encode z) := by
  apply eq_of_span (f := encode.comp (mask n (Prod.snd ⁻¹' U)).linear)
    (g := (FreeAbelianGroup.map (Assembly.Patterns.rawCut ⟨k,(X n I).base k⟩ U)).comp encode) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Map.linear_gen, encode_gen, encode_gen,
    FreeAbelianGroup.map_of_apply]
  apply congrArg FreeAbelianGroup.of
  funext t
  classical
  by_cases ht : t ∈ U
  · simp only [Assembly.Patterns.rawCut, ite_eq_left ht, label, kept U x ht]
  · simp only [Assembly.Patterns.rawCut, ite_eq_right ht, label, dropped U x ht]

lemma read_mask (U : Set T) {z : (X n (I × T)).A} (hz : z ∈ (X n (I × T)).grade k) :
    readSlots ((mask n (Prod.snd ⁻¹' U)).linear z) = Assembly.clip U (readSlots z) := by
  apply eq_of_span (f := readSlots.comp (mask n (Prod.snd ⁻¹' U)).linear)
    (g := (Assembly.clip U).comp readSlots) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Map.linear_red]
  funext t
  change (read n I t).linear (red ((mask n (Prod.snd ⁻¹' U)).f x)) = _
  rw [Map.linear_red]
  classical
  by_cases ht : t ∈ U
  · rw [Assembly.clip_apply, ite_eq_left ht, kept U x ht]
    exact ((read n I t).linear_red x).symm
  · rw [Assembly.clip_apply, ite_eq_right ht, dropped U x ht, red_base]

/-- The projected complex of arrays, with auxiliary slots indexed by T. -/
def slots (n : ℕ) (I T : Type) : Assembly.Slots T (X n I).A (X n (I × T)).A where
  X := (X n (I × T)).complex
  bottom z hz := d_bottom ((X n (I × T)).grade_le 0 hz)
  mask := tmasks n I T
  d _ := (X n I).d
  eval := readSlots
  diff _ z _ := funext fun t => (read n I t).commute z
  restrict U _ _ hz := read_mask U hz
  raw k z hz := by
    refine ⟨SlotLabel n I, ⟨k,(X n I).base k⟩, encode z, fun t he => (read_encode z t).trans he, ?_⟩
    rintro U ⟨t,_⟩ h
    apply encode_inj t
    rw [map_zero]
    exact (encode_mask U ((X n (I × T)).grade_le _ hz)).trans h

end HTFirst
