import PlaceRelabelResult

/-!
# Choosing a numbered spatial plan for an arbitrary set of slots

The index set does not have to be presented as a disjoint union.
Growth is required only inside each outer row, in addition to global
properness of the slot weight. One optional slot per row can have
address zero.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray Filter Real Set
open Assembly.Address (Addresses address destination)
open Assembly.Rates (Growth Numbering.code)
open Relabel (rowWeight Grouped Fiber)

variable {I J S : Type} {a : Weight I} {b : Weight J}

structure Rows (a : Weight I) (S : Type) where
  owner : I → S
  L : S → ℝ
  D : S → ℝ
  low : ∀ o, 0 ≤ L o
  mid : ∀ o, 0 ≤ D o
  floor : ∀ i, L (owner i) ≤ a.val i
  cap : ∀ i, D (owner i) ≤ a.val i
  growth : Growth owner a.val

namespace Rows

variable (R : Rows a S) {Z : Set I} (hz : InjOn R.owner Z)

def number (R : Rows a S) (Z : Set I) := Assembly.Rates.Numbering.code R.owner a.val Z

lemma reserved {i : I} (hi : i ∈ Z) : R.number Z i = 0 :=
  Assembly.Rates.Numbering.reserved hi

lemma apart (hz : InjOn R.owner Z) (i j : I) (he : R.owner i = R.owner j) (hn : i ≠ j) :
    R.number Z i + 10 ≤ R.number Z j ∨ R.number Z j + 10 ≤ R.number Z i :=
  Assembly.Rates.Numbering.separated a.proper hz he hn

lemma cost (Z : Set I) : Assembly.Rates.Cost a.val (fun i => (R.number Z i : ℝ)+2) :=
  Assembly.Rates.Numbering.cost a.proper (fun i => (a.positive i).le) R.growth Z

def addresses (hz : InjOn R.owner Z) (s : S) : Addresses (Fiber R.owner s) where
  old i := R.number Z i.val
  new i := R.number Z i.val
  fromSep i j hn := R.apart hz _ _ (i.property.trans j.property.symm)
    (fun e => hn (Subtype.ext e))
  toSep i j hn := R.apart hz _ _ (i.property.trans j.property.symm)
    (fun e => hn (Subtype.ext e))

theorem schedule (hz : InjOn R.owner Z) :
    Schedule (R.addresses hz) (rowWeight a R.owner).val R.L R.D where
  cost := {
    positive i := (a.positive i.2.val).le
    proper := (rowWeight a R.owner).proper
    growth := Relabel.row_growth R.owner R.growth
    fixed := (Relabel.flatten a R.owner).cost (R.cost Z)
    moved := (Relabel.flatten a R.owner).cost (R.cost Z) }
  lower := R.low
  middle := R.mid
  floor i := (congrArg R.L i.2.property).symm.trans_le (R.floor _)
  cap i := (congrArg R.D i.2.property).symm.trans_le (R.cap _)

def groupedPlan (hz : InjOn R.owner Z) :=
  direct (R.schedule hz) (old (R.addresses hz))

lemma group_position (i : I) :
    (R.groupedPlan hz).q ((Relabel.group a R.owner).slot i) = R.number Z i :=
  direct_old _ _

def plan (hz : InjOn R.owner Z) : Plan I S where
  owner := R.owner
  A := a.val
  L := R.L
  D := R.D
  q i := R.number Z i
  radius i := (R.groupedPlan hz).radius ((Relabel.group a R.owner).slot i)
  area i := (R.groupedPlan hz).area ((Relabel.group a R.owner).slot i)
  nonneg i := (a.positive i).le
  lower := R.low
  middle := R.mid
  floor := R.floor
  cap := R.cap
  growth := R.growth
  positions := ⟨fun _ => Nat.cast_nonneg _,(R.cost Z).smaller
    (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))⟩
  small i := (R.groupedPlan hz).small _
  fit i x hx := by
    have e := (R.groupedPlan hz).fit ((Relabel.group a R.owner).slot i) x hx
    rw [R.group_position hz] at e
    exact e
  apart i j he hn := (R.groupedPlan hz).apart ((Relabel.group a R.owner).slot i)
    ((Relabel.group a R.owner).slot j) he (fun e => hn ((Relabel.group _ _).slot.injective e))

theorem suitable (hz : InjOn R.owner Z) : (R.plan hz).Suitable a where
  weight := rfl
  positive _ := (direct_suitable (R.schedule hz) (old _)).positive _
  clearance := (Relabel.group a R.owner).cost
    (plan_window (direct_suitable (R.schedule hz) (old _))).cost

def numbered (hz : InjOn R.owner Z) : Numbered (R.plan hz) where
  label := R.number Z
  location _ := rfl
  apart := R.apart hz

def defaultPlan := R.plan (Z:=∅) (by simp)

theorem default_suitable : R.defaultPlan.Suitable a := R.suitable _

def default_numbered : Numbered R.defaultPlan := R.numbered _

end Rows
end HaefligerThurston.Placement.Linear
