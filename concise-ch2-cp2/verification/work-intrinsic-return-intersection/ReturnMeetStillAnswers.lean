import ReturnMeetStillDir

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


theorem mt_st_quiet (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (off : ¬ Q x a) (sil : ¬ Q x b) : sx_quiet Q a x := by
  intro t rt xt
  rcases d.2.2.2.2.2.1 t rt with row|row
  · exact off (sym _ _ ((row x).mp (sym _ _ xt)))
  exact sil (sym _ _ ((row x).mp (sym _ _ xt)))

theorem mt_st_same (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (xa : Q x a ↔ Q y a) (xb : Q x b ↔ Q y b) : Same Q a x y := by
  intro t rt
  have go {i} (r : SameRow Q t i) (v : Q x i ↔ Q y i) : Q x t ↔ Q y t :=
    ⟨fun h => sym _ _ ((r y).mpr (sym _ _ (v.mp (sym _ _ ((r x).mp (sym _ _ h)))))),
     fun h => sym _ _ ((r x).mpr (sym _ _ (v.mpr (sym _ _ ((r y).mp (sym _ _ h))))))⟩
  exact (d.2.2.2.2.2.1 t rt).elim (fun h => go h xa) (fun h => go h xb)

theorem mt_st_disjoint (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (xa : Q x a) (xb : Q x b) : False :=
  d.2.2.2.2.1 ⟨x,sym _ _ xa,sym _ _ xb⟩

theorem mt_st_both (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (xb : Q x b) (yb : Q y b) : Same Q a x y :=
  mt_st_same sym d ⟨fun h => (mt_st_disjoint sym d h xb).elim,
    fun h => (mt_st_disjoint sym d h yb).elim⟩ ⟨fun _ => yb,fun _ => xb⟩

theorem mt_st_class (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (u : X) :
    ∃ T : X → Prop, (T=(fun x => Q x a) ∨ T=(fun x => Q x b) ∨ T=sx_quiet Q a) ∧
      ∀ x, Same Q a u x ↔ T x := by
  rcases d.2.2.2.2.2.2 u with ua|ub|qu
  · exact ⟨_,.inl rfl,fun _ => ⟨fun h => (h a (.inl rfl)).mp ua,rb_shift_meet sym ua⟩⟩
  · exact ⟨_,.inr (.inl rfl),fun _ => ⟨fun h => (h b (.inr d.2.2.2.2.1)).mp ub,mt_st_both sym d ub⟩⟩
  exact ⟨_,.inr (.inr rfl),fun _ => ⟨fun h i ri xi => qu _ ri ((h i ri).mpr xi),
    fun qx i ri => ⟨fun ui => (qu _ ri ui).elim,fun xi => (qx _ ri xi).elim⟩⟩⟩

theorem mt_st_permute (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : Generation.Parallel Q M) :
    ∃ U V W : X → Prop, U ≠ V ∧ U ≠ W ∧ V ≠ W ∧
    (U=(fun x => Q x a) ∨ U=(fun x => Q x b) ∨ U=sx_quiet Q a) ∧
    (V=(fun x => Q x a) ∨ V=(fun x => Q x b) ∨ V=sx_quiet Q a) ∧
    (W=(fun x => Q x a) ∨ W=(fun x => Q x b) ∨ W=sx_quiet Q a) ∧
      ∀ x y, M x y → (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have tb := sym _ _ bt
  obtain ⟨u,au⟩ := m.total a
  obtain ⟨v,tv⟩ := m.total t
  obtain ⟨w,bw⟩ := m.total b
  obtain ⟨U,r,h⟩ := mt_st_class sym d u
  obtain ⟨V,s,i⟩ := mt_st_class sym d v
  obtain ⟨W,p,j⟩ := mt_st_class sym d w
  have na : ¬ Origin Q a := fun z => z a d.1
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have map (x y : X) (xy : M x y) :
      (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
    refine ⟨Iff.trans ?_ ((m.compare na au xy).trans (h y)),
      Iff.trans ?_ ((m.compare na tv xy).trans (i y)),
      Iff.trans ?_ ((m.compare na bw xy).trans (j y))⟩
    · exact ⟨rb_shift_meet sym d.1,fun h => (h _ (.inl rfl)).mp d.1⟩
    · exact ⟨mt_st_both sym d tb,fun h => (h b (.inr d.2.2.2.2.1)).mp tb⟩
    exact ⟨fun qx t rt => ⟨fun z => (qb _ rt z).elim,fun z => (qx _ rt z).elim⟩,
      fun h t rt xt => qb t rt ((h _ rt).mpr xt)⟩
  have u0 := map _ _ au
  have v0 := map _ _ tv
  refine ⟨U,V,W,?_,?_,?_,r,s,p,map⟩
  · intro eq
    exact mt_st_disjoint sym d d.1 (u0.2.1.mpr (eq ▸ u0.1.mp d.1))
  · intro eq
    exact (u0.2.2.mpr (eq ▸ u0.1.mp d.1)) a (.inl rfl) d.1
  intro eq
  exact (v0.2.2.mpr (eq ▸ v0.2.1.mp tb)) b (.inr d.2.2.2.2.1) tb

#print axioms mt_st_quiet
#print axioms mt_st_same
#print axioms mt_st_disjoint
#print axioms mt_st_both
#print axioms mt_st_class
#print axioms mt_st_permute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

