import ReturnMeetBase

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


/-- A symmetric pairing that moves every row cannot act on exactly
nine distinct rows. Remove any two partners from a closed collection,
keeping the remaining rows closed under the pairing. -/
theorem mt_odd {a b c d f g h i j : X}
    (pair : X → X → Prop)
    (total : ∀ x, ∃ y, pair x y)
    (symm : ∀ x y, pair x y → pair y x)
    (_single : ∀ x y z, pair x y → pair x z → SameRow Q y z)
    (move : ∀ x w y z, SameRow Q x w → pair x y → pair w z → SameRow Q y z)
    (apart : ∀ x y, pair x y → ¬ SameRow Q x y)
    (cover : ∀ x, SameRow Q x a ∨ SameRow Q x b ∨ SameRow Q x c ∨ SameRow Q x d ∨ SameRow Q x f ∨
      SameRow Q x g ∨ SameRow Q x h ∨ SameRow Q x i ∨ SameRow Q x j)
    (distinct :
      ¬ SameRow Q a b ∧ ¬ SameRow Q a c ∧ ¬ SameRow Q a d ∧ ¬ SameRow Q a f ∧ ¬ SameRow Q a g ∧ ¬ SameRow Q a h ∧ ¬ SameRow Q a i ∧ ¬ SameRow Q a j ∧
      ¬ SameRow Q b c ∧ ¬ SameRow Q b d ∧ ¬ SameRow Q b f ∧ ¬ SameRow Q b g ∧ ¬ SameRow Q b h ∧ ¬ SameRow Q b i ∧ ¬ SameRow Q b j ∧
      ¬ SameRow Q c d ∧ ¬ SameRow Q c f ∧ ¬ SameRow Q c g ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q c i ∧ ¬ SameRow Q c j ∧
      ¬ SameRow Q d f ∧ ¬ SameRow Q d g ∧ ¬ SameRow Q d h ∧ ¬ SameRow Q d i ∧ ¬ SameRow Q d j ∧
      ¬ SameRow Q f g ∧ ¬ SameRow Q f h ∧ ¬ SameRow Q f i ∧ ¬ SameRow Q f j ∧
      ¬ SameRow Q g h ∧ ¬ SameRow Q g i ∧ ¬ SameRow Q g j ∧
      ¬ SameRow Q h i ∧ ¬ SameRow Q h j ∧
      ¬ SameRow Q i j) : False := by
  let R := SameRow Q
  have refl (x : X) : R x x := fun _ => Iff.rfl
  have rev {x y : X} (r : R x y) : R y x := fun z => (r z).symm
  have chain {x y z : X} (p : R x y) (q : R y z) : R x z :=
    fun t => (p t).trans (q t)
  let cut (V : X → Prop) (x : X) (W : X → Prop) :=
    ¬ W x ∧ ∀ t, V t ↔ R t x ∨ W t
  let add (C : (X → Prop) → Prop) (V : X → Prop) :=
    ∃ x W, C W ∧ cut V x W
  let empty (V : X → Prop) := ∀ t, ¬ V t
  let stable (C : (X → Prop) → Prop) :=
    ∀ V, C V → ∀ x y, R x y → V x → V y
  let regular (C : (X → Prop) → Prop) :=
    stable C ∧ ∀ V, add C V → ∀ x, V x → ∃ W, C W ∧ cut V x W
  have relabel {V W : X → Prop} {x a : X} (eq : R x a)
      (keep : ∀ r s, R r s → W r → W s) (split : cut V a W) : cut V x W := by
    refine ⟨fun wx => split.1 (keep x a eq wx),fun t => (split.2 t).trans ?_⟩
    exact or_congr ⟨fun h => chain h (rev eq), fun h => chain h eq⟩ Iff.rfl
  have base : regular empty := by
    have keep : stable empty := fun _ c x _ _ h => (c x h).elim
    refine ⟨keep,?_⟩
    rintro V ⟨a,W,c,split⟩ x vx
    exact ⟨W,c,relabel (((split.2 x).mp vx).resolve_right (c x)) (keep W c) split⟩
  have advance {C : (X → Prop) → Prop} (good : regular C) : regular (add C) := by
    have keep : stable (add C) := by
      rintro V ⟨a,W,c,_,u⟩ x y xy vx
      exact (u y).mpr (((u x).mp vx).imp (fun xa => chain (rev xy) xa) (good.1 W c x y xy))
    refine ⟨keep,?_⟩
    rintro V ⟨a,W,c,split⟩ x vx
    rcases (split.2 x).mp vx with xa|wx
    · exact ⟨W,c,relabel xa (keep W c) split⟩
    obtain ⟨U,d,nx,u⟩ := good.2 W c x wx
    refine ⟨fun y => R y a ∨ U y,⟨a,U,d,fun h => split.1 ((u a).mpr (.inr h)),fun _ => Iff.rfl⟩,
      fun h => h.elim (fun xa => split.1 (keep W c x a xa wx)) nx,?_⟩
    intro t
    apply ((split.2 t).trans (or_congr Iff.rfl (u t))).trans
    exact ⟨fun h => h.elim (fun ta => .inr (.inl ta)) (fun r => r.imp id Or.inr),
      fun h => h.elim (fun tx => .inr (.inl tx)) (fun r => r.imp id Or.inr)⟩

  let closed (V : X → Prop) := ∀ x y, V x → pair x y → V y
  let impossible (C : (X → Prop) → Prop) := ∀ V, add C V → closed V → False
  have one : impossible empty := by
    rintro V ⟨x,W,c,_,u⟩ doneV
    obtain ⟨y,xy⟩ := total x
    have vy := doneV x y ((u x).mpr (.inl (refl x))) xy
    exact apart x y xy (rev (((u y).mp vy).resolve_right (c y)))
  have twoMore {C : (X → Prop) → Prop} (good : regular C)
      (no : impossible C) : impossible (add (add C)) := by
    rintro V ⟨x,W,c,nx,v⟩ doneV
    obtain ⟨y,xy⟩ := total x
    have vy := doneV x y ((v x).mpr (.inl (refl x))) xy
    have wy := ((v y).mp vy).resolve_left fun yx => apart x y xy (rev yx)
    obtain ⟨U,d,ny,w⟩ := (advance good).2 W c y wy
    apply no U d
    intro z t uz zt
    have wz := (w z).mpr (.inr uz)
    have vt := doneV z t ((v z).mpr (.inr wz)) zt
    have wt := ((v t).mp vt).resolve_left fun tx =>
      ny ((advance good).1 U d z y (move t x z y tx (symm z t zt) xy) uz)
    exact ((w t).mp wt).resolve_left fun ty =>
      nx ((advance (advance good)).1 W c z x (move t y z x ty (symm z t zt) (symm x y xy)) wz)
  have r2 := advance (advance base)
  have r4 := advance (advance r2)
  have r6 := advance (advance r4)
  have nine := twoMore r6 (twoMore r4 (twoMore r2 (twoMore base one)))
  have cons {C : (X → Prop) → Prop} {V : X → Prop} (x : X) (no : ¬ V x) (c : C V) :
      add C (fun t => R t x ∨ V t) :=
    ⟨x,V,c,no,fun _ => Iff.rfl⟩
  obtain ⟨nab,nac,nad,naf,nag,nah,nai,naj,
    nbc,nbd,nbf,nbg,nbh,nbi,nbj,
    ncd,ncf,ncg,nch,nci,ncj,
    ndf,ndg,ndh,ndi,ndj,
    nfg,nfh,nfi,nfj,
    ngh,ngi,ngj,
    nhi,nhj,
    nij⟩ := distinct
  refine nine (fun x => R x a ∨ R x b ∨ R x c ∨ R x d ∨ R x f ∨ R x g ∨ R x h ∨ R x i ∨ R x j) ?_ (fun _ y _ _ => cover y)
  refine cons a (fun h => h.elim nab (fun h => h.elim nac (fun h => h.elim nad (fun h => h.elim naf (fun h => h.elim nag (fun h => h.elim nah (fun h => h.elim nai naj))))))) ?_
  refine cons b (fun h => h.elim nbc (fun h => h.elim nbd (fun h => h.elim nbf (fun h => h.elim nbg (fun h => h.elim nbh (fun h => h.elim nbi nbj)))))) ?_
  refine cons c (fun h => h.elim ncd (fun h => h.elim ncf (fun h => h.elim ncg (fun h => h.elim nch (fun h => h.elim nci ncj))))) ?_
  refine cons d (fun h => h.elim ndf (fun h => h.elim ndg (fun h => h.elim ndh (fun h => h.elim ndi ndj)))) ?_
  refine cons f (fun h => h.elim nfg (fun h => h.elim nfh (fun h => h.elim nfi nfj))) ?_
  refine cons g (fun h => h.elim ngh (fun h => h.elim ngi ngj)) ?_
  refine cons h (fun h => h.elim nhi nhj) ?_
  refine cons i nij ?_
  exact ⟨j,fun _ => False,fun _ h => h,id,fun t =>
    ⟨fun h => .inl h,fun h => h.elim id False.elim⟩⟩

#print axioms mt_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

