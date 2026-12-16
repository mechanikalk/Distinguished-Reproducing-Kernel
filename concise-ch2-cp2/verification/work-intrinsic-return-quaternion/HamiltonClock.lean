import ReturnContactDatum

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

open NativeIncidencePlane (Numeral)
variable {u' v' : Y} {n m : Nat}

theorem hqm_total (h : uc_base Q e o M) (x : X) (n : Nat) : ∃ y, gr_path M x n y := by
  induction n with
  | zero => exact ⟨_,gr_start M x⟩
  | succ n ih =>
    obtain ⟨a,p⟩ := ih
    obtain ⟨b,ab⟩ := h.2.1.1.total a
    exact ⟨b,gr_extend p ab⟩

/-- Counting a shift only uses the unital translation law. -/
theorem hqm_count (h : uc_base Q e o M) (d : Bridge Q R F) (de : F e E)
    (p : Spine R E I O) (sep : ∀ i j, SameRow R i j → i=j)
    (path : gr_path M x n y) (dx : F x u') (dy : F y v') :
    ∃ a, Numeral R E I n a ∧ IntrinsicSum R u' a v' := by
  refine path (fun n y => ∀ v, F y v → ∃ a, Numeral R E I n a ∧ IntrinsicSum R u' a v) ?_ ?_ v' dy
  · intro b xb
    have eq := sep _ _ ((ir_push_row d dx xb).mp (fun _ => Iff.rfl))
    subst b
    exact ⟨O,p.origin, ((sum_laws p).reversible.zero p.origin u').2⟩
  intro i z w ih zw v wv
  obtain ⟨u,zu⟩ := d.left z
  obtain ⟨a,ha,ua⟩ := ih u zu
  obtain ⟨a',_,mk,only⟩ := index_value p i
  obtain rfl := only a ha
  obtain ⟨b,ab⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (b:=E) mk.radial (.inl rfl)
  obtain ⟨k,ek⟩ := (cf_addition (cf_of_base h)).reversible.total e z
  obtain ⟨j,kj⟩ := d.left k
  have same := (ir_push_row d wv kj).mp (cf_translation h zw ek)
  have vj := sep _ _ same
  have ey := (ir_carry_sum d de zu kj).mp ek
  subst j
  exact ⟨b,⟨_,ha,ab⟩,gr_add_step p sep ua ey ab⟩

/-- Every row and even its projection onto the reference direction
records the index, before imposing the product comparison. -/
theorem hqm_clock (h : uc_base Q e o M)
    (p : gr_path M x n y) (q : gr_path M x m z) :
    (Same Q e y z ↔ n=m) ∧ (SameRow Q y z ↔ n=m) := by
  obtain ⟨Y,R,G,E,F,O,d,sep,_,de,_,sp,anc⟩ := uc_plane h
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,dz⟩ := d.left z
  obtain ⟨a,na,ua⟩ := hqm_count h d de sp sep p dx dy
  obtain ⟨b,mb,ub⟩ := hqm_count h d de sp sep q dx dz
  have read : Same Q e y z → n=m := fun s =>
    gr_time sp anc sep na mb ua ub (d.same de dy dz s)
  have back : n=m → SameRow Q y z := by
    intro eq
    subst m
    obtain ⟨_,_,_,only⟩ := index_value sp n
    have ab := (only a na).trans (only b mb).symm
    subst b
    exact (ir_push_row d dy dz).mpr ((sum_laws sp).single ua ub)
  exact ⟨⟨read,fun eq t _ => back eq t⟩,⟨fun s => read (fun t _ => s t),back⟩⟩

theorem hqm_history (h : uc_base Q e o M) (r : gr_path M x n y) :
    gr_past Q M x m y ↔ n ≤ m := by
  constructor
  · rintro ⟨i,u,le,p,s⟩
    exact (hqm_clock h p r).2.mp s ▸ le
  exact fun le => ⟨n,y,le,r,fun _ => Iff.rfl⟩

/-- All the old comparisons are retained and each step adds exactly
    one new row. Membership is by elapsed time, without a particular
    choice of representatives. -/
theorem hqm_grows (h : uc_base Q e o M) (x : X) (n : Nat) :
    let S := gr_past Q M x n
    let T := gr_past Q M x (n+1)
    (∀ u, S u → T u) ∧
    (∀ K : X → X → X → Prop, ∀ u v w, S u → S v → S w →
      (Growth.Seen K T u v w ↔ Growth.Seen K S u v w)) ∧
    ∃ y, gr_path M x (n+1) y ∧ T y ∧ ¬ S y ∧
      ∀ z, (T z ∧ ¬ S z) ↔ SameRow Q y z := by
  have keep := fun u (s : gr_past Q M x n u) => gr_keep s (Nat.le_succ n)
  obtain ⟨y,p⟩ := hqm_total h x (n+1)
  have fresh : ¬ gr_past Q M x n y := fun q =>
    Nat.not_succ_le_self n ((hqm_history h p).mp q)
  refine ⟨keep,?_,y,p,(hqm_history h p).mpr (Nat.le_refl _),fresh,?_⟩
  · intro K u v w su sv sw
    exact ⟨fun a => ⟨su,sv,sw,a.2.2.2⟩,fun a => ⟨keep u su,keep v sv,keep w sw,a.2.2.2⟩⟩
  intro z
  constructor
  · rintro ⟨⟨i,u,le,q,s⟩,notyet⟩
    have hi : n<i := Nat.lt_of_not_ge fun small => notyet ⟨i,u,small,q,s⟩
    have same := (hqm_clock h p q).2.mpr (Nat.le_antisymm hi le)
    exact fun t => (same t).trans (s t)
  intro s
  refine ⟨⟨_,_,Nat.le_refl _,p,s⟩,?_⟩
  rintro ⟨i,u,le,q,r⟩
  exact fresh ⟨i,u,le,q,fun t => (r t).trans (s t).symm⟩

#print axioms hqm_total
#print axioms hqm_count
#print axioms hqm_clock
#print axioms hqm_history
#print axioms hqm_grows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
