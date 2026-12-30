import RHZonalSequence
import RHZonalLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {F : X → Y → Prop}
variable {e o j k l a b : X} {E O J K L A B : Y}

theorem zcount_push (d : Bridge Q R F) (de : F e E) (do' : F o O) (dj : F j J)
    (h : rc_count Q e o j) : rc_count R E O J := by
  refine rc_induct h (fun i => ∀ I, F i I → rc_count R E O I) ?_ ?_ J dj
  · exact fun _ z _ di => rc_null ((ir_push_row d di do').mp z)
  intro i k _ ih ik K dk
  obtain ⟨I,di⟩ := d.left i
  exact rc_succ (ih I di) ((ir_carry_sum d di de dk).mp ik)

theorem zcount_carry (d : Bridge Q R F) (de : F e E) (do' : F o O) (dj : F j J) :
    rc_count Q e o j ↔ rc_count R E O J :=
  ⟨zcount_push d de do' dj,zcount_push d.flip de do' dj⟩

theorem zwithin_carry (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (dj : F j J) (dk : F k K) : Within Q e o j k ↔ Within R E O J K := by
  constructor
  · rintro ⟨a,ha,ja⟩
    obtain ⟨A,da⟩ := d.left a
    exact ⟨A,(zcount_carry d de do' da).mp ha,(ir_carry_sum d dj da dk).mp ja⟩
  rintro ⟨A,hA,JA⟩
  obtain ⟨a,da⟩ := d.right A
  exact ⟨a,(zcount_carry d de do' da).mpr hA,(ir_carry_sum d dj da dk).mpr JA⟩

/-- The label is carried together with its index and the two marked names. -/
theorem zlabel_carry (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (dj : F j J) (dl : F l L) : ZLabel Q e o j l ↔ ZLabel R E O J L := by
  constructor
  · rintro ⟨a,b,ja,ab,jb⟩
    obtain ⟨A,da⟩ := d.left a
    obtain ⟨B,db⟩ := d.left b
    exact ⟨A,B,(ir_carry_sum d dj de da).mp ja,(ir_carry_sum d da de db).mp ab,
      (un_mul d de do' dj db dl).mp jb⟩
  rintro ⟨A,B,JA,AB,JB⟩
  obtain ⟨a,da⟩ := d.right A
  obtain ⟨b,db⟩ := d.right B
  exact ⟨a,b,(ir_carry_sum d dj de da).mpr JA,(ir_carry_sum d da de db).mpr AB,
    (un_mul d de do' dj db dl).mpr JB⟩

theorem zstep_push (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (dl : F l L) (dj : F j J) (dk : F k K) (da : F a A) (db : F b B)
    (h : ZStep Q e o l j k a b) : ZStep R E O L J K A B := by
  obtain ⟨r,t,q,u,v,jk,kr,jr,lq,qa,prod,vb⟩ := h
  obtain ⟨U,du⟩ := d.left u
  obtain ⟨V,dv⟩ := d.left v
  obtain ⟨W,dr⟩ := d.left r
  obtain ⟨T,dt⟩ := d.left t
  obtain ⟨S,dq⟩ := d.left q
  exact ⟨W,T,S,U,V,(ir_carry_sum d dj de dk).mp jk,(ir_carry_sum d dk de dr).mp kr,
    (un_mul d de do' dj dr dt).mp jr,(ir_carry_sum d dl dq dt).mp lq,
    (un_mul d de do' dq da du).mp qa,(un_mul d de do' dk dr dv).mp prod,
    (un_mul d de do' dv db du).mp vb⟩

theorem zstep_carry (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (dl : F l L) (dj : F j J) (dk : F k K) (da : F a A) (db : F b B) :
    ZStep Q e o l j k a b ↔ ZStep R E O L J K A B :=
  ⟨zstep_push d de do' dl dj dk da db,zstep_push d.flip de do' dl dj dk da db⟩

/-- Only the initial pair uses literal names. Separation on the receiving
    axis makes every image of the origin and the unit that named pair. -/
theorem zcoeff_push (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (zero : Origin R O) (pin : DistinctAxis R E)
    (dl : F l L) (dj : F j J) (da : F a A) (path : ZCoeff Q e o l j a) :
    ZCoeff R E O L J A := by
  refine path (fun i x => ∀ I T, F i I → F x T → ZCoeff R E O L I T) ?_ ?_ J A dj da
  · intro I T di dt
    have ro : Radial R E O := .inr (by
      rintro ⟨z,_,oz⟩
      exact zero z oz)
    have io := pin ro ((ir_push_row d di do').mp am_refl)
    have te := pin (show Radial R E E from .inl rfl) ((ir_push_row d dt de).mp am_refl)
    subst I
    subst T
    exact zcoeff_first
  intro i k x y hi ry ih step K B dk db
  obtain ⟨I,di⟩ := d.left i
  obtain ⟨T,dt⟩ := d.left x
  exact zcoeff_next (zcount_push d de do' di hi) ((ir_aligned d de db).mp ry)
    (ih I T di dt) (zstep_push d de do' dl di dk dt db step)

/-- A single correspondence carries every term, including the zero tail.
    Each side can have several names outside its separated scalar axis. -/
theorem zcoeff_carry (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (origin : Origin Q o) (pin : DistinctAxis Q e) (pin' : DistinctAxis R E)
    (dl : F l L) (dj : F j J) (da : F a A) :
    ZCoeff Q e o l j a ↔ ZCoeff R E O L J A :=
  ⟨zcoeff_push d de do' ((d.origin do').mp origin) pin' dl dj da,
    zcoeff_push d.flip de do' origin pin dl dj da⟩

#print axioms zcount_push
#print axioms zcount_carry
#print axioms zwithin_carry
#print axioms zlabel_carry
#print axioms zstep_push
#print axioms zstep_carry
#print axioms zcoeff_push
#print axioms zcoeff_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
