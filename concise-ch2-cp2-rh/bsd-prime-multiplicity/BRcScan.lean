import BRcColumn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- A homogeneous column identity survives any one of the actual
    scans. The three inputs can live on different intersections. -/
theorem brc_scan (w : rw_marked Q e o f M D P)
    (mid : BOData Q e o G) (out : BOData Q e o H)
    (hp : rc_count Q e o p) (ha : Whole Q e o a)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → BEEq Q e o p a x y z o)
    (l : BOScan Q e o F d n x) (m : BOScan Q e o G d n y) (r : BOScan Q e o H d n z) :
    BEEq Q e o p a x y z o := by
  have zero : BOData Q e o (fun _ b => SameRow Q b o) :=
    ⟨fun _ _ _ => ⟨o,am_refl⟩,fun _ _ _ _ bo => .inl (rc_null bo),
      fun _ _ _ _ _ _ _ bo co => am_trans bo (am_rev co)⟩
  obtain ⟨i,j,k,fi,fj,fk,eq⟩ :=
    be_scan (F:=F) w mid out zero (cd_axis w hp) (am_star_axis w (whole_real w ha))
      (fun n x y z _ hn nn nx ny nz to' =>
        be_scan_move w (rel n x y z hn nn nx ny nz) am_refl am_refl am_refl (am_rev to')) l
  have ko : SameRow Q k o := by
    refine fk (fun _ v => SameRow Q v o) (fun _ _ _ vo => vo) ?_
    rintro _ _ _ _ _ uo _ (⟨_,_,to',ut⟩|⟨_,uv⟩)
    · exact am_trans (am_rev ((rc_add_zero w to').mp ut)) uo
    exact am_trans (am_rev uv) uo
  have iy := bo_forward w mid (fun b _ _ hb nb => mid.2.2 b b _ _ hb nb am_refl) fi m
  have jz := bo_forward w out (fun b _ _ hb nb => out.2.2 b b _ _ hb nb am_refl) fj r
  exact be_scan_move w eq am_refl iy jz ko

theorem brc_pass (w : rw_marked Q e o f M D P)
    (mid : BOData Q e o G) (out : BOData Q e o H)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → BKStride Q e o G p n y → BKStride Q e o (BKStride Q e o H p) p n z →
        BEEq Q e o p a x y z o) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BODiv Q e o F n x → BKStride Q e o (BODiv Q e o G) p n y →
      BKStride Q e o (BKStride Q e o (BODiv Q e o H) p) p n z → BEEq Q e o p a x y z o := by
  intro n x y z hn nn l first second
  have f1 := bk_stride w mid hp np
  have right := bk_stride w out hp np
  have f2 := bk_stride w right hp np
  obtain ⟨i,fi⟩ := (bo_repeat_data w f1).1 n hn nn
  obtain ⟨j,fj⟩ := (bo_repeat_data w f2).1 n hn nn
  have eq := brc_scan (F:=F) w f1 f2 hp ha rel l fi fj
  have iy := be_scan_stride w mid hp np n i y hn nn fi first
  obtain ⟨s,fs⟩ := (bk_stride w (bo_repeat_data w right) hp np).1 n hn nn
  have js := be_scan_stride w right hp np n j s hn nn fj fs
  have sz := be_scan_outer w (bk_stride w (bo_repeat_data w out) hp np)
    hp np (be_scan_stride w out hp np) n s z hn nn fs second
  exact be_scan_move w eq am_refl iy (am_trans js sz) am_refl

theorem brc_total (w : rw_marked Q e o f M D P)
    (mid : BOData Q e o G) (out : BOData Q e o H)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → BKStride Q e o G p n y → BKStride Q e o (BKStride Q e o H p) p n z →
        BEEq Q e o p a x y z o)
    (pp : am_mul Q e o p p q) (hn : rc_count Q e o n)
    (read : BOTotal Q e o F n x) :
    ∃ y z u v, BKAt Q e o G n p y ∧ BKAt Q e o H n q z ∧
      am_mul Q e o a y u ∧ am_mul Q e o p z v ∧ IntrinsicSum Q x v u := by
  have first := bk_stride w mid hp np
  have second := bk_stride w (bk_stride w out hp np) hp np
  obtain ⟨y,fy⟩ := bo_exists w (bo_sum_data w first) (rc_null am_refl) hn
  obtain ⟨z,fz⟩ := bo_exists w (bo_sum_data w second) (rc_null am_refl) hn
  obtain ⟨v,u,r,pz,ay,xv,ou⟩ :=
    brc_scan (F:=BOScan Q e o F o) w (bo_sum_data w first) (bo_sum_data w second) hp ha
      (fun _ _ _ _ _ _ => brc_scan (F:=F) w first second hp ha rel) read fy fz
  exact ⟨y,z,u,v,fy,bsx_square w hp np pp fz,ay,pz,
    (ag_rows w am_refl am_refl (am_rev ((rc_add_zero w am_refl).mp (an_swap w ou)))).mp xv⟩

#print axioms brc_scan
#print axioms brc_pass
#print axioms brc_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
