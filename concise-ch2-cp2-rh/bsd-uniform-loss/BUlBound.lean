import BUlLayer
import BUlRate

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

/-- Double the prefix needed for paired signs. This is exactly
    2 d ((hd+1) (2 d l))^q. No unknown rate enters the cutoff. -/
def BUlAt (Q : X → X → Prop) (e o h d q l t : X) : Prop :=
  ∃ b s a x z n r, am_mul Q e o h d b ∧ IntrinsicSum Q b e s ∧
    am_mul Q e o d l a ∧ IntrinsicSum Q a a x ∧ am_mul Q e o s x z ∧
    rpow_at Q e o z q n ∧ IntrinsicSum Q n n r ∧ am_mul Q e o d r t

theorem bul_at (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (hq : rc_count Q e o q) (hl : rc_count Q e o l) :
    ∃ t, BUlAt Q e o h d q l t := by
  obtain ⟨b,hb,prod⟩ := cd_mul w hh hd
  obtain ⟨s,bs⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨a,ha,dl⟩ := cd_mul w hd hl
  obtain ⟨x,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨z,hz,sx⟩ := cd_mul w (rc_succ hb bs) (count_add w ha ha aa)
  obtain ⟨n,pow,hn⟩ := bmo_pow w hz hq
  obtain ⟨r,nr⟩ := (an_group w).reversible.toProbeSum.total n n
  obtain ⟨t,_,dr⟩ := cd_mul w hd (count_add w hn hn nr)
  exact ⟨t,b,s,a,x,z,n,r,prod,bs,dl,aa,sx,pow,nr,dr⟩

theorem bul_mono (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (hj : rc_count Q e o j) (dj : Within Q e o d j)
    (hl : rc_count Q e o l) (left : BUlAt Q e o h d q l t)
    (right : BUlAt Q e o h j q l u) : Within Q e o t u := by
  obtain ⟨b,s,a,x,z,n,r,db,bs,dl,aa,sx,pow,nr,dr⟩ := left
  obtain ⟨B,E,A,N,J,m,k,jb,be,jl,bb,en,pm,mk,jk⟩ := right
  have hs := rc_succ (count_mul w hh hd db) bs
  have he := rc_succ (count_mul w hh hj jb) be
  have ha := count_mul w hd hl dl
  have hb := count_mul w hj hl jl
  have se := bds_harmonic_add w (be_mono w hh dj db jb) (bo_inside w) bs be
  have ab := bmo_mul w hd hl dj (bo_inside w) dl jl
  have xn := bds_harmonic_add w ab ab aa bb
  have hN := count_add w hb hb bb
  have zj := bmo_mul w hs hN se xn sx en
  have hJ := count_mul w he hN en
  have nm := bmo_mono w (count_mul w hs (count_add w ha ha aa) sx) hJ zj pow pm
  have hm := bmo_count w hJ pm
  exact bmo_mul w hd (count_add w hm hm mk) dj (bds_harmonic_add w nm nm nr mk) dr jk

#print axioms BUlAt
#print axioms bul_at
#print axioms bul_mono
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
