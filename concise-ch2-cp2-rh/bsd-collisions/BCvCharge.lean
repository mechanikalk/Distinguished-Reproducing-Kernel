import BCvChargeSix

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

/-- For each cubic value, three times its number of representatives is
    at most the number of corresponding pair hits plus three. The
    two-representative case counts the diagonal forced by completion. -/
theorem bcv_charge (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (sq : am_mul Q e o p p m)
    (xs : BCvRow Q e o p C (fun x => BCvValue Q e o A B p x t))
    (table : BCvTable Q e o p m H' (fun x y =>
      BCvValue Q e o A B p x t ∧ BCvPair Q e o A p x y))
    (left : CountRead Q e o C p a i) (grid : CountRead Q e o H' m c k)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (va : am_mul Q e o v a x) (cv : IntrinsicSum Q c v y) : Within Q e o x y := by
  have hv := rc_succ (rc_succ (count_one w) two) three
  have ve := am_one_right w (cd_axis w hv)
  rcases bcv_multiple_cases w hp hA xs left two three with small|
    ⟨r,s,hr,hs,rp,sp,rt,st,rs,au|⟨z,hz,zp,zt,rz,sz,av⟩⟩
  · exact within_trans w (be_mono w hv small va ve)
      ⟨c,(count_read_counts w grid).2.1,an_swap w cv⟩
  · have vc := bcv_charge_pair w hp hA hB sq table grid two three hr hs rp sp rt st rs
    have ea := (ag_rows w am_refl am_refl (am_rev au)).mp two
    exact bds_harmonic_add w vc (bo_inside w) (ag_distrib w ea ve ve va) cv
  obtain ⟨n,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  have rev {i j : X} (ne : ¬ SameRow Q i j) : ¬ SameRow Q j i := fun eq => ne (am_rev eq)
  have pair {i j : X} (hi : rc_count Q e o i) (hj : rc_count Q e o j)
      (ip : Smaller Q e o i p) (jp : Smaller Q e o j p)
      (it : BCvValue Q e o A B p i t) (jt : BCvValue Q e o A B p j t)
      (ij : ¬ SameRow Q i j) : BCvValue Q e o A B p i t ∧ BCvPair Q e o A p i j :=
    ⟨it,(bcv_third w hp hA hB hi hj ip jp it jt ij).1⟩
  have nc := bcv_charge_orders w hp sq table grid two three vv hr hs hz rp sp zp rs rz sz
    (pair hr hs rp sp rt st rs) (pair hs hz sp zp st zt sz) (pair hz hr zp rp zt rt (rev rz))
    (pair hr hz rp zp rt zt rz) (pair hs hr sp rp st rt (rev rs))
    (pair hz hs zp sp zt st (rev sz))
  have vu := aq_comm w ((ri_double w two).mpr vv) (cd_axis w hv)
  have ua := (ag_rows w am_refl am_refl (am_rev av)).mp three
  exact bds_harmonic_add w nc (bo_inside w) (ag_distrib w ua vu ve va) cv

#print axioms bcv_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
