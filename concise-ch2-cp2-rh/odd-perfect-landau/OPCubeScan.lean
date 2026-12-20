import OPDiamondScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Scale at each of the actual intermediate marks on the repeated
    path. The final step sees the whole sum at the square. -/
theorem op_outer_path (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq : NormAt Q e o h q)
    (pp : am_mul Q e o p p r) (base : DivisorRead Q e o r c s)
    (path : CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      o g g h b x j) :
    ∃ A a, am_mul Q e o b x A ∧ am_mul Q e o q s a ∧ IntrinsicSum Q a e A := by
  obtain ⟨_,_,_,_,_,gg,ah,fst,snd,third⟩ := path
  have rg := gaussian_axis w hg.1
  obtain ⟨_,_,gu,gl,one⟩ := op_step_scale w hi hg gp (am_one_right w rg) am_one_left am_one_left fst
  obtain ⟨_,_,av,ak,two⟩ := op_step_scale w hi hg gp gg gu gl snd
  obtain ⟨A,_,bx,_,last⟩ := op_step_scale w hi hh hq (aq_comm w ah (gaussian_axis w hh.1)) av ak third
  obtain ⟨ke,vs⟩ := op_prefix_square w hp pp base one two
  obtain ⟨_,a,qv,ae⟩ := op_step_zero w last ke
  exact ⟨A,a,bx,am_move w qv am_refl vs am_refl,ae⟩

/-- Read both outer orders against a common trace. At zero shift
    their sum exceeds the full divisor reading by exactly that trace. -/
theorem op_outer_sum (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q)
    (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq' : NormAt Q e o h q)
    (pp : am_mul Q e o p p r) (rq : am_mul Q e o r q v) (read : DivisorRead Q e o v c s)
    (left : CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      o g g h b p p q t)
    (right : CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      o h g g b q p p t)
    (path : CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b x j)
    (other : CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b y k) :
    IntrinsicSum Q v e t ∧ ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
      IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  have nr := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨_,u,base,_⟩ := divisor_read_exists w (count_mul w hp.1 hp.1 pp) nr
  obtain ⟨A,a,bx,qu,ae⟩ := op_outer_path w hi hp hg hh gp hq' pp base path
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) ee pp
  obtain ⟨z,l,pe,pz,le⟩ := op_square_terms w ee hp pow base am_refl
  have free := op_distinct_free w hp hq ne
  have miss : ¬ CountDvd Q e o q r := fun hit => (count_euclid w hq hp.1 hp.1 pp hit).elim free free
  have al := op_append_scan w hq miss rq base read le qu ae
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have fixed : ∀ {a c}, IntrinsicSum Q p o a → IntrinsicSum Q a e c → SameRow Q c z :=
    fun {_ _} po add => (an_group w).single
      ((ag_rows w ((an_group w).single po (zero p).2) am_refl am_refl).mp add) pe
  obtain ⟨_,_,_,m,bx',_,po,ce,qc,tm⟩ := left.2.2 x j path
  have qm := am_move w qc am_refl (fixed po ce) am_refl
  have ma := (ag_rows w am_refl am_refl (am_congr w bx' bx am_refl am_refl)).mp tm
  have rl := ag_distrib w pe pp (am_one_right w (cd_axis w hp.1)) pz
  have vm := ag_distrib w (az_rotate w rl pe le) (aq_comm w rq (cd_axis w hq.1)) qm qu
  have ve := an_swap w (az_difference w ae (an_swap w ma) (an_swap w vm))
  obtain ⟨B,_,_,_,by',_,po',ce',pc,tl⟩ := right.2.2 y k other
  have bl := (ag_rows w am_refl (am_congr w pc pz am_refl (fixed po' ce')) am_refl).mp tl
  obtain ⟨C,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨ve,A,B,C,bx,by',ab,az_rotate w bl (an_swap w al) (an_swap w ab)⟩

#print axioms op_outer_path
#print axioms op_outer_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
