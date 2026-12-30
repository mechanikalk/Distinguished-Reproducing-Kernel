import OPIdempotentSum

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

/-- Cancel the same summand by comparing the two possible gaps. -/
theorem op_residue_remove (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xz : IntrinsicSum Q x z a) (yz : IntrinsicSum Q y z b)
    (ab : CongruentCount Q e o l a b) : CongruentCount Q e o l x y := by
  rcases rc_distance w hx hy with ⟨v,hv,xv|yv⟩
  · obtain ⟨k,hk,lk⟩ := residue_gap_dvd w hl hv
      (bezout_translate w xv (an_swap w xz) (an_swap w yz)) ab
    exact residue_add_multiple w hx hl nl hk lk xv
  obtain ⟨k,hk,lk⟩ := residue_gap_dvd w hl hv
    (bezout_translate w yv (an_swap w yz) (an_swap w xz)) (residue_symm ab)
  exact residue_symm (residue_add_multiple w hy hl nl hk lk yv)

/-- If x is idempotent and p+1 is its double, then px
    reads x. Applying that equality to both copies of x
    shows that p squared reads one. -/
theorem op_idempotent_double (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x z)
    (idem : CongruentCount Q e o l z x)
    (hp : rc_count Q e o p) (pe : IntrinsicSum Q p e n)
    (dbl : IntrinsicSum Q x x n) (pp : am_mul Q e o p p b) :
    CongruentCount Q e o l b e := by
  obtain ⟨u,hu,px⟩ := cd_mul w hp hx
  obtain ⟨v,_,nx⟩ := cd_mul w (rc_succ hp pe) hx
  have law := an_group w
  have ux := ad_right w law pe px am_one_left nx
  have zz := ad_right w law dbl xx xx nx
  have same := op_residue_remove w hl nl hu hx ux dbl (residue_add w hl nl idem idem zz dbl)
  obtain ⟨t,_,pn⟩ := cd_mul w hp (rc_succ hp pe)
  have bp := ag_distrib w pe pp (am_one_right w (cd_axis w hp)) pn
  have uu := ag_distrib w dbl px px pn
  exact op_residue_remove w hl nl (count_mul w hp hp pp) (count_one w) bp (an_swap w pe)
    (residue_add w hl nl same same uu dbl)

#print axioms op_residue_remove
#print axioms op_idempotent_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
