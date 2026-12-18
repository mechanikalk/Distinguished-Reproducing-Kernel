import RHZetaIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {j' k' n' m' : Nat}

/-- The lattice intersection with the positive cone is independent
    of the chosen quarter turn. It contains exactly the nonzero counts. -/
theorem zeta_axis (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Gaussian Q e o i x ∧ ro_positive Q e o x ↔ ∃ n : Nat, CountAt Q e o n.succ x := by
  constructor
  · rintro ⟨⟨a,b,u,ha,hb,ib,au⟩,pos⟩
    obtain ⟨_,xx⟩ := (an_group w).reversible.toProbeSum.total x x
    have ax := ri_half_unique w (gaussian_trace w hi ha hb ib au (ro_self w pos.1) xx) xx am_refl
    have count : rc_count Q e o x := by
      rcases ha with ca|⟨y,cy,ya⟩
      · exact count_move w ca ax
      have yx := (ag_rows w am_refl ax am_refl).mp ya
      exact rc_null (ro_proper w (roc_nonnegative w cy) pos.1 yx).2
    have indexed : ∃ n : Nat, CountAt Q e o n x := by
      refine rc_induct count (fun t => ∃ n : Nat, CountAt Q e o n t) (fun _ z => ⟨0,z⟩) ?_
      rintro u v _ ⟨n,hu⟩ uv
      exact ⟨n.succ,u,hu,uv⟩
    obtain ⟨n,hx⟩ := indexed
    cases n with
    | zero => exact False.elim (pos.2 hx)
    | succ n => exact ⟨n,hx⟩
  rintro ⟨n,hx⟩
  exact ⟨gaussian_real w hi (.inl (zeta_count hx)),zeta_live w hx⟩

theorem zeta_add (w : rw_marked Q e o f M D P) (hx : CountAt Q e o n' x) (hy : CountAt Q e o m' y)
    (sum : IntrinsicSum Q x y z) : CountAt Q e o (n'+m') z := by
  induction m' generalizing y z with
  | zero => exact zeta_move w hx ((rc_add_zero w hy).mp sum)
  | succ m ih =>
    obtain ⟨a,ha,ay⟩ := hy
    obtain ⟨b,xb⟩ := (an_group w).reversible.toProbeSum.total x a
    exact ⟨b,ih ha xb,(rc_add_step w ay xb).mp sum⟩

theorem zeta_mul (w : rw_marked Q e o f M D P) (hx : CountAt Q e o n' x) (hy : CountAt Q e o m' y)
    (prod : am_mul Q e o x y z) : CountAt Q e o (n'*m') z := by
  induction m' generalizing y z with
  | zero => exact (am_zero w prod).mpr (.inr hy)
  | succ m ih =>
    obtain ⟨a,ha,ay⟩ := hy
    have rx := ad_axis w prod
    obtain ⟨_,xa,_⟩ := am_total w rx a
    exact zeta_add w (ih ha xa) hx (ag_distrib w ay xa (am_one_right w rx) prod)

/-- The norm has exactly the ordinary square as its index, including
    every row name for that square. -/
theorem zeta_square (w : rw_marked Q e o f M D P) (hx : CountAt Q e o n' x) :
    NormAt Q e o x y ↔ CountAt Q e o (n'*n') y := by
  have real := rc_self w (zeta_count hx)
  obtain ⟨a,xx,_⟩ := am_total w (am_star_axis w real) x
  have norm : NormAt Q e o x a := ⟨x,real,xx⟩
  have sq := zeta_mul w hx hx xx
  exact ⟨fun h => zeta_move w sq (norm_unique w norm h),
    fun h => ⟨x,real,am_move w xx am_refl am_refl (zeta_unique w sq h)⟩⟩

#print axioms zeta_axis
#print axioms zeta_add
#print axioms zeta_mul
#print axioms zeta_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
