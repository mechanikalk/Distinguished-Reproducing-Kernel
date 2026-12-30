import HOSpace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Read a point pair after changing both signs. -/
theorem ho_opposite (w : rw_marked Q e o f M D P)
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b) : SameRow Q b a := by
  obtain ⟨c,xv,_⟩ := ap_total w x v
  obtain ⟨s,ac⟩ := (an_group w).reversible.toProbeSum.total a c
  obtain ⟨t,cb⟩ := (an_group w).reversible.toProbeSum.total c b
  have so := ap_unique w (ah_add_right w xy xv yv ac) (weak_zero w x)
  have to' := ap_unique w (ap_add w xv uv xu cb) (ap_zero w v)
  exact an_unique w ((ag_rows w am_refl am_refl to').mp cb)
    (an_swap w ((ag_rows w am_refl am_refl so).mp ac))

theorem ho_positive (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) : ro_positive Q e o q := by
  have pe := ro_diag w (ap_scalar w am_unit)
  have pp := rr_norm w pr pn
  exact ⟨ro_add w pe pp en,fun zero => am_one_live w
    (ro_proper w pe pp ((ag_rows w am_refl am_refl zero).mp en)).1⟩

theorem ho_in_read (w : rw_marked Q e o f M D P) (left : HOAt Q e o A o x)
    (right : HOAt Q e o C o u) (ac : HTRead Q e o (HOSum Q o) A C a) :
    ap_value Q e o x u a := by
  obtain ⟨i,j,low,high,ij⟩ := ho_read w left right ac
  have ja := (rc_add_zero w (ap_unique w low (ap_zero w o))).mp (an_swap w ij)
  exact ap_compat w high am_refl am_refl ja

/-- The weight on response coordinates comes from the two discrepancies. -/
theorem ho_out_read (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (left : HORsp Q e o r B y) (right : HORsp Q e o r E v)
    (yv : ap_value Q e o y v b) (be : HTRead Q e o (HOSum Q o) B E c) :
    am_mul Q e o q b c := by
  obtain ⟨x,i,atB,ry,xi⟩ := left
  obtain ⟨u,j,atE,rv,uj⟩ := right
  obtain ⟨a,t,one,two,at'⟩ := ho_read w atB atE be
  have rn := am_closed w pn (am_star_axis w (am_star_rev w pr))
  obtain ⟨l,nl,_⟩ := am_total w rn b
  have xu := ho_weight w yv ry rv (am_star_rev w pr)
    (aq_comm w pn (am_star_axis w (am_star_rev w pr))) nl
  have bl := (ag_rows w (ap_unique w one yv) (ho_opposite w xi uj xu two) am_refl).mp at'
  obtain ⟨m,qm,_⟩ := am_total w (an_sum_axis w am_unit rn en) b
  exact am_move w qm am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) en am_one_left nl qm) bl)

theorem ho_metric (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (left : HORep Q e o r U x y)
    (right : HORep Q e o r W u v) (pair : HTPair Q e o (HOSum Q o) U W t) :
    ∃ a b c, ap_value Q e o x u a ∧ ap_value Q e o y v b ∧ am_mul Q e o q b c ∧
      IntrinsicSum Q a c t := by
  obtain ⟨a,c,ac,be,sum⟩ := pair
  obtain ⟨b,yv,_⟩ := ap_total w y v
  exact ⟨a,b,c,ho_in_read w left.1 right.1 ac,yv,
    ho_out_read w pr pn en left.2 right.2 yv be,sum⟩

theorem ho_first (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (left : HORep Q e o r U x y)
    (right : HORep Q e o r W u o) (pair : HTPair Q e o (HOSum Q o) U W t) :
    ap_value Q e o x u t := by
  obtain ⟨a,b,c,xu,yo,qb,ac⟩ := ho_metric w pr pn en left right pair
  have co := (am_zero w qb).mpr (.inr (ap_unique w yo (weak_zero w y)))
  exact ap_compat w xu am_refl am_refl ((rc_add_zero w co).mp ac)

theorem ho_second (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (left : HORep Q e o r U x y)
    (right : HORep Q e o r W o v) (pair : HTPair Q e o (HOSum Q o) U W t) :
    ∃ b, ap_value Q e o y v b ∧ am_mul Q e o q b t := by
  obtain ⟨a,b,c,xo,yv,qb,ac⟩ := ho_metric w pr pn en left right pair
  have ct := (rc_add_zero w (ap_unique w xo (weak_zero w x))).mp (an_swap w ac)
  exact ⟨b,yv,am_move w qb am_refl am_refl ct⟩

#print axioms ho_opposite
#print axioms ho_positive
#print axioms ho_in_read
#print axioms ho_out_read
#print axioms ho_metric
#print axioms ho_first
#print axioms ho_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
