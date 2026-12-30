import BLoCell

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

variable {α β γ δ σ : X}

/-- One proposal. The only incidence check is a residue comparison.
    The signed test uses the actual remaining count. The loss d in
    the sum of positions is allowed to vanish. -/
def BLoHit (Q : X → X → Prop) (e o A B r m q v p n σ : X)
    (G : X → X → Prop) (a b x d : X) : Prop :=
  ∃ y u t l, BCeIn Q e o r x y ∧ am_mul Q e o a x u ∧ IntrinsicSum Q u b t ∧
    BVAt Q e o p t y ∧ BSqAt Q e o A B m q v e p n l (BVInsert Q (fun _ _ => False) x y) G ∧
    IntrinsicSum Q l d σ

/-- Three separate deletions from one grid, with repetitions. The only
    comparison across their losses is modulo the same p. -/
def BLoLine (Q : X → X → Prop) (e o A B r m q v p n : X)
    (G : X → X → Prop) (a b x y z : X) : Prop :=
  ∃ c σ d l k u t α β γ δ,
    BARead Q e o A B p (fun _ _ => False) c σ ∧
    BLoHit Q e o A B r m q v p n σ G a b x d ∧
    BLoHit Q e o A B r m q v p n σ G a b y l ∧
    BLoHit Q e o A B r m q v p n σ G a b z k ∧
    IntrinsicSum Q d l u ∧ IntrinsicSum Q u k t ∧ am_mul Q e o a a α ∧
    IntrinsicSum Q e e β ∧ IntrinsicSum Q β e γ ∧ IntrinsicSum Q α γ δ ∧ BVAt Q e o p δ t

theorem blo_zero (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (base : BARead Q e o A B p (fun _ _ => False) c σ)
    (hit : BLoHit Q e o A B r m q v p n σ G a b x d) :
    BSqFace Q e o A B m q v p n G ∨ SameRow Q d o := by
  obtain ⟨y,_,_,l,pair,_,_,_,pass,ld⟩ := hit
  rcases hs_row_cases w l σ with eq|ne
  · exact .inr ((an_group w).cancel ld
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).2 (am_rev eq))
  exact .inl ((bzk_mark w hr ar br mask path ij eight hp wide hf fe fy pv hn nn pair).mp
    ⟨c,σ,l,base,pass,ne⟩).2

/-- The common check must be the actual one. Otherwise all three losses
    vanish, placing a² + 3 at the zero residue in a separating box. -/
theorem blo_face (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s) (ws : BCeWide Q e o s p)
    (ab : BCeIn Q e o r a b) (line : BLoLine Q e o A B r m q v p n G a b x y z) :
    BSqFace Q e o A B m q v p n G := by
  obtain ⟨c,σ,d,l,k,u,t,α,β,γ,δ,base,left,mid,right,dl,uk,aa,ee,be,ag,obs⟩ := line
  rcases blo_zero w hr ar br mask path ij eight hp wide hf fe fy pv hn nn base left with face|do'
  · exact face
  rcases blo_zero w hr ar br mask path ij eight hp wide hf fe fy pv hn nn base mid with face|lo
  · exact face
  rcases blo_zero w hr ar br mask path ij eight hp wide hf fe fy pv hn nn base right with face|ko
  · exact face
  have uo := am_trans (am_rev ((rc_add_zero w lo).mp dl)) do'
  have to' := am_trans (am_rev ((rc_add_zero w ko).mp uk)) uo
  have size := (room.2.2.2 β γ ee be).1 a α δ (blo_pair ab).1 aa ag
  have blank := blo_equal w hp hs ws size room.2.1 obs (bv_equal w hp to')
  obtain ⟨d',a',_,hd,nd,_,da,_,ar',_⟩ := ab
  have ra : ZRational Q e o a := ⟨d',a',hd,nd,be_integer w ar',da⟩
  have hb := rc_succ (count_one w) ee
  exact (roc_live w hb be (ro_proper w ⟨a,zr_real w ra,aa⟩ (roc_nonnegative w (rc_succ hb be))
    ((ag_rows w am_refl am_refl blank).mp ag)).2).elim

#print axioms BLoHit
#print axioms BLoLine
#print axioms blo_zero
#print axioms blo_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
