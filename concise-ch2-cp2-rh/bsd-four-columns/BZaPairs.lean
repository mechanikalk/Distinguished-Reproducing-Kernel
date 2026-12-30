import BZaPairsInner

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {F₄ : X → X → X → X → X → Prop}

/-- For one fixed x the y=x row costs at most p copies.
    The remaining rows together cost at most twice that amount. -/
theorem bza_pairs_row (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (x : X) (hc : rc_count Q e o c) (cc : IntrinsicSum Q c c d)
    (pc : am_mul Q e o p c r) (pd : am_mul Q e o p d q) (qr : IntrinsicSum Q q r m)
    (law : ∀ y z a, rc_count Q e o y → Smaller Q e o y p →
      rc_count Q e o z → Smaller Q e o z p → K y z a →
      Box Q e o a c ∧ (¬ SameRow Q x y → ¬ SameRow Q x z → ¬ SameRow Q y z → SameRow Q a o))
    (read : BYzSum Q e o p (fun y a => BYzSum Q e o p (K y) a) b) : Box Q e o b m := by
  have hr := count_mul w hp hc pc
  have diag : ∀ y a, rc_count Q e o y → Smaller Q e o y p → SameRow Q x y →
      BYzSum Q e o p (K y) a → Box Q e o a r := by
    intro y a hy yp _ scan
    refine bza_pairs_bound w hc pc ?_ scan
    exact fun z v hz zp hit => (law y z v hy yp hz zp hit).1
  obtain ⟨u,v,scan,box,uv⟩ := bza_pairs_cut w x hr diag read
  have hd := count_add w hc hc cc
  refine be_plus w (bza_pairs_bound w hd pd ?_ scan) box uv qr
  rintro y a hy yp (ao|⟨ne,line⟩)
  · exact ⟨o,rc_null am_refl,⟨d,hd,((an_group w).reversible.toProbeSum.zero
      (ra_origin w) d).1⟩,.inl ao⟩
  exact bza_pairs_off w hp hc cc ne (fun z b => law y z b hy yp) line

/-- Only paired positions contribute. Bound the actual four scans
    by three copies of p² times the individual cost. -/
theorem bza_pairs (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hc : rc_count Q e o c) (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (pc : am_mul Q e o p c r) (pr : am_mul Q e o p r s) (vs : am_mul Q e o v s t)
    (cost : ∀ x y z i a, rc_count Q e o x → Smaller Q e o x p →
      rc_count Q e o y → Smaller Q e o y p → rc_count Q e o z → Smaller Q e o z p →
      rc_count Q e o i → Smaller Q e o i p → F₄ x y z i a →
      Box Q e o a c ∧ (¬ BZaPair Q x y z i → SameRow Q a o))
    (read : BZaSum Q e o p F₄ b) : Box Q e o b t := by
  have grp := an_group w
  have hu := rc_succ (count_one w) two
  have hr := count_mul w hp.1 hc pc
  obtain ⟨d,_,uc⟩ := cd_mul w hu hc
  obtain ⟨q,_,ur⟩ := cd_mul w hu hr
  obtain ⟨m,hm,vr⟩ := cd_mul w (rc_succ hu three) hr
  have cc := ad_right w grp two am_one_left am_one_left uc
  have qr := ad_right w grp three ur am_one_left vr
  let L := fun x y z a => BYzSum Q e o p (F₄ x y z) a
  have scan : BYzSum Q e o p (fun x j =>
    BYzSum Q e o p (fun y a => BYzSum Q e o p (L x y) a) j) b := read
  refine bza_pairs_bound w hm (packet_commute w vr pr vs) ?_ scan
  intro x j hx xp line
  refine bza_pairs_row (K:=L x) w hp.1 x hc cc pc (packet_commute w uc pc ur) qr ?_ line
  intro y z a hy yp hz zp last
  exact bza_pairs_inner w hp.1 hc (fun i t => cost x y z i t hx xp hy yp hz zp) last

#print axioms bza_pairs_row
#print axioms bza_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
