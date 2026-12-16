import SignedOrbitForce

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- A move with column v takes x to y while the partner takes v to e.
    The two tests for a and b share a mixed corner. Each of the six
    moves may initially have its own pair of forward relations. -/
def hs_rectangle (Q : X → X → Prop) (e : X) :=
  let step (v x y : X) := ∃ H G, pmv_pair Q H G ∧ H x y ∧ G v e
  ∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨
    ∃ u v p q t, step v e u ∧ step v u a ∧ step q e p ∧ step q p b ∧
      step v p t ∧ step q u t

theorem hs_rectangle_single (joint : hs_rectangle Q e) : hs_interchange Q e := by
  intro a ea
  rcases joint a a ea ea with z|z|⟨u,v,_,_,_,first,second,_⟩
  · exact .inl z
  · exact .inl z
  exact .inr ⟨u,v,first,second⟩

/-- Three placements sharing the column can be made by a single
    pair. Enlarge the first leg to include equal output names. -/
theorem hs_rectangle_leg (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x) (test : hs_interchange Q e)
    (first : ∃ H G, pmv_pair Q H G ∧ H e u ∧ G v e)
    (second : ∃ H G, pmv_pair Q H G ∧ H u a ∧ G v e)
    (third : ∃ H G, pmv_pair Q H G ∧ H p t ∧ G v e) :
    ∃ H G, sc_pair Q H G ∧ H e u ∧ H u a ∧ H p t := by
  obtain ⟨H,G,h,eu,ve⟩ := first
  obtain ⟨_,_,m,ua,ve'⟩ := second
  obtain ⟨_,_,r,pt,ve''⟩ := third
  have g := hs_orbit_reflect sym zero off test h
  obtain ⟨i,ui⟩ := g.1.1 u
  obtain ⟨j,pj⟩ := g.1.1 p
  have ia := hs_orbit_agree sym (fun al => hs_orbit_axes zero test al) off h m ve ve' ui ua
  have jt := hs_orbit_agree sym (fun al => hs_orbit_axes zero test al) off h r ve ve'' pj pt
  obtain ⟨U,g',sat⟩ := ge_saturate g
  exact ⟨U,G,g',sat _ _ _ eu (fun _ => Iff.rfl),sat _ _ _ ui ia,sat _ _ _ pj jt⟩

/-- Commuting actions with repeated placements furnish the same
    mixed corner, even when its two initial names differ. -/
theorem hs_rectangle_of (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x)
    (test : hs_interchange Q e) (comm : hs_pair_order Q) : hs_rectangle Q e := by
  intro a b ea eb
  have roots := hs_orbit_roots sym zero off test
  rcases roots a ea with z|⟨H,G,u,h,eu,ua⟩
  · exact .inl z
  rcases roots b eb with z|⟨A,B,p,m,ep,pb⟩
  · exact .inr (.inl z)
  obtain ⟨v,ve⟩ := h.2.1.2.1 e
  obtain ⟨q,qe⟩ := m.2.1.2.1 e
  obtain ⟨t,pt⟩ := h.1.1 p
  obtain ⟨w,uw⟩ := m.1.1 u
  have wt := comm h m eu uw ep pt
  obtain ⟨U,g,sat⟩ := ge_saturate m
  exact .inr (.inr ⟨u,v,p,q,t,⟨H,G,pmv_of h,eu,ve⟩,⟨H,G,pmv_of h,ua,ve⟩,
    ⟨A,B,pmv_of m,ep,qe⟩,⟨A,B,pmv_of m,pb,qe⟩,⟨H,G,pmv_of h,pt,ve⟩,
    ⟨U,B,pmv_of g,sat _ _ _ uw wt,qe⟩⟩)


/-- Move one action past two uses of the other, keeping every
    possible choice of intermediate names. -/
theorem hs_rectangle_double (h : sc_pair Q H G) (m : sc_pair Q A B)
    (comm : ∀ {x y z}, Chain H A x y → Chain A H x z → SameRow Q y z) :
    ∀ {x y z}, Chain (Chain H H) A x y → Chain A (Chain H H) x z → SameRow Q y z := by
  rintro x y z ⟨v,⟨u,xu,uv⟩,vy⟩ ⟨r,xr,t,rt,tz⟩
  obtain ⟨j,uj⟩ := m.1.1 u
  obtain ⟨k,jk⟩ := h.1.1 j
  have jt := comm (x := x) (y := j) (z := t) ⟨u,xu,uj⟩ ⟨r,xr,rt⟩
  have yk := comm (x := u) (y := y) (z := k) ⟨v,uv,vy⟩ ⟨j,uj,jk⟩
  have kz := rw_pair_congr h jk tz jt
  exact fun l => (yk l).trans (kz l)

/-- Both axes of a square can now be doubled. The mixed corner
    forces the first interchange at the base, hence at every point. -/
theorem hs_rectangle_squares (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x) (test : hs_interchange Q e)
    (h : sc_pair Q H G) (m : sc_pair Q A B) (eu : H e u) (ut : A u t)
    (ep : A e p) (pt : H p t) :
    ∀ {x y z}, Chain (Chain H H) (Chain A A) x y →
      Chain (Chain A A) (Chain H H) x z → SameRow Q y z := by
  have eq := hs_pair_faithful sym (fun al => hs_orbit_axes zero test al) off (sc_join h m) (sc_join m h) ⟨u,eu,ut⟩ ⟨p,ep,pt⟩
  intro x y z left right
  exact hs_rectangle_double h (sc_join m m) (fun xy xz k =>
    (hs_rectangle_double m h (fun uv uw j => (eq.1 uw uv j).symm) xz xy k).symm) left right

/-- A prescribed paired action agrees with the two steps selected
    for its endpoint. This uses only faithfulness at e. -/
theorem hs_rectangle_order (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x) (ne : ¬ Origin Q e)
    (joint : hs_rectangle Q e) : hs_pair_order Q := by
  have test := hs_rectangle_single joint
  intro H G A B x i j l n h m xi ij xl ln
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨b,eb⟩ := m.1.1 e
  rcases joint a b (h.1.aligned ea) (m.1.aligned eb) with za|zb|⟨u,v,p,q,t,r,s',d,g,r',d'⟩
  · exact (ne ((sc_origin h ea).mpr za)).elim
  · exact (ne ((sc_origin m eb).mpr zb)).elim
  obtain ⟨U,V,f,eu,ua,pt⟩ := hs_rectangle_leg sym zero off test r s' r'
  obtain ⟨D,P,c,ep,pb,ut⟩ := hs_rectangle_leg sym zero off test d g d'
  have left := sc_join f f
  have right := sc_join c c
  have hh := hs_pair_faithful sym (fun al => hs_orbit_axes zero test al) off
    h left ea ⟨u,eu,ua⟩
  have mm := hs_pair_faithful sym (fun al => hs_orbit_axes zero test al) off
    m right eb ⟨p,ep,pb⟩
  obtain ⟨i',xi'⟩ := left.1.1 x
  obtain ⟨j',ij'⟩ := right.1.1 i'
  obtain ⟨l',xl'⟩ := right.1.1 x
  obtain ⟨n',ln'⟩ := left.1.1 l'
  obtain ⟨w,iw⟩ := right.1.1 i
  obtain ⟨y,ly⟩ := left.1.1 l
  have wj := rw_pair_congr right iw ij' (hh.1 xi xi')
  have yn := rw_pair_congr left ly ln' (mm.1 xl xl')
  have both := hs_rectangle_squares sym zero off test f c eu ut ep pt
    (x := x) (y := j') (z := n') ⟨i',xi',ij'⟩ ⟨l',xl',ln'⟩
  intro k
  exact ((mm.1 ij iw k).trans (wj k)).trans
    ((both k).trans (((hh.1 ln ly k).trans (yn k)).symm))

#print axioms hs_rectangle
#print axioms hs_rectangle_single
#print axioms hs_rectangle_leg
#print axioms hs_rectangle_of
#print axioms hs_rectangle_double
#print axioms hs_rectangle_squares
#print axioms hs_rectangle_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
