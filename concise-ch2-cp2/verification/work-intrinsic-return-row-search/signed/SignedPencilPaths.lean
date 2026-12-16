import SignedSlideBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Transport of the inverse partner through the perpendicular motion.
    This calculation uses the two contact laws alone. -/
theorem hs_partner_read (sym : ∀ x y, Q x y → Q y x) (rot : hs_perp_motion Q R)
    (h : sc_pair Q H G) (xb : ir_push R (fun i j => G j i) x b)
    (yu : H y u) (yv : R y v) (ut : R u t) : Q b v ↔ Q x t := by
  obtain ⟨i,j,ix,jb,ji⟩ := xb
  exact (rot.1.edge jb yv).symm.trans (((sc_swap sym h).2.2 ji yu).trans (rot.1.edge ix ut))

/-- Agreement at e determines all rows. Only the axis and the existence
    of an outside point in the negative sense are used for faithfulness. -/
theorem hs_pencil_balance (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (xa : H x a) (yu : H y u) (yv : R y v) (ut : R u t) :
    Q a v ↔ Q x t := by
  have other := ir_pair rot.1 (rb_shift_back (sc_swap sym h))
  obtain ⟨i,ei⟩ := h.1.1 e
  obtain ⟨j,ej⟩ := other.1.1 e
  have ij : SameRow Q i j := by
    intro k
    obtain ⟨l,lk⟩ := rot.1.right k
    obtain ⟨m,lm⟩ := h.1.1 l
    obtain ⟨n,mn⟩ := rot.1.left m
    exact (hs_slide_balance sym rot fe zero slide oe h ei lm lk mn).trans
      (hs_partner_read sym rot h ej lm lk mn).symm
  obtain ⟨C,p,sat⟩ := ge_saturate h
  obtain ⟨z,za⟩ := other.1.2.1 a
  have fixed := pmv_of (sc_join p (rb_shift_back other))
  have xz := rw_motion_fixed (x := x) (z := z) sym axes off fixed
    ⟨j,sat _ _ _ ei ij,ej⟩ ⟨a,sat _ _ _ xa (fun _ => Iff.rfl),za⟩
  exact (hs_partner_read sym rot h za yu yv ut).trans (xz t).symm

/-- Move the composite across the comparison once, then move its two
    factors separately. The opposite orders agree on every test. -/
theorem hs_pencil_commute (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (m : sc_pair Q A B)
    (xa : H x a) (ab : A a b) (xc : A x c) (cd : H c d) :
    SameRow Q b d := by
  intro k
  obtain ⟨y,yk⟩ := rot.1.right k
  obtain ⟨p,yp⟩ := h.1.1 y
  obtain ⟨q,pq⟩ := rot.1.left p
  obtain ⟨i,pi⟩ := m.1.1 p
  obtain ⟨j,ij⟩ := rot.1.left i
  have both : Q b k ↔ Q x j := hs_pencil_balance sym rot fe zero slide oe axes off
    (sc_join h m) ⟨a,xa,ab⟩ ⟨p,yp,pi⟩ yk ij
  have left := hs_pencil_balance sym rot fe zero slide oe axes off h cd yp yk pq
  have right := hs_pencil_balance sym rot fe zero slide oe axes off m xc pi pq ij
  exact both.trans (left.trans right).symm

/-- Give one relation all the output names in each of its rows. The same
    representative works for every pair and every destination. -/
theorem hs_pencil_paths (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q)
    (p : sc_pair Q P T) :
    ∃ U, sc_pair Q U T ∧ (∀ x y, P x y → U x y) ∧
      ∀ A B a, sc_pair Q A B → A e a → op_path U A B e a := by
  obtain ⟨U,pair,sat⟩ := ge_saturate p
  have inc : ∀ x y, P x y → U x y := fun _ _ h => sat _ _ _ h (fun _ => Iff.rfl)
  refine ⟨U,pair,inc,?_⟩
  intro A B a m ea
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  obtain ⟨c,bc⟩ := p.1.1 b
  obtain ⟨z,cz⟩ := m.1.1 c
  obtain ⟨d,da⟩ := m.2.1.2.1 a
  obtain ⟨i,bi⟩ := m.1.1 b
  obtain ⟨j,ij⟩ := m.2.1.1 i
  have ja := comm m (sc_swap sym m)
    bi ij be ea
  have idrow := rw_pair_congr (rb_shift_back (sc_swap sym m)) ij da ja
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨v,dv⟩ := p.1.1 d
  have uz := comm m p bi iu bc cz
  have uv := rw_pair_congr p iu dv idrow
  exact ⟨b,c,d,z,be,inc _ _ bc,cz,da,sat _ _ _ dv (fun k => (uv k).symm.trans (uz k))⟩

theorem hs_pencil_axes (zero : Origin Q o)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases roots a al with oa|⟨H,J,i,m,ei,ia⟩
  · exact .inl (fun k => ⟨fun h => (zero k h).elim,fun h => (oa k h).elim⟩)
  exact .inr ⟨_,_,pmv_join m m,i,ei,ia⟩

/-- The closed paths in the old grid need no separate input. -/
theorem hs_order_grid (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q) (zero : Origin Q o)
    (off : ¬ ∀ y, Aligned Q e y)
    (phase : ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ U, dc_grid Q e o U := by
  obtain ⟨P,T,i,j,p,ei,je,sep⟩ := phase
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  obtain ⟨U,pair,inc,paths⟩ := hs_pencil_paths (e := e) sym comm
    (rw_motion_reflect sym axes off p)
  refine ⟨U,⟨T,i,j,pmv_of pair,inc _ _ ei,je,sep⟩,?_⟩
  intro a al
  rcases roots a al with oa|⟨H,J,k,m,ek,ka⟩
  · exact .inl (fun l => ⟨fun h => (oa l h).elim,fun h => (zero l h).elim⟩)
  exact .inr ⟨H,J,k,m,ek,ka,paths _ _ a (rw_motion_reflect sym axes off (pmv_join m m))
    ⟨k,ek,ka⟩⟩

theorem hs_pencil_grid (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y)
    (phase : ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ U, dc_grid Q e o U := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  have comm : hs_pair_order Q := by
    intro H G A B x a b c d h p xa ab xc cd
    exact hs_pencil_commute sym rot fe zero slide oe axes off h p xa ab xc cd
  exact hs_order_grid sym comm zero off phase roots

#print axioms hs_partner_read
#print axioms hs_pencil_balance
#print axioms hs_pencil_commute
#print axioms hs_pencil_paths
#print axioms hs_pencil_axes
#print axioms hs_order_grid
#print axioms hs_pencil_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
