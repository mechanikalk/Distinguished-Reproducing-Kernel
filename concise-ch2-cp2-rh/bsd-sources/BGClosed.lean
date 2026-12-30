import BGLink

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

variable {S₀ : X → Prop}

/-- Closure only under measured finite lines on rational points.
    No rule of row invariance, height bound or generation premise. -/
def BGClosed (Q : X → X → Prop) (e o n c : X) (S : X → Prop) : Prop :=
  ∀ x U y V z Z, BJPoint Q e o c x U → BJPoint Q e o c y V → BJPoint Q e o c z Z →
    BJThird Q e o n x U y V z → S x → S y → S z

theorem bg_single (w : rw_marked Q e o f M D P)
    (curve : BSDCubic Q e o K L i p n c) (Wn : IntrinsicSum Q W n o) :
    BGClosed Q e o n c (fun x => SameRow Q x W) := by
  intro x U y V z Z pt _ _ line xW yW
  obtain ⟨_,_,_,_,_,_,test⟩ := line
  have hit := (test.resolve_left (fun h => h.1 (am_trans xW (am_rev yW)))).2
  have xo := (ag_rows w (am_rev xW) am_refl am_refl).mp Wn
  exact (bp_contact_live w curve.1 pt.2.2 hit ((bp_blank w curve pt.1 pt.2.2 xo).mpr am_refl)).elim

theorem bg_original (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (Wn : IntrinsicSum Q W n o) :
    BJThird Q e o n W o n j e ∧ BJThird Q e o n W o e q n := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have first : BPLineAt Q e o n e o W o := ⟨o,o,Wn,am_one_left,(zero o).2⟩
  have nj := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  have nq := (count_prime_three w two (an_swap w en)).2.1
  have wn : ¬ SameRow Q W n := fun eq => nj (grp.single ((ri_double w two).mp nn)
    ((ag_rows w eq am_refl am_refl).mp Wn))
  have we : ¬ SameRow Q W e := fun eq => nq (grp.single en
    ((ag_rows w eq am_refl am_refl).mp Wn))
  obtain ⟨l,wl⟩ := grp.reversible.toProbeSum.total W e
  exact ⟨⟨e,o,e,Wn,(zero e).1,am_one_left,
      .inl ⟨wn,o,first,⟨j,j,(ri_double w two).mp nn,am_one_left,(zero j).2⟩⟩⟩,
    ⟨e,l,e,wl,bp_swap w Wn (zero e).1 wl,am_one_left,
      .inl ⟨we,o,first,⟨q,q,en,am_one_left,(zero q).2⟩⟩⟩⟩

theorem bg_replace (w : rw_marked Q e o f M D P)
    (line : BJThird Q e o n x U y V z) (same : SameRow Q z b) : BJThird Q e o n x U y V b := by
  obtain ⟨m,l,v,xy,lz,mm,test⟩ := line
  exact ⟨m,l,v,xy,(ag_rows w am_refl same am_refl).mp lz,mm,test⟩

/-- Closing under the lines already makes changing an abscissa
    representative harmless, including at the anchor itself. -/
theorem bg_rows (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (anchor : BJPoint Q e o c W o) (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (closed : BGClosed Q e o n c S₀) (base : S₀ W) (start : S₀ n)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (same : SameRow Q x y) (keep : S₀ x) : S₀ y := by
  rcases hs_row_cases w x W with eq|ne
  · have se := closed W o n j e q anchor npt ept (bg_original w two en nn Wn).1 base start
    have ref := bj_reference w two en nn Wn
    exact closed e q n j y V ept npt other (bg_replace w ref (am_trans (am_rev eq) same)) se start
  obtain ⟨_,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  have live := fun h => ne ((an_group w).cancel (an_swap w xr) (an_swap w Wn)
    ((bp_blank w curve pt.1 pt.2.2 xr).mp h))
  obtain ⟨z,Z,_,_,_,_,_,out,_,_,_,_,_,_,_,_,_,_,left,right,_⟩ :=
    bg_anchor w kc lc hi hp pn two en curve nn qj Wn pt live
  have sz := closed W o x U z Z anchor pt out left base keep
  exact closed W o z Z y V anchor out other (bg_replace w right same) base sz

#print axioms BGClosed
#print axioms bg_single
#print axioms bg_original
#print axioms bg_replace
#print axioms bg_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
