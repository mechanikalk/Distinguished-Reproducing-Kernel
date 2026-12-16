import SignedFrameData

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

/- This calculation precedes the choice of any scalar operations. -/

/-- Perpendicularity extends from the image to its entire line. -/
theorem hs_perp_line (rot : hs_perp_motion Q R) (xp : R x p)
    (pt : Aligned Q p t) : ¬ Q x t := by
  obtain ⟨u,ut⟩ := rot.1.right t
  exact rot.2 u t ut x ((ir_aligned rot.1 xp ut).mpr pt)

theorem hs_read_aligned (sym : ∀ x y, Q x y → Q y x)
    (h : Same Q f z y) (fi : Aligned Q f i) : Q i z ↔ Q i y := by
  obtain ⟨t,ft,ti⟩ := fi
  have eq : Q z i ↔ Q y i :=
    (rw_column sym ti).symm.trans ((h t ft).trans (rw_column sym ti))
  exact ⟨fun a => sym _ _ (eq.mp (sym _ _ a)),fun a => sym _ _ (eq.mpr (sym _ _ a))⟩

/-- An actual contact supplies the nonempty test needed for comparison. -/
theorem hs_parallel_read (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q N) (xu : N x u) (yv : N y v)
    (s : Same Q k x y) : Q u k ↔ Q v k := by
  have live (h : ¬ Origin Q k) : Q u k ↔ Q v k :=
    (m.compare h xu yv).mp s k (.inl rfl)
  exact ⟨fun h => (live (fun z => z _ (sym _ _ h))).mp h,
    fun h => (live (fun z => z _ (sym _ _ h))).mpr h⟩

/-- Compare the two ends of the slide through the origin. The intermediate
    point z is a preimage of y. No uniqueness of representatives is used. -/
theorem hs_slide_swap (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) (no : N n o)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) (yv : R y v) (nk : R n k) :
    Q a v ↔ Q b k := by
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  obtain ⟨p,zp⟩ := rot.1.left z
  obtain ⟨i,ia⟩ := rot.1.right a
  obtain ⟨j,jb⟩ := rot.1.right b
  obtain ⟨c,cp⟩ := h.2.1.2.1 p
  have fi := (ir_aligned rot.1 fe ia).mpr ((h.1.2.2 ea e).mp (rw_align (.inl rfl)))
  have first : Q a v ↔ Q a p := (rot.1.edge ia yv).symm.trans
    ((hs_read_aligned sym (slide.along zy) fi).symm.trans (rot.1.edge ia zp))
  have oz : Same Q c o z := by
    intro t ct
    have pt := total_aligned_flip ((h.2.1.2.2 cp t).mp (total_aligned_flip (rw_align ct)))
    exact ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot zp pt q).elim⟩
  have middle : Q a p ↔ Q b p := (h.2.2 ea cp).symm.trans
    ((hs_parallel_read sym slide.toParallel oe zy oz).trans (h.2.2 yb cp))
  have yo : Same Q j y o := by
    intro t jt
    obtain ⟨d,td⟩ := rot.1.left t
    have bd := (ir_aligned rot.1 jb td).mp (rw_align jt)
    have dy := (h.1.2.2 yb d).mpr (total_aligned_flip bd)
    exact ⟨fun q => (rot.2 y v yv d dy ((rot.1.edge td yv).mp (sym _ _ q))).elim,
      fun q => (zero t q).elim⟩
  have zn : Q z j ↔ Q n j :=
    hs_parallel_read sym (parallel_reverse slide.toParallel) zy no yo
  have last : Q j z ↔ Q j n :=
    ⟨fun q => sym _ _ (zn.mp (sym _ _ q)),fun q => sym _ _ (zn.mpr (sym _ _ q))⟩
  exact first.trans (middle.trans ((rot.1.edge jb zp).symm.trans
    (last.trans (rot.1.edge jb nk))))

/-- The identity pair removes the unknown preimage of the origin. -/
theorem hs_slide_balance (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) (yv : R y v) (bt : R b t) :
    Q a v ↔ Q e t := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨k,nk⟩ := rot.1.left n
  exact (hs_slide_swap sym rot fe zero slide oe no h ea yb yv nk).trans
    (hs_slide_swap sym rot fe zero slide oe no (sc_refl Q) rfl rfl bt nk).symm

/-- The slide predecessor and a point sent to f by R have the same
    row. This is the identity case of the two-ended comparison. -/
theorem hs_slide_preimage (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (no : N n o) (zf : R z f) : SameRow Q z n := by
  obtain ⟨k,nk⟩ := rot.1.left n
  have fk : SameRow Q f k := by
    intro y
    obtain ⟨v,yv⟩ := rot.1.left y
    exact (rot.1.edge fe yv).trans ((hs_slide_swap sym rot fe zero slide oe no
      (sc_refl Q) rfl rfl yv nk).trans ⟨sym _ _,sym _ _⟩)
  intro y
  obtain ⟨v,yv⟩ := rot.1.left y
  exact (rot.1.edge zf yv).trans ((fk v).trans (rot.1.edge nk yv).symm)

#print axioms hs_perp_line
#print axioms hs_read_aligned
#print axioms hs_parallel_read
#print axioms hs_slide_swap
#print axioms hs_slide_balance
#print axioms hs_slide_preimage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
