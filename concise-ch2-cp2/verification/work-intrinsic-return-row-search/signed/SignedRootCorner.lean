import SignedRootRead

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

/-- Compare a translated point of the transverse line with any point
    sharing its two readings. Only this one corner needs separation. -/
theorem hs_corner_row (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (fb : H f b) (bx : N b x)
    (ey : Same Q e e y) (by' : Same Q f b y) : SameRow Q x y := by
  obtain ⟨c,cy⟩ := slide.toParallel.onto y
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have oc := (slide.toParallel.compare ne oe cy).mpr ey
  have fc : Aligned Q f c := by
    obtain ⟨l,lc⟩ := rot.1.right c
    have quiet : sx_quiet Q f l := rr_quiet rot.1.flip fe lc
      (fun t et ct => zero t ((oc t et).mpr ct))
    have el := (cover l).resolve_left (fun ⟨t,ft,lt⟩ => quiet t ft lt)
    have dc := (ir_aligned rot.1 ed lc).mp el
    exact total_aligned_flip ((m.1.2.2 df c).mp (total_aligned_flip dc))
  have bc := total_aligned_flip ((h.1.2.2 fb c).mp (total_aligned_flip fc))
  obtain ⟨s,sk⟩ := rot.1.right k
  obtain ⟨t,st⟩ := h.2.1.1 s
  have ft := (h.2.1.2.2 st f).mp ((ir_aligned rot.1 fe sk).mpr ek)
  have bt := (h.2.2 fb st).mp ((rot.1.edge fe sk).mpr (sym _ _ ke))
  have yt := ((rw_same sym).mpr by' t (rw_line.mpr ft)).mp bt
  have ct := ((rw_same sym).mpr (slide.along cy) t (rw_line.mpr ft)).mpr yt
  have row := (rw_line.mpr bc).resolve_right (fun none => none ⟨t,bt,ct⟩)
  exact pmx_row sym (pmx_of slide.toParallel) bx cy row

/-- If H agrees at the mark with the inverse of its partner, it
    commutes with R. On the translated corner this forces H and R
    themselves to agree, contradicting the contact on that line. -/
theorem hs_root_separates (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ed : R e d) (da : R d a) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (ei : H e i) (ia : H i a) (je : G j e) :
    ¬ SameRow Q i j := by
  intro ij
  obtain ⟨b,fb⟩ := h.1.1 f
  obtain ⟨p,bp⟩ := rot.1.left b
  have pi := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij fb fe bp ei
  obtain ⟨r,br⟩ := h.1.1 b
  obtain ⟨s,rs⟩ := rot.1.left r
  obtain ⟨l,pl⟩ := h.1.1 p
  have sl := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij br bp rs pl
  have la := rw_pair_congr h pl ia pi
  have dr : SameRow Q d r := by
    intro t
    obtain ⟨u,tu⟩ := rot.1.left t
    exact (rot.1.edge da tu).trans (((sl u).trans (la u)).symm.trans (rot.1.edge rs tu).symm)
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have ob : Same Q e o b := by
    have qb := oc_quiet sym h fb (fun t et => hs_perp_line rot fe (rw_align et))
    exact fun t et => ⟨fun q => (zero t q).elim,fun q => (qb t et q).elim⟩
  have ex := (slide.toParallel.compare ne oe bx).mp ob
  obtain ⟨v,xv⟩ := rot.1.left x
  obtain ⟨y,yv⟩ := h.1.2.1 v
  have pv := hs_turn_same rot.1 fe bp xv (slide.along bx)
  have ey : Same Q e e y :=
    hs_pair_same sym h ei yv (fun t et => (pi t).symm.trans (pv t et))
  have dv := rsl_read sym m df (hs_turn_same rot.1 ed ed xv ex)
  have by' : Same Q f b y :=
    hs_pair_same sym h br yv (fun t ft => (dr t).symm.trans (dv t ft))
  have xy := hs_corner_row sym rot fe zero slide oe ek ke cover ed m df h fb bx ey by'
  have xk := ((rw_same sym).mpr ex k (rw_line.mpr ek)).mp (sym _ _ ke)
  obtain ⟨u,xu,hit⟩ := hs_contact_on_line sym zero axes off ek ke turn xk
  obtain ⟨t,ut,tx⟩ := total_aligned_flip xu
  have uy : Aligned Q u y := ⟨t,ut,fun q => (tx q).trans (xy q)⟩
  exact hs_perp_line rot xv (total_aligned_flip ((h.1.2.2 yv u).mp uy)) hit

/-- The separating pair comes from a square root of R² at the mark.
    No fourth-power law, ordering, field, or complex label is assumed. -/
theorem hs_phase_forced (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ =>
    zero t ((slide.along no t ft).mp ((zn t).mp zt)))
  have nz : ¬ Origin Q z := fun q => ne ((rot.1.origin fe).mp ((rot.1.origin zf).mp q))
  obtain ⟨U,V,g,ez'⟩ := (axes ez).resolve_left
    (fun oz => nz (fun t h => zero t ((oz t).mpr h)))
  have m := ir_pair rot.1 (rw_motion_reflect sym axes off g)
  have df : ir_push R U d f := ⟨e,z,ed,zf,ez'⟩
  have fd := (m.1.2.2 df f).mpr (rw_align (.inl rfl))
  have ea := (ir_aligned rot.1 fe da).mp fd
  have na : ¬ Origin Q a := fun q => ne ((rot.1.origin ed).mpr ((rot.1.origin da).mpr q))
  obtain ⟨H,G,i,p,ei,ia⟩ := (roots a ea).resolve_left na
  have h := rw_motion_reflect sym axes off p
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  exact ⟨H,G,i,j,p,ei,je,hs_root_separates sym rot fe zero slide oe axes off
    ek ke cover turn ed da m df h ei ia je⟩

#print axioms hs_corner_row
#print axioms hs_root_separates
#print axioms hs_phase_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
