import NativeTranslationWeak

/-! The oblique point comes from applying the candidate motion to the transverse mark. No compatible addition is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (d : MotionCore Q e f o) (m : PivotMove Q e f o a M)
include d m

theorem PivotMove.axis_rows (h : AlongPencil Q f D) (v : D o o) : FixedRows Q o e D := by
  have g := m.gap
  have t := h.toRespectsPencils
  have l := along_fixed d g h v
  obtain ⟨_,z⟩ := m.skew d
  obtain ⟨_,_,b,bf,r⟩ := tilt_corner d g z
  obtain ⟨x,bx⟩ := b.right e
  have w := axis_pull d g b (preserve_first d g t b bf r.1 l) (preserve_second d g t b bf r.2 l) bx
  have i : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact axis_pull d g i (preserve_first d g t i rfl (tilt_source d g b bf r bx) w)
    (preserve_second d g t i rfl (upright_live d g) l) rfl

theorem PivotMove.observed (h : AlongPencil Q f D) (v : D o o) (b : Bridge Q Q N) :
    PreservesReading Q N D e := by
  obtain ⟨_,ne⟩ := b.left e
  obtain ⟨_,nf⟩ := b.left f
  rcases bridge_visible d m.gap b ne nf with r|s
  · exact preserve_first d m.gap h.toRespectsPencils b ne r (m.axis_rows d h v)
  exact preserve_first d m.gap h.toRespectsPencils b nf s (along_fixed d m.gap h v)

theorem PivotMove.back (mx : M x u) (my : M y w) (s : Same Q e u w) : Same Q e x y := by
  obtain ⟨_,n,na⟩ := (m.wings d).2
  have i : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have fix := m.observed d (m.1.compose n) ⟨_,m.2.2.1,na⟩ i
  obtain ⟨_,l⟩ := n.total u
  obtain ⟨_,r⟩ := n.total w
  exact link (fix ⟨_,mx,l⟩ rfl rfl) (link (n.keep (d.gap_unit m.gap) s l r)
    (flip (fix ⟨_,my,r⟩ rfl rfl)))

theorem PivotMove.radial (i : ImagePoint Q e o x) : Radial Q e x := by
  obtain ⟨u,t⟩ := m.1.total x
  have g := m.gap
  have j := (d.gap_low g u).mpr (link ((d.gap_low g x).mp i) (m.1.stays t))
  rcases j with rfl|⟨_,n,no',nu⟩
  · exact .inl (d.gap_unique g (image_self Q e o) i (m.back d m.2.1 t ident))
  right
  rintro ⟨k,l,r⟩
  have nk : ¬ Origin Q k := fun a => a e (d.symm _ _ l)
  have same : Same Q k e x := by
    intro w rw
    exact ⟨fun h => (rw.resolve_right (fun miss => miss ⟨e,d.symm _ _ l,d.symm _ _ h⟩)) ▸ r,
      fun h => (rw.resolve_right (fun miss => miss ⟨x,d.symm _ _ r,d.symm _ _ h⟩)) ▸ l⟩
  have stop := (n.compare nk no' nu).mpr (m.1.keep nk same m.2.1 t)
  exact d.origin k ((stop k (.inl rfl)).mpr l)

theorem PivotMove.round (h : AlongPencil Q f D) (v : D o o) (t : D x y) : SameRow Q x y := by
  intro k
  obtain ⟨_,_,n,nk,i,_⟩ := d.orbits k
  obtain ⟨_,nx⟩ := n.left x
  obtain ⟨_,ny⟩ := n.left y
  exact (n.edge nx nk).trans ((m.observed d h v n t nx ny _ (m.radial d i)).trans
    (n.edge ny nk).symm)

#print axioms PivotMove.axis_rows
#print axioms PivotMove.observed
#print axioms PivotMove.back
#print axioms PivotMove.radial
#print axioms PivotMove.round
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
