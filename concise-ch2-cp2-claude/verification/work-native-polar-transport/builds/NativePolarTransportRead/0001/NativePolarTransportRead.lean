import NativePolarTransportRegenerate

/-! The constant row identifies the unit on the base carrier. Both
readings use the compact metric, regardless of the input table's sign.
The determinant comparison keeps the denominator on the right. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation AreaLaw
variable {X : Type} {Q R : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y q t : X}

theorem measure_under (g : Equivalent Q R) (s : Bool) :
    Measure Q e s x y q t ↔ Measure R e s x y q t := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  refine and_congr (g.form _ _ _ _ _) (and_congr (g.form _ _ _ _ _)
    (and_congr (g.times _ _ _ _) (and_congr (not_congr (g.origin _)) ?_)))
  exact and_congr (g.form _ _ _ _ _) (and_congr (g.form _ _ _ _ _)
    (and_congr (g.times _ _ _ _) (and_congr (g.times _ _ _ _) (g.plus _ _ _ _))))

theorem measure_direct (p : Spine Q e f o) (a : Anchor Q e) (s : Bool) (x y q t : X) :
    Measure Q e s x y q t ↔ Projective.metric Q e s x y q t := by
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  have ar := area_product_iff p
  refine Iff.trans ?_ (direct_gram p a s x y q t)
  constructor
  · rintro ⟨u,v,d,b,r,j,xx,yy,diag,nd,xy,yx,cross,td,sum⟩
    obtain ⟨_,g⟩ := p.incidence.make p.moves diag.1 cross.1
    obtain ⟨_,h⟩ := p.incidence.make p.moves cross.2.1 diag.2.1
    obtain ⟨_,qd⟩ := p.product sum.2.1 diag.2.2.1
    have uv := (mul _ _ _).mp diag
    have br := (mul _ _ _).mp cross
    have div := (mul _ _ _).mp td
    have sub := (area_complement p div qd nd).mpr ((add _ _ _).mp sum)
    exact ⟨u,v,b,r,_,_,d,j,_,xx,yy,xy,yx,g,h,(ar _ _ _).mpr uv,nd,(ar _ _ _).mpr br,
      (area_by_columns p g h uv br _).mpr sub,(ar _ _ _).mpr qd,(ar _ _ _).mpr div⟩
  · rintro ⟨u,v,b,r,_,_,d,j,_,xx,yy,xy,yx,g,h,diag,nd,cross,area,qd,td⟩
    have uv := (ar _ _ _).mp diag
    have br := (ar _ _ _).mp cross
    have div := (ar _ _ _).mp td
    have sub := (area_by_columns p g h uv br _).mp area
    have sum := (area_complement p div ((ar _ _ _).mp qd) nd).mp sub
    exact ⟨u,v,d,b,r,j,xx,yy,(mul _ _ _).mpr uv,nd,xy,yx,(mul _ _ _).mpr br,
      (mul _ _ _).mpr div,(add _ _ _).mpr sum⟩

variable (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
variable (s : Bool) (k : Agree K (Dual Q e s))
include p a c s k

theorem read_unit (x : X) : (∃ w, ConstantRow K w x) ↔ x=e := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have val := (l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a s).mpr k
  obtain ⟨u,rfl⟩ := l.onto x
  have unit := (recognize m.panel val).unit u
  have test : (∃ v, ConstantRow (Table K Flag.point) v u) ↔
      ∃ w, ConstantRow K w u.point := l.witness fun _ => l.constant
  exact test.symm.trans (unit.trans
    ⟨fun eq => eq ▸ rfl,fun eq => l.single (.inl eq.symm) eq⟩)

theorem read_sign : Pole K ↔ s=false := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have val := (l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a s).mpr k
  exact l.pole.symm.trans (area_sign m val)

theorem read_both : Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) := by
  have g : Equivalent (TableEdges K) Q :=
    fun x y => (k.table x y).trans (table_edges p a c s x y).symm
  have reading (x y q t : X) : Measure (TableEdges K) e true x y q t ↔
      Projective.metric Q e true x y q t :=
    (measure_under g true).trans (measure_direct p a true x y q t)
  have unit := read_unit p a c s k
  obtain ⟨w,row⟩ := (unit e).mpr rfl
  have at_unit (U : X → Prop) : (∃ o j, ConstantRow K o j ∧ U j) ↔ U e :=
    ⟨fun ⟨v,j,r,h⟩ => (unit j).mp ⟨v,r⟩ ▸ h,fun h => ⟨w,e,row,h⟩⟩
  exact ⟨fun x y q => (at_unit (fun j => Distance (TableEdges K) j true x y q)).trans
      (exists_congr fun t => reading x y q t),
    fun x y t => (at_unit (fun j => Angle (TableEdges K) j true x y t)).trans
      (exists_congr fun q => reading x y q t)⟩

#print axioms measure_under
#print axioms measure_direct
#print axioms read_unit
#print axioms read_sign
#print axioms read_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
