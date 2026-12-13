import NativePolarTransportOperationsMarks

/-! A return would make all marks finite. On these sites, translation
by a mark is an injection and thus onto. This supplies subtraction
within the marks, enough to reflect one colour of the squares. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation
open NativeIncidencePlane (Origin Plus Times Opposite)
open PencilMoves (zero_axis product_axis)
open Projective (Mark plus)
variable {X : Type} {Q : X → X → Prop} {e f o x y z j : X} {C S : X → Prop}
variable (p : Spine Q e f o)
include p

theorem finite_marks (mj : Mark Q e j) (last : plus Q e j e o) :
    ∃ S, FiniteSites S ∧ ∀ x, S x ↔ Mark Q e x := by
  have ho := p.origin
  let Prefix := fun a => ∃ T : X → Prop, FiniteSites T ∧ T o ∧ T a ∧
    (∀ b, T b → Mark Q e b) ∧ ∀ b, T b → b=a ∨ ∃ c, T c ∧ plus Q e b e c
  have path : Prefix j := by
    refine mj.induction Prefix ?_ ?_
    · intro a ha
      have eq := p.pin ha
      subst a
      refine ⟨_,FiniteSites.empty.insert (x:=o) (fun f => f),.inr rfl,.inr rfl,?_,?_⟩
      · rintro _ (f|rfl)
        · exact False.elim f
        · exact Mark.zero ho
      · exact fun _ g => .inl (g.resolve_left (fun f => f))
    · rintro x y mx ⟨T,ft,to',tx,sub,next⟩ inc
      have old (a) (ha : T a) : a=x ∨ ∃ b, T b ∧ plus Q e a e b := next a ha
      rcases ft.find (fun t => t=y) (fun t ht => axis_split p
        (sub t ht).radial inc.2.2.1) with ⟨_,ty,rfl⟩|new
      · refine ⟨T,ft,to',ty,sub,?_⟩
        intro a ha
        rcases old a ha with rfl|g
        · exact .inr ⟨_,ty,inc⟩
        · exact .inr g
      · refine ⟨_,ft.insert (fun hy => new _ hy rfl),.inl to',.inr rfl,?_,?_⟩
        · rintro a (ha|rfl)
          · exact sub _ ha
          · exact mx.step inc
        · rintro a (ha|rfl)
          · rcases old a ha with rfl|⟨b,hb,s⟩
            · exact .inr ⟨_,.inr rfl,inc⟩
            · exact .inr ⟨b,.inl hb,s⟩
          · exact .inl rfl
  obtain ⟨T,ft,to',tj,sub,next⟩ := path
  refine ⟨T,ft,fun x => ⟨sub _,fun mx => mx.induction T
    (fun a ha => ((p.pin ha).symm) ▸ to') ?_⟩⟩
  intro a b _ ta s
  have follow : ∃ c, T c ∧ plus Q e a e c := by
    rcases next a ta with eq|hit
    · exact ⟨_,to',eq.symm ▸ last⟩
    · exact hit
  obtain ⟨_,tc,t⟩ := follow
  exact p.incidence.single p.moves ((p.incidence.projective_plus p.moves _ _ _).mp t) ((p.incidence.projective_plus p.moves _ _ _).mp s) ▸ tc

theorem signs (fin : FiniteSites S) (all : ∀ x, S x ↔ Mark Q e x) :
    ∃ C, SignSplit Q e C ∧ C o := by
  let E := fun x y => x≠y ∧ Projective.opposite Q e x y
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have test (x y) (sx : S x) (sy : S y) : E x y ∨ ¬ E x y := by
    have rx := ((all x).mp sx).radial
    have ry := ((all y).mp sy).radial
    rcases axis_split p rx ry with eq|ne
    · exact .inr fun g => g.1 eq
    obtain ⟨z,s⟩ := m.sum_exists p.origin rx ry
    rcases p.split s.1 with ho|nz
    · exact .inl ⟨ne,z,ho,(add _ _ _).mpr s⟩
    · exact .inr fun ⟨_,_,ho,k⟩ => nz (m.single p.origin ((add _ _ _).mp k) s ▸ ho)
  have reverse : ∀ x y, E x y → E y x := by
    rintro x y ⟨ne,u,hu,k⟩
    exact ⟨Ne.symm ne,u,hu,(add _ _ _).mpr (m.commute p.origin ((add _ _ _).mp k))⟩
  have single : ∀ x y z, E x y → E x z → y=z := by
    rintro x y z ⟨_,_,hy,u⟩ ⟨_,_,hz,v⟩
    obtain rfl := p.pin hy
    obtain rfl := p.pin hz
    exact m.cancel p.origin ((add _ _ _).mp u) ((add _ _ _).mp v)
  obtain ⟨D,decideC,pair⟩ := fin.colour E test reverse (fun _ g => g.1 rfl) single
  have dec (x) (mx : Mark Q e x) := decideC x ((all x).mpr mx)
  have sep : SignSplit Q e D :=
    ⟨dec,fun _ _ mx my ne op => pair _ _ ((all _).mpr mx) ((all _).mpr my) ⟨ne,op⟩⟩
  rcases dec o (Mark.zero p.origin) with g|g
  · exact ⟨D,sep,g⟩
  refine ⟨fun x => ¬ D x,⟨fun x mx => (dec x mx).elim
    (fun c => .inr (fun no => no c)) Or.inl,?_⟩,g⟩
  exact fun _ _ mx my ne op => not_congr (sep.2 _ _ mx my ne op)

theorem fold_injective (sign : SignSplit Q e C) (gap : SquareGap Q e f) (neg : Opposite Q e f e j)
    (mx : Mark Q e x) (my : Mark Q e y) (l : Fold Q e f j C x z) (r : Fold Q e f j C y z) :
    x=y := by
  have m := Seed.moves p.incidence p.moves
  rcases axis_split p mx.radial my.radial with eq|ne
  · exact eq
  have apart {u} (xx : Times Q e f x x u) (yy : Times Q e f y y u) : C x ↔ ¬ C y :=
    sign.2 _ _ mx my ne ((mark_square_sign p mx my xx yy).resolve_left ne)
  exfalso
  rcases l with ⟨cx,xx⟩|⟨nx,_,xx,s⟩ <;> rcases r with ⟨cy,yy⟩|⟨ny,_,yy,t⟩
  · exact (apart xx yy).mp cx cy
  · exact gap my mx yy xx neg t
  · exact gap mx my xx yy neg s
  · obtain rfl := m.cancel p.origin (m.commute p.origin s) (m.commute p.origin t)
    exact nx ((apart xx yy).mpr ny)

theorem fold_missing (co : C o) (gap : SquareGap Q e f) (neg : Opposite Q e f e j)
    (mx : Mark Q e x) : ¬ Fold Q e f j C x j := by
  have m := Seed.moves p.incidence p.moves
  rintro (⟨_,xx⟩|⟨nx,_,xx,s⟩)
  · exact gap mx (Mark.zero p.origin) xx (p.times_zero_right (zero_axis p.origin)) neg
      (m.plus_zero (product_axis xx) p.origin)
  · have eq := m.cancel p.origin (m.commute p.origin s) (m.plus_zero s.1 p.origin)
    rcases p.split mx.radial with hx|nz
    · exact nx ((p.pin hx).symm ▸ co)
    · exact p.product_nonzero nz nz xx (eq.symm ▸ p.origin)

theorem no_return (a : Anchor Q e) : NoReturn Q e := by
  intro j z mj last ho
  have eq := p.pin ho
  subst z
  have m := Seed.moves p.incidence p.moves
  have gap : SquareGap Q e f := square_gap p a
  have neg : Opposite Q e f e j :=
    ⟨o,p.origin,m.commute p.origin ((p.incidence.projective_plus p.moves _ _ _).mp last)⟩
  obtain ⟨T,fin,all⟩ := finite_marks p mj last
  obtain ⟨D,sign,co⟩ := signs p fin all
  have total (x) (sx : T x) : ∃ y, T y ∧ Fold Q e f j D x y := by
    have mx := (all x).mp sx
    obtain ⟨w,xx⟩ := p.product mx.radial mx.radial
    have mw := mark_mul p mx mx xx
    rcases sign.1 x mx with cx|nx
    · exact ⟨w,(all _).mpr mw,.inl ⟨cx,xx⟩⟩
    have shift (y) (sy : T y) : ∃ u, T u ∧ Plus Q e f w y u := by
      have my := (all _).mp sy
      obtain ⟨u,s⟩ := m.sum_exists p.origin mw.radial my.radial
      exact ⟨u,(all _).mpr (mark_add p mw my s),s⟩
    obtain ⟨y,ty,s⟩ := fin.onto (Plus Q e f w) shift
      (fun _ _ _ _ _ => m.cancel p.origin) j ((all _).mpr mj)
    exact ⟨y,ty,.inr ⟨nx,w,xx,s⟩⟩
  obtain ⟨_,sx,tx⟩ := fin.onto (Fold Q e f j D) total
    (fun _ _ _ sx sy => fold_injective p sign gap neg ((all _).mp sx) ((all _).mp sy))
    j ((all _).mpr mj)
  exact fold_missing p co gap neg ((all _).mp sx) tx

#print axioms finite_marks
#print axioms signs
#print axioms fold_injective
#print axioms fold_missing
#print axioms no_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
