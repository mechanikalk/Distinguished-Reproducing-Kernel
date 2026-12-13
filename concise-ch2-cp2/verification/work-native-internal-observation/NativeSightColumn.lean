import NativePencilBook

/-! The unit column determines centred readings using radial probes and the images of the unit under centred parallels. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M : X → X → Prop}

def ColumnAccess (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → (∃ D, Dilation Q D ∧ D e a) ∧
    ∀ b, PointScale Q e o a e b ↔ b=a

theorem column_access (p : Spine Q e f o) : ColumnAccess Q e o := by
  intro a ra
  refine ⟨p.moves.dilations a ra,?_⟩
  intro b
  constructor
  · rintro (⟨z,t⟩|⟨_,m,mo,ma,mb⟩)
    · exact t.trans z.symm
    exact p.axis_unique (p.parallel_axis m mo (.inl rfl) mb) ra ((m.compare p.unit mb ma).mp ident)
  intro eq
  subst b
  rcases p.split ra with za|na
  · exact .inl ⟨p.pin za,p.pin za⟩
  obtain ⟨M,m,mo,ma⟩ := p.normalize ra na
  exact .inr ⟨M,m,mo,ma,ma⟩

theorem ColumnAccess.unit (g : ColumnAccess Q e o) (s : SameRow Q x e) : x=e :=
  ((g e (.inl rfl)).2 x).mp (.inr ⟨_,parallel_saturate (unchanged Q),
    ⟨_,rfl,fun _ => Iff.rfl⟩,⟨_,rfl,fun _ => Iff.rfl⟩,⟨_,rfl,fun t => (s t).symm⟩⟩)

theorem ColumnAccess.collapse (g : ColumnAccess Q e o) (ho : Origin Q o)
    (he : Origin Q e) (x : X) : x=o := by
  have rx : Radial Q e x := .inr fun ⟨t,h,_⟩ => he t h
  have oe := g.unit (x:=o) (fun t => ⟨fun h => (ho t h).elim,fun h => (he t h).elim⟩)
  rcases ((g x rx).2 x).mpr rfl with ⟨h,_⟩|⟨_,m,mo,mx,_⟩
  · exact h
  exact (((g x rx).2 o).mp (.inr ⟨_,m,mo,mx,oe ▸ mo⟩)).symm

theorem ColumnAccess.active (g : ColumnAccess Q e o) (ho : Origin Q o)
    (hit : Q x y) : ¬ Origin Q e := fun he => ho y (g.collapse ho he x ▸ hit)

theorem ColumnAccess.read (g : ColumnAccess Q e o) (symm : ∀ x y, Q x y → Q y x)
    (same : SameProbes Q x e a e) : Same Q e a x := by
  intro t rt
  obtain ⟨D,d,dt⟩ := (g t rt).1
  have eq (y : X) : ProbeHit Q D y e ↔ Q y t := by
    refine ⟨?_,fun hit => ⟨_,dt,hit⟩⟩
    rintro ⟨u,du,h⟩
    have ny : ¬ Origin Q y := fun z => z u h
    exact symm _ _ ((d.compatible ny ident du dt y (.inl rfl)).mp (symm _ _ h))
  exact (eq a).symm.trans ((same D d).symm.trans (eq x))

theorem ColumnAccess.low (g : ColumnAccess Q e o) (ho : Origin Q o)
    (m : Slide Q f M) (me : M o e) (rx : Radial Q e x) : Same Q f o x := by
  rcases ((g x rx).2 x).mpr rfl with ⟨h,_⟩|⟨_,d,doo,dx,_⟩
  · exact h.symm ▸ (ident : Same Q f o o)
  intro t rt
  refine ⟨fun k => (ho t k).elim,?_⟩
  intro k
  have nf : ¬ Origin Q f := by
    intro hf
    apply g.active ho k
    intro y l
    exact ho y ((m.along me y (.inr fun ⟨u,w,_⟩ => hf u w)).mpr l)
  exact ((d.compare nf doo dx).mp (m.along me) t rt).mpr k

theorem ColumnAccess.pin (g : ColumnAccess Q e o) (ne : ¬ Origin Q e)
    (symm : ∀ x y, Q x y → Q y x)
    (zero : ∀ x, Same Q f o x → Same Q e o x → x=o)
    (m : Slide Q f M) (me : M o e) (l : Same Q f o x) (h : Same Q e e x) : x=e := by
  obtain ⟨b,r⟩ := m.onto x
  have bo := zero b (link l (flip (m.along r))) ((m.compare ne me r).mpr h)
  subst b
  apply g.unit
  intro t
  have ok (nt : ¬ Origin Q t) := (m.compare nt r me).mp ident t (.inl rfl)
  exact ⟨fun v => (ok fun z => z x (symm _ _ v)).mp v,
    fun v => (ok fun z => z e (symm _ _ v)).mpr v⟩

theorem ColumnAccess.identify (g : ColumnAccess Q e o) (ho : Origin Q o)
    (symm : ∀ x y, Q x y → Q y x)
    (zero : ∀ x, Same Q f o x → Same Q e o x → x=o)
    (m : Slide Q f M) (me : M o e)
    (rx : Radial Q e x) (ra : Radial Q e a) (same : Same Q e a x) : x=a := by
  have low := g.low ho m me rx
  rcases ((g a ra).2 a).mpr rfl with ⟨h,_⟩|⟨N,n,no,na,_⟩
  · subst a
    exact zero x low same
  have force (ne : ¬ Origin Q e) : x=a := by
    have nf : ¬ Origin Q f := by
      intro hf
      apply ne
      intro y l
      exact ho y ((m.along me y (.inr fun ⟨u,w,_⟩ => hf u w)).mpr l)
    obtain ⟨b,nb⟩ := n.onto x
    have be := g.pin ne symm zero m me ((n.compare nf no nb).mpr low)
      ((n.compare ne na nb).mpr same)
    exact ((g a ra).2 x).mp (.inr ⟨_,n,no,na,be ▸ nb⟩)
  have row : SameRow Q a x := fun t =>
    ⟨fun h => (force (g.active ho h)).symm ▸ h,fun h => force (g.active ho h) ▸ h⟩
  exact ((g a ra).2 x).mp (.inr ⟨_,parallel_saturate n,⟨_,no,fun _ => Iff.rfl⟩,
    ⟨_,na,fun _ => Iff.rfl⟩,⟨_,na,row⟩⟩)

theorem column_centred_local (ho : Origin Q o) (symm : ∀ x y, Q x y → Q y x)
    (zero : ∀ x, Same Q f o x → Same Q e o x → x=o)
    (m : Slide Q f M) (me : M o e) (g : ColumnAccess Q e o)
    (column : ∀ x, ∃ a, Radial Q e a ∧ SameProbes Q x e a e) :
    ∀ x, CentredReading Q e o x := by
  intro x
  obtain ⟨a,ra,h⟩ := column x
  have same := g.read symm h
  refine ⟨a,same,fun rx => g.identify ho symm zero m me rx ra same,?_⟩
  rcases ((g a ra).2 a).mpr rfl with ⟨z,_⟩|⟨_,n,no,na,_⟩
  · exact .inl z
  exact .inr ⟨_,n,no,na,fun b nb => ((g a ra).2 b).mp (.inr ⟨_,n,no,na,nb⟩)⟩

theorem column_centred (ho : Origin Q o) (_ne : ¬ Origin Q e) (symm : ∀ x y, Q x y → Q y x)
    (_ax : ExchangeAxes Q e f) (zero : ∀ x, Same Q f o x → Same Q e o x → x=o)
    (_unit : ∀ x, SameRow Q x e → x=e) (m : Slide Q f M) (me : M o e)
    (g : ColumnAccess Q e o) (column : ∀ x, ∃ a, Radial Q e a ∧ SameProbes Q x e a e) :
    ∀ x, CentredReading Q e o x :=
  column_centred_local ho symm zero m me g column

#print axioms ColumnAccess
#print axioms column_access
#print axioms ColumnAccess.unit
#print axioms ColumnAccess.collapse
#print axioms ColumnAccess.active
#print axioms ColumnAccess.read
#print axioms ColumnAccess.low
#print axioms ColumnAccess.pin
#print axioms ColumnAccess.identify
#print axioms column_centred_local
#print axioms column_centred
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
