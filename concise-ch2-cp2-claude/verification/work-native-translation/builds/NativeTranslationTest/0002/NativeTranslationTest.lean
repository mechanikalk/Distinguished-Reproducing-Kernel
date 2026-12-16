import NativeTranslationTilt

/-! Extend a fixed comparison from one orbit of points to every reading of a moving pencil. -/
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

structure RespectsPencils (Q D : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, D x y
  keep : ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → D x u → D y v → Same Q k u v

def FixedRows (Q : X → X → Prop) (o k : X) (D : X → X → Prop) :=
  ∀ ⦃x y⦄, ImagePoint Q k o x → D x y → SameRow Q x y

def PreservesReading (Q M D : X → X → Prop) (k : X) :=
  ∀ ⦃x y u v⦄, D x y → M x u → M y v → Same Q k u v

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem supply_reading (nx : ¬ Same Q e o x) (y : X) :
    ∃ z, ImagePoint Q x o z ∧ Same Q e z y := by
  obtain ⟨a,ia,ax,_⟩ := d.read x
  obtain ⟨b,ib,by',_⟩ := d.read y
  rcases ib with rfl|⟨_,l,lo,lb⟩
  · exact ⟨_,.inl rfl,by'⟩
  rcases ia with rfl|⟨_,m,mo,ma⟩
  · exact (nx ax).elim
  have w := chain_parallel (parallel_reverse m) l
  obtain ⟨z,g⟩ := w.total x
  exact ⟨z,.inr ⟨_,w,⟨o,mo,lo⟩,g⟩,
    link ((w.compare (d.gap_unit g₀) g ⟨e,ma,lb⟩).mp (flip ax)) by'⟩

theorem preserve_first (h : RespectsPencils Q D) (m : Bridge Q Q M) (ma : M a b)
    (nb : ¬ Same Q e o b) (l : FixedRows Q o a D) : PreservesReading Q M D e := by
  intro x y u v r mx my
  obtain ⟨p,i,s⟩ := supply_reading d g₀ nb u
  obtain ⟨w,mw⟩ := m.right p
  have j := image_under m.flip ma (d.bridge_origin m.flip) mw i (fun _ => d.pin_origin) d.origin
  obtain ⟨z,dz⟩ := h.total w
  obtain ⟨t,mz⟩ := m.left z
  obtain ⟨k,mk⟩ := m.right e
  have nk : ¬ Origin Q k := fun ho => d.gap_unit g₀ ((m.origin mk).mp ho)
  have q := m.same mk mz my (h.keep nk (m.flip.same mk mw mx s) dz r)
  exact link (flip s) (link (m.same mk mw mz (fun t _ => l j dz t)) q)

theorem preserve_second (h : RespectsPencils Q D) (m : Bridge Q Q M) (ma : M a b)
    (nb : ¬ Same Q f o b) (l : FixedRows Q o a D) : PreservesReading Q M D f := by
  intro x y u v r mx my
  obtain ⟨_,n,_,fe,_⟩ := d.exchange
  obtain ⟨c,nc⟩ := n.left b
  obtain ⟨i,ni⟩ := n.left u
  obtain ⟨j,nj⟩ := n.left v
  have nc' : ¬ Same Q e o c := fun z => nb (n.flip.same fe (d.bridge_origin n.flip) nc z)
  have g := preserve_first d g₀ h (bridge_chain m n) ⟨_,ma,nc⟩ nc' l
  exact n.flip.same fe ni nj (g r ⟨_,mx,ni⟩ ⟨_,my,nj⟩)

#print axioms RespectsPencils
#print axioms FixedRows
#print axioms PreservesReading
#print axioms supply_reading
#print axioms preserve_first
#print axioms preserve_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
