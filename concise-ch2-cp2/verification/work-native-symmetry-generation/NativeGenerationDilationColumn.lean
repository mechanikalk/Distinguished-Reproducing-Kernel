import NativeGenerationDilationRay

/-! A total relation fixing an origin need only carry comparisons
forward at the second mark and on the first unit column. No radiality,
surjectivity or inverse condition occurs in this test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Grid)
variable {X : Type} {Q M S : X → X → Prop} {e f x y z k l a b u v o : X}

structure ColumnMap (Q : X → X → Prop) (e f : X) (M : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, M x y
  fixed : ∃ o, Origin Q o ∧ M o o
  preserve : ∀ {k x y u v}, k=f ∨ Same Q e e k → Same Q k x y → M x u → M y v → Same Q k u v

def ColumnMaps (Q : X → X → Prop) (e f : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a → ∃ M, ColumnMap Q e f M ∧ M e a

def ParallelOrbit (Q : X → X → Prop) (e : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a → ∃ M o, Parallel Q M ∧ Origin Q o ∧ M o o ∧ M e a

namespace ShiftFrame
variable (h : ShiftFrame Q e f)
include h

theorem column_nonzero (g : Same Q e e k) : ¬ Origin Q k := by
  intro hz
  exact h.unit (h.axis (.inl rfl) (h.separate (flip g) (h.low hz (.inl rfl))) ▸ hz)

theorem probe_line (ra : Radial Q e a) (rb : Radial Q e b) (nb : ¬ Origin Q b)
    (s : Same Q a x y) : Same Q b x y :=
  fun _ rt => s _ (h.axis_chain ra (h.stays rb nb rt))

theorem change_probe (d : Bridge Q Q S) (sk : S k a) (sl : S l b)
    (ra : Radial Q e a) (rb : Radial Q e b) (nl : ¬ Origin Q l)
    (s : Same Q k x y) : Same Q l x y := by
  obtain ⟨_,sx⟩ := d.left x
  obtain ⟨_,sy⟩ := d.left y
  have nb : ¬ Origin Q b := fun hz => nl ((d.origin sl).mpr hz)
  exact d.flip.same sl sx sy (h.probe_line ra rb nb (d.same sk sx sy s))

theorem probe_reduction (sw : Sweep Q e) (nk : ¬ Origin Q k) :
    ∃ l, (l=f ∨ Same Q e e l) ∧ ∀ x y, Same Q k x y ↔ Same Q l x y := by
  obtain ⟨a,_,g⟩ := h.cover k
  rcases h.zero_or g.1 with ho|ne
  · obtain ⟨_,d,s,_⟩ := h.swap
    obtain ⟨_,so⟩ := d.left a
    obtain ⟨_,sk⟩ := d.left k
    obtain ⟨_,sf⟩ := d.left f
    have hz := (d.origin so).mp ho
    have rk := h.first_line hz (d.same s so sk g.2.2.1)
    have rf := h.first_line hz (d.same s so sf (h.at_second ho))
    exact ⟨f,.inl rfl,fun _ _ => ⟨h.change_probe d sk sf rk rf h.upright,
      h.change_probe d sf sk rf rk nk⟩⟩
  · obtain ⟨l,_,gl,rl,_⟩ := h.projection _ _ _ _ g (fun h => ne h.1) (.inl rfl)
    obtain ⟨_,_,d,sl,r⟩ := sw l gl.2.2.1
    obtain ⟨_,sk,_,rv⟩ := d.ray sl rl
    have nl := h.column_nonzero gl.2.2.1
    have rk := h.stays r (fun hz => nl ((d.origin sl).mpr hz)) rv
    exact ⟨l,.inr gl.2.2.1,fun _ _ => ⟨h.change_probe d sk sl rk r nl,
      h.change_probe d sl sk r rk nk⟩⟩

theorem compare (sw : Sweep Q e) (m : ColumnMap Q e f M) (nk : ¬ Origin Q k)
    (s : Same Q k x y) (mx : M x u) (my : M y v) : Same Q k u v := by
  obtain ⟨_,col,g⟩ := h.probe_reduction sw nk
  exact (g _ _).mpr (m.preserve col ((g _ _).mp s) mx my)

theorem radial_image (sw : Sweep Q e) (m : ColumnMap Q e f M) (mx : M x y) :
    ∃ z, Radial Q x z ∧ SameRow Q y z := by
  obtain ⟨o,ho,mo⟩ := m.fixed
  obtain ⟨_,a,d,sx,ra⟩ := h.reaches sw x
  obtain ⟨b,sy⟩ := d.left y
  obtain ⟨_,so⟩ := d.left o
  obtain ⟨_,sk⟩ := d.right f
  have nk := fun g => h.upright ((d.origin sk).mp g)
  have hz := (d.origin so).mp ho
  have s := d.flip.same sk so sx (h.low hz ra)
  have rb := h.first_line hz (d.same sk so sy (h.compare sw m nk s mo mx))
  rcases h.axis_chain ra rb with eq|no
  · subst b
    exact ⟨x,.inl rfl,d.flip.same_row sy sx⟩
  · refine ⟨y,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨w,u,v⟩
    obtain ⟨_,t⟩ := d.left w
    exact no ⟨_,(d.edge sx t).mp u,(d.edge sy t).mp v⟩

theorem dilation (sw : Sweep Q e) (m : ColumnMap Q e f M) :
    Dilation Q (fun x z => Radial Q x z ∧ ∃ y, M x y ∧ SameRow Q y z) := by
  refine ⟨?_,fun g => g.1,?_⟩
  · intro x
    obtain ⟨_,my⟩ := m.total x
    obtain ⟨_,r,s⟩ := h.radial_image sw m my
    exact ⟨_,r,_,my,s⟩
  · rintro k x y u v nk s ⟨_,_,mx,sx⟩ ⟨_,_,my,sy⟩ t rt
    exact (sx t).symm.trans ((h.compare sw m nk s mx my t rt).trans (sy t))

theorem movements_of_column (sw : Sweep Q e) (g : ColumnMaps Q e f) : Movements Q e := by
  refine ⟨h.shifts,?_⟩
  intro a r
  rcases h.zero_or r with ho|ne
  · refine ⟨fun _ x => x=a,⟨fun _ => ⟨_,rfl⟩,?_,?_⟩,rfl⟩
    · rintro _ _ rfl
      exact PencilMoves.zero_axis ho
    · rintro _ _ _ _ _ _ _ rfl rfl
      exact ident
  · obtain ⟨_,m,u⟩ := g a r ne
    exact ⟨_,h.dilation sw m,r,_,u,fun _ => Iff.rfl⟩

theorem column_of_dilation (d : Dilation Q M) : ColumnMap Q e f M := by
  refine ⟨d.total,?_,fun c s x y =>
    d.compatible (c.elim (fun eq => eq.symm ▸ h.upright) h.column_nonzero) s x y⟩
  obtain ⟨o,ho⟩ := h.origin
  obtain ⟨_,mo⟩ := d.total o
  obtain ⟨_,me⟩ := d.total e
  obtain ⟨_,mf⟩ := d.total f
  have low := link (h.low ho (d.ray me))
    (flip (d.compatible h.upright (h.low ho (.inl rfl)) mo me))
  have side := link (h.vertical ho (d.ray mf))
    (flip (d.compatible h.unit (h.at_second ho) mo mf))
  have eq := h.axis (PencilMoves.zero_axis ho) (fun t => (h.separate side low t).symm)
  exact ⟨o,ho,eq ▸ mo⟩

theorem column_maps_iff (sw : Sweep Q e) :
    ColumnMaps Q e f ↔ ∀ a, Radial Q e a → ∃ D, Dilation Q D ∧ D e a :=
  ⟨fun g => (h.movements_of_column sw g).dilations,
    fun d a r _ => (d a r).imp fun _ u => ⟨h.column_of_dilation u.1,u.2⟩⟩

theorem columns_of_parallel (g : ParallelOrbit Q e) : ColumnMaps Q e f := by
  intro a r n
  obtain ⟨_,_,m,ho,fixed,u⟩ := g _ r n
  refine ⟨_,⟨m.total,⟨_,ho,fixed⟩,?_⟩,u⟩
  intro k x y u v c s l w
  have nk := c.elim (fun eq => eq.symm ▸ h.upright) h.column_nonzero
  exact (m.compare nk l w).mp s

end ShiftFrame
#print axioms ShiftFrame.probe_reduction
#print axioms ShiftFrame.compare
#print axioms ShiftFrame.radial_image
#print axioms ShiftFrame.dilation
#print axioms ShiftFrame.column_maps_iff
#print axioms ShiftFrame.columns_of_parallel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
