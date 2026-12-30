import RHFrameEvidence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.TransverseLab.Three
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Joint
open Concise.NativeIncidencePlane (Radial)

variable {F : Type}

/-- On the three-coordinate example, the reference-row representative
    of h(x,y) has first coordinate h(y,x). The reference is in the
    first slot of the comparison, so the order matters. -/
theorem frame_read_graph (s : Skew F) (x y t : Pt F) :
    ent_kernel (@Q F s) (@pe F s) x y t ↔
      t = (@h F s y x, @Skew.zero F s, @Skew.zero F s) := by
  have scale (a : F) : @sm F s a (@pe F s) = (a, @Skew.zero F s, @Skew.zero F s) :=
    pair_eq (@mul1 F s a) (pair_eq (@mul_zero F s a) (@mul_zero F s a))
  constructor
  · rintro ⟨rad,read⟩
    have eq := (@entry_agreement F s x y (@pe F s) t).mp read
    have first : t.1 = @h F s y x :=
      (@h_e F s t).symm.trans ((@h_sym F s (@pe F s) t).symm.trans
        ((congrArg (@Skew.conj F s) eq.symm).trans (@h_sym F s x y)))
    have nz : @pe F s ≠ @po F s := fun r => @Skew.one_ne_zero F s (congrArg Prod.fst r)
    obtain ⟨a,ta⟩ := @dep F s (@pe F s) t nz rad
    have full := ta.trans (scale a)
    exact pair_eq first (congrArg Prod.snd full)
  rintro rfl
  have rad := @radial_sm F s (@h F s y x) (@pe F s)
  rw [scale] at rad
  refine ⟨rad,(@entry_agreement F s x y (@pe F s) _).mpr ?_⟩
  exact (@h_sym F s y x).symm.trans
    ((congrArg (@Skew.conj F s) (@h_e F s (@h F s y x, @Skew.zero F s, @Skew.zero F s)).symm).trans
      (@h_sym F s _ (@pe F s)))

theorem frame_read_total (s : Skew F) (x y : Pt F) :
    ∃ t, ent_kernel (@Q F s) (@pe F s) x y t ∧
      ∀ z, ent_kernel (@Q F s) (@pe F s) x y z → z=t :=
  ⟨_,(frame_read_graph s x y _).mpr rfl,fun z => (frame_read_graph s x y z).mp⟩

theorem frame_read_fibre (s : Skew F) :
    ∃ k, Radial (@Q F s) (@pe F s) k ∧
      ∀ x y, @Q F s x y ↔ ent_kernel (@Q F s) (@pe F s) x y k := by
  let k : Pt F := (@Skew.neg F s (@Skew.one F s), @Skew.zero F s, @Skew.zero F s)
  have ke : @Q F s k (@pe F s) := @h_e F s k
  refine ⟨k,((frame_read_graph s (@pe F s) k k).mpr
    (pair_eq (@h_e F s k).symm rfl)).1,?_⟩
  intro x y
  constructor
  · intro xy
    exact (frame_read_graph s x y k).mpr (pair_eq (Eq.symm (@sym F s x y xy)) rfl)
  intro read
  have eq := (@entry_agreement F s x y (@pe F s) k).mp read.2
  exact eq.trans (@sym F s _ _ ke)

/-- Before the shift, the blank row has value zero. On the reference
    row the comparison returns every axial name unchanged. -/
theorem frame_read_unit (s : Skew F) :
    ConstantRow (ent_kernel (@Q F s) (@pe F s)) (@po F s) (@po F s) ∧
    ∀ t, Radial (@Q F s) (@pe F s) t → ent_kernel (@Q F s) (@pe F s) (@pe F s) t t := by
  refine ⟨?_,fun _ rt => ⟨rt,fun _ _ _ => Iff.rfl⟩⟩
  intro y
  have hz : @h F s y (@po F s) = @Skew.zero F s :=
    (@h_sym F s (@po F s) y).symm.trans
      ((congrArg (@Skew.conj F s) (@h_zero F s y)).trans (@cj0 F s))
  exact (frame_read_graph s _ _ _).mpr (pair_eq hz.symm rfl)

/-- The coordinate interchange moves the reference and fixes every
    comparison value, including those away from the reference row. -/
theorem frame_read_flip (s : Skew F) :
    @pe F s ≠ @pf F s ∧ act flip (@pe F s) (@pf F s) ∧ act flip (@pf F s) (@pe F s) ∧
    Bridge (@Q F s) (@Q F s) (act flip) ∧
    (∀ x y u v, act flip x u → act flip y v → ent_same (@Q F s) x y u v) ∧
    KeepsLabels (ent_kernel (@Q F s) (@pe F s)) (act flip) := by
  refine ⟨fun r => @Skew.one_ne_zero F s (congrArg Prod.fst r),rfl,rfl,@swap_action F s,?_,?_⟩
  · intro x y u v xu yv
    change flip x = u at xu
    change flip y = v at yv
    subst u v
    exact (@entry_agreement F s _ _ _ _).mpr (@h_flip F s x y).symm
  intro x y u v xu yv z
  change flip x = u at xu
  change flip y = v at yv
  subst u v
  apply (frame_read_graph s x y z).trans
  apply Iff.trans _ (frame_read_graph s (flip x) (flip y) z).symm
  rw [@h_flip F s y x]

/-- Apply the given displacement to the comparison labels. The resulting
    table has a unique constant row with the unit as its value. Its
    zero fibre and its internally read links both recover Q. -/
theorem frame_read_shift (s : Skew F) :
    ∃ K : Pt F → Pt F → Pt F → Prop,
      (∀ x y z, K x y z ↔ ∃ t, ent_kernel (@Q F s) (@pe F s) x y t ∧ act (@shift F s) t z) ∧
      (∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → t=z) ∧
      (∀ x z, ConstantRow K x z ↔ x = @po F s ∧ z = @pe F s) ∧
      (∀ x y, @Q F s x y ↔ K x y (@po F s)) ∧ Equivalent (@Q F s) (Links K) ∧
      KeepsLabels K (act flip) ∧
      (∀ x y u v, ent_same (@Q F s) x y u v → ∀ z, K x y z ↔ K u v z) := by
  let label (x y : Pt F) : Pt F := (@h F s y x, @Skew.zero F s, @Skew.zero F s)
  let K (x y z : Pt F) := @shift F s (label x y) = z
  have read (x y z : Pt F) :
      K x y z ↔ ∃ t, ent_kernel (@Q F s) (@pe F s) x y t ∧ act (@shift F s) t z := by
    refine ⟨fun eq => ⟨label x y,(frame_read_graph s x y _).mpr rfl,eq⟩,?_⟩
    rintro ⟨t,hk,tz⟩
    have eq : t = label x y := (frame_read_graph s x y t).mp hk
    exact (congrArg (@shift F s) eq.symm).trans tz
  have unit : ConstantRow K (@po F s) (@pe F s) := fun y =>
    (read _ _ _).mpr ⟨_,(frame_read_unit s).1 y,(@translated F s).2.1⟩
  have pin (x z : Pt F) : ConstantRow K x z ↔ x = @po F s ∧ z = @pe F s := by
    refine ⟨?_,by rintro ⟨rfl,rfl⟩; exact unit⟩
    intro row
    have value : z = @pe F s := by
      have h0 : label x (@po F s) = @po F s := pair_eq (@h_zero F s x) rfl
      exact (Eq.symm (row (@po F s))).trans
        ((congrArg (@shift F s) h0).trans (@translated F s).2.1)
    refine ⟨@row_eq F s x (@po F s) ?_,value⟩
    intro y
    have head := congrArg Prod.fst ((row y).trans value)
    have zero : @h F s y x = @Skew.zero F s :=
      @add_cancel F s (@Skew.one F s) _ _
        ((@addC F s _ _).trans (head.trans (@add0 F s _).symm))
    have eq : @h F s x y = @h F s (@po F s) y :=
      (@h_sym F s y x).symm.trans ((congrArg (@Skew.conj F s) zero).trans
        ((@cj0 F s).trans (@h_zero F s y).symm))
    exact ⟨fun p => eq.symm.trans p,fun p => eq.trans p⟩
  have fibre (x y : Pt F) : @Q F s x y ↔ K x y (@po F s) := by
    constructor
    · intro p
      have hy : @h F s y x = @Skew.neg F s (@Skew.one F s) := @sym F s x y p
      exact pair_eq ((congrArg (fun a => @Skew.add F s a (@Skew.one F s)) hy).trans
        (@neg_add F s _)) rfl
    intro p
    exact @sym F s y x (@neg_unique F s (@Skew.one F s) (@h F s y x)
      ((@addC F s _ _).trans (congrArg Prod.fst p)))
  have edge (x y : Pt F) : KernelEdges K x y ↔ @Q F s x y := by
    refine ⟨?_,fun p => ⟨_,_,(fibre x y).mp p,unit⟩⟩
    rintro ⟨t,z,hit,r⟩
    obtain ⟨rfl,_⟩ := (pin t z).mp r
    exact (fibre x y).mpr hit
  have same (x y u v : Pt F) (eq : ent_same (@Q F s) x y u v) (z : Pt F) :
      K x y z ↔ K u v z := by
    have a := (@entry_agreement F s x y u v).mp eq
    have b := (@h_sym F s x y).symm.trans
      ((congrArg (@Skew.conj F s) a).trans (@h_sym F s u v))
    have c : label x y = label u v := pair_eq b rfl
    have d := congrArg (@shift F s) c
    exact ⟨fun p => d.symm.trans p,fun p => d.trans p⟩
  refine ⟨K,read,fun x y => ⟨_,rfl,fun _ p => Eq.symm p⟩,pin,fibre,?_,?_,same⟩
  · intro x y
    exact ⟨fun p => .inl ((edge x y).mpr p),fun p => p.elim (edge x y).mp
      (fun f => @sym F s y x ((edge y x).mp f))⟩
  intro x y u v xu yv
  exact same x y u v ((frame_read_flip s).2.2.2.2.1 x y u v xu yv)

#print axioms frame_read_graph
#print axioms frame_read_total
#print axioms frame_read_fibre
#print axioms frame_read_unit
#print axioms frame_read_flip
#print axioms frame_read_shift
end Concise.TransverseLab.Three
