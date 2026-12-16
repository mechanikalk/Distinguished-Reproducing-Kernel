import NativeSelectionDimension

/-! Admission on typed charts with arbitrary carried state, internal kernel,
extra predicate and successor. The existential map witness is the definedness
guard of the pullback. A predecessor computes the complete returned pair. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (PhaseUnit)
variable {m : Nat} {S : Type}

abbrev ChartPoint (face : Bool) (m : Nat) := {x : Vec m // Chart face x}
abbrev ChartKernel (face : Bool) (m : Nat) := ChartPoint face m → ChartPoint face m → Scalar

def canonical (face : Bool) (m : Nat) : ChartKernel face m := fun x y => kernel face x.val y.val

theorem zero_chart (face : Bool) (m : Nat) : Chart face (zeroVec m) := by
  right
  rw [overlap_zero]
  exact ⟨NativeCauchyScalars.sequenceConstant 0,rfl,0,by decide,0,fun _ _ => Rat.le_refl⟩

theorem canonical_nonzero (face : Bool) (m : Nat) :
    canonical face m ≠ (fun _ _ => 0) := by
  let z : ChartPoint face m := ⟨zeroVec m,zero_chart face m⟩
  intro h
  exact zero_ne_one ((congrFun (congrFun h z) z).symm.trans (kernel_zero face _))

def MapsChart (face : Bool) (u v : Vec m) : Prop :=
  ∀ x, Chart face x → Chart face (generator u v x)

def mapped {face : Bool} {u v : Vec m} (h : MapsChart face u v)
    (x : ChartPoint face m) : ChartPoint face m := ⟨generator u v x.val,h _ x.property⟩

def Event (face : Bool) (u v : Vec m) (K : S → ChartKernel face m) (next : S → S)
    (p s : S) : Prop :=
  ∃ h : MapsChart face u v,
    ((fun x y => K p (mapped h x) (mapped h y)),next p) = (canonical face m,s)

structure Domain (face : Bool) (u v : Vec m) (K : S → ChartKernel face m)
    (extra : S → Prop) (next : S → S) where
  admitted : S → Prop
  defined : ∀ p, admitted p → MapsChart face u v
  carries : ∀ p, admitted p → K p=canonical face m ∧ extra p
  prior : ∀ s, admitted s → ∃ p, admitted p ∧ Event face u v K next p s

def Admits (face : Bool) (u v : Vec m) : Prop :=
  ∃ (S : Type) (K : S → ChartKernel face m) (extra : S → Prop) (next : S → S)
    (D : Domain face u v K extra next), ∃ s, D.admitted s

theorem admits_iff (face : Bool) (u v : Vec m) :
    Admits face u v ↔ MapsChart face u v ∧ Returns face u v := by
  constructor
  · rintro ⟨S,K,extra,next,D,s,hs⟩
    obtain ⟨p,hp,hmap,hout⟩ := D.prior s hs
    have hk := congrArg Prod.fst hout
    dsimp only at hk
    rw [(D.carries p hp).1] at hk
    exact ⟨hmap,fun x y hx hy => congrFun (congrFun hk ⟨x,hx⟩) ⟨y,hy⟩⟩
  · rintro ⟨hmap,hr⟩
    let D : Domain face u v (fun _ : Unit => canonical face m) (fun _ => True) id := {
      admitted := fun _ => True
      defined := fun _ _ => hmap
      carries := fun _ _ => ⟨rfl,trivial⟩
      prior := fun s _ => ⟨s,trivial,hmap,Prod.ext
        (funext (fun x => funext (fun y => hr x.val y.val x.property y.property))) rfl⟩ }
    exact ⟨Unit,_,_,_,D,(),trivial⟩

def Selected (face : Bool) (u v : Vec m) : Prop :=
  overlap u u=1 ∧ generatorTrace u v=0 ∧ Admits face u v

theorem dimension_of_selected {face : Bool} {u v : Vec m} (h : Selected face u v) :
    m=2 := dimension_of_return face u v h.1 h.2.1 ((admits_iff face u v).mp h.2.2).2

def vec (a b : Scalar) : Vec 2 := Fin.cases a (fun _ => b)
def anchor : Vec 2 := vec 1 0
def transverse (d : Scalar) : Vec 2 := vec 0 d

theorem overlap_two (x y : Vec 2) : overlap x y=x 0*star (y 0)+x 1*star (y 1) := by
  change x 0*star (y 0)+(x 1*star (y 1)+0)=_
  grind

theorem vec_ext (x y : Vec 2) (h0 : x 0=y 0) (h1 : x 1=y 1) : x=y := by
  funext i
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with h|h <;> subst i <;> assumption

theorem generator_axis (d : Scalar) (x : Vec 2) :
    generator anchor (transverse d) x=vec (x 1*star d) (-(x 0*d)) := by
  have ht : pairTrace anchor (transverse d)=0 := by
    change 1*star 0-0*star 1+(0*star d-d*star 0+0)=0
    rw [star_zero]; grind
  have hu : overlap x anchor=x 0 := by
    rw [overlap_two]
    change x 0*star 1+x 1*star 0=x 0
    rw [star_one,star_zero]; grind
  have hv : overlap x (transverse d)=x 1*star d := by
    rw [overlap_two]
    change x 0*star 0+x 1*star d=x 1*star d
    rw [star_zero]; grind
  apply vec_ext <;> simp only [generator,ht,hu,hv]
  · change x 1*star d*1-x 0*0+0*x 0=x 1*star d; grind
  · change x 1*star d*0-x 0*d+0*x 1= -(x 0*d); grind

theorem axis_isometry (d : Scalar) (hd : PhaseUnit d) (x y : Vec 2) :
    overlap (generator anchor (transverse d) x) (generator anchor (transverse d) y)=overlap x y := by
  have h : star d*d=1 := hd
  rw [generator_axis,generator_axis,overlap_two,overlap_two]
  change x 1*star d*star (y 1*star d)+ (-(x 0*d))*star (-(y 0*d))=_
  rw [star_mul,star_involutive,star_neg,star_mul]
  grind

/-- Every unit phase occurs in this search on each face. -/
theorem selected_axis (face : Bool) (d : Scalar) (hd : PhaseUnit d) :
    Selected face anchor (transverse d) := by
  refine ⟨?_,?_,(admits_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · rw [overlap_two]
    change 1*star 1+0*star 0=1
    rw [star_one]; grind
  · rw [trace_formula]
    change _*(1*star 0-0*star 1+(0*star d-d*star 0+0))=0
    rw [star_zero]; grind
  · intro x hx
    unfold Chart
    rw [axis_isometry d hd]
    exact hx
  · intro x y _ _
    unfold kernel
    rw [axis_isometry d hd]

/-- Joint selection on the constructed field, with a witness for either sign. -/
theorem admission_iff_two (face : Bool) (m : Nat) :
    (∃ u v : Vec m, Selected face u v) ↔ m=2 := by
  constructor
  · rintro ⟨u,v,h⟩
    exact dimension_of_selected h
  · intro h
    subst m
    exact ⟨_,_,selected_axis face 1 NativeCompletedPointGeometry.one_phase_unit⟩

end Concise.NativeSelection
