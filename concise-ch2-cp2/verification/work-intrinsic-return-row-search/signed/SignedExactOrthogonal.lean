import SignedExactMate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

variable {k r s t i j w : X}

/-- If no live perpendicular exists, a constant index occurring
    as an answer must be blank. Otherwise an admissible sum can be
    made to end at that very index, giving conflicting mate values. -/
theorem hs_exact_constant_hit (F : X → X → X) (left : ∀ t, F o t = e)
    (right : ∀ t, F t o = e)
    (zero : Origin (Links (fun x y t => F x y = t)) o)
    (scale : ∀ x y z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) x y z ↔ F x y = z)
    (split : ∀ t, Origin (Links (fun x y z => F x y = z)) t ∨
      ¬ Origin (Links (fun x y z => F x y = z)) t)
    (detect : ∀ k, ¬ Origin (Links (fun x y t => F x y = t)) k →
      ∀ x, sx_quiet (Links (fun x y t => F x y = t)) k x →
        Origin (Links (fun x y t => F x y = t)) x)
    (unique : ∀ x y i j, hs_mate (fun x y t => F x y = t) x y i →
      hs_mate (fun x y t => F x y = t) x y j → i = j)
    (edge : KernelEdges (fun x y t => F x y = t) x y) :
    F x y = o ∧ ∀ w, Origin (Links (fun i j t => F i j = t)) w → w = o := by
  let K := fun i j t => F i j = t
  let Q := Links K
  have active : ¬ Origin Q x := fun h => h y (.inl edge)
  obtain ⟨j,i,h,r⟩ := edge
  have one : i = e := (r o).symm.trans (right j)
  subst i
  have blank : Origin Q j := by
    intro a ja
    have alive : ¬ Origin Q j := fun b => b a ja
    have first : hs_mate K x y j :=
      ⟨e,j,x,j,r,hs_exact_flat_sum split detect active active,h,
        .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
    have second : hs_mate K x y e :=
      ⟨e,j,j,e,r,hs_exact_flat_sum split detect active alive,r y,
        .inr (hs_exact_name (fun _ => Iff.rfl))⟩
    have je := unique x y j e first second
    exact zero x (.inl ⟨j,e,(left x).trans je.symm,r⟩)
  have transfer (w) (b : Origin Q w) : F x y = w :=
    hs_exact_closed (K := K) scale (x := x) (y := y) h
      (fun a => ⟨fun q => (blank a q).elim,fun q => (b a q).elim⟩)
  exact ⟨transfer o zero,fun w b => (transfer w b).symm.trans (transfer o zero)⟩

/-- A universal column of the mate makes zero readings of the
    original table independent of the live first argument.
    The very sum that witnessed the old result supplies the new one. -/
theorem hs_exact_zero_column (F G : X → X → X) (o e t : X)
    (left : ∀ x, G o x = e) (right : ∀ x, G x o = e)
    (many : ¬ ∀ x, x = e)
    (law : ∀ x y z, hs_rescale (Links (fun i j k => G i j = k)) e o e
      (fun i j k => G i j = k) x y z ↔ G x y = z)
    (off : ¬ ∀ z, Aligned (Links (fun i j k => G i j = k)) e z)
    (back : ∀ x y z, hs_mate (fun i j k => G i j = k) x y z ↔ F x y = z)
    (solo : ∀ x, Origin Q x → x = o)
    (col : ∀ x, ¬ Origin Q x → G x t = o)
    (nx : ¬ Origin Q x) (nu : ¬ Origin Q u) (hit : F x y = o) : F u y = o := by
  let L := fun i j k => G i j = k
  let P := Links L
  have touch (i) (h : ¬ Origin Q i) : P i t := .inl ⟨o,e,col i h,left⟩
  have xt := touch x nx
  have ut := touch u nu
  have live : ¬ Origin P t := fun h => h x (xt.elim Or.inr Or.inl)
  obtain ⟨j,v,T,_,blank,p,xv,b,val,inv⟩ := hs_exact_mate_zero G left right many law off
    ((back x y o).mpr hit)
  have change {A : X → X → X → Prop} {s a : X} (sum : ProbeSum P A)
      (h : A x a s) (empty : Origin P s) : A u a o := by
    obtain ⟨w,m⟩ := sum.total u a
    have xu : Same P t x u := hs_exact_radial (fun _ _ r => r.elim Or.inr Or.inl) xt ut
    have same : Same P t s w := sum.compatible live xu (fun _ _ => Iff.rfl) h m
    have wo : w = o := solo w (fun i wi =>
      empty t ((same t (.inl rfl)).mpr (touch w (fun r => r i wi))))
    exact wo ▸ m
  apply (back u y o).mp
  refine ⟨e,o,v,b,left,⟨T,p,change p xv blank⟩,val,?_⟩
  rcases inv with ⟨bs,os⟩|⟨bs,os⟩|q
  · exact .inl ⟨fun k => (bs k).trans (os k).symm,fun _ => Iff.rfl⟩
  · have zo := (hs_exact_directions G G left right many (left o) law).2.2.1
    have jo : SameRow P j o := fun i =>
      ⟨fun q => (blank i q).elim,fun q => (zo i q).elim⟩
    exact .inr (.inl ⟨fun k => (bs k).trans (jo k),fun k => (os k).trans (jo k)⟩)
  exact .inr (.inr q)

/-- A single saturated contact column meets every live row.
    If the radial probes all detect the blank and contacts are
    decidable, all live rows must then be equal. -/
theorem hs_exact_saturated (sym : ∀ i j, Q i j → Q j i)
    (live : ¬ Origin Q e) (split : ∀ x, Origin Q x ∨ ¬ Origin Q x)
    (test : ∀ a b, Q a b ∨ ¬ Q a b)
    (detect : ∀ k, ¬ Origin Q k → ∀ x, sx_quiet Q k x → Origin Q x)
    (col : ∀ i, ¬ Origin Q i → Q i t) : ∀ i, Aligned Q e i := by
  have full {a b} (ha : ¬ Origin Q a) (hb : ¬ Origin Q b) : Q a b := by
    rcases test a b with h|h
    · exact h
    apply False.elim
    apply ha
    apply detect b hb
    rintro k (rfl|none) ak
    · exact h ak
    exact none ⟨t,col b hb,col k (fun dead => dead a (sym _ _ ak))⟩
  intro i
  rcases split i with z|n
  · exact ⟨i,.inr (fun ⟨k,_,ik⟩ => z k ik),fun _ => Iff.rfl⟩
  refine ⟨e,.inl rfl,?_⟩
  exact fun k => ⟨fun ek => full n (fun z => z e (sym _ _ ek)),
    fun ik => full live (fun z => z i (sym _ _ ik))⟩

/-- Orthogonality cannot be empty on mutually reconstructed faces.
    The hypothesis about deciding a blank is local to the first face.
    No split on arbitrary propositions, inverse, joint placements or
    coordinate frame is used. The conclusion is double negated. -/
theorem hs_exact_orthogonal (F G : X → X → X) (o e : X)
    (left : ∀ y, F o y = e) (right : ∀ x, F x o = e)
    (otherL : ∀ y, G o y = e) (otherR : ∀ x, G x o = e)
    (many : ¬ ∀ t, t = e)
    (first : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z)
    (second : ∀ i j z, hs_scale_table (Links (fun x y t => G x y = t)) e o e
      (fun x y t => G x y = t) i j z ↔ G i j = z)
    (forth : ∀ i j z, hs_mate (fun x y t => F x y = t) i j z ↔ G i j = z)
    (back : ∀ i j z, hs_mate (fun x y t => G x y = t) i j z ↔ F i j = z) :
    let Q := Links (fun x y t => F x y = t)
    (∀ x, Origin Q x ∨ ¬ Origin Q x) →
      ¬ ¬ ∃ k x, ¬ Origin Q k ∧ ¬ Origin Q x ∧ sx_quiet Q k x := by
  intro Q split none
  let K := fun i j t => F i j = t
  have detect (k) (h : ¬ Origin Q k) (x) (q : sx_quiet Q k x) : Origin Q x :=
    fun i xi => none ⟨k,x,h,fun z => z i xi,q⟩
  have ee : e = F o o := (left o).symm
  subst e
  obtain ⟨_,_,_,law,zero,live,off,rows,_⟩ :=
    hs_exact_whole F F o (F o o) left right many rfl first
  have gl : ∀ y, G o y = G o o := fun y => (otherL y).trans (otherL o).symm
  have gr : ∀ y, G y o = G o o := fun y => (otherR y).trans (otherL o).symm
  have gn : ¬ ∀ t, t = G o o := fun h => many (fun t => (h t).trans (otherL o))
  have second' : ∀ i j z, hs_scale_table (Links (fun x y t => G x y = t)) (G o o) o (G o o)
      (fun x y t => G x y = t) i j z ↔ G i j = z :=
    (otherL o).symm ▸ second
  obtain ⟨_,_,_,lawG,_,_,offG,_,_⟩ := hs_exact_whole G G o (G o o) gl gr gn rfl second'
  have go : ∀ i j z, hs_rescale (Links (fun x y t => G x y = t)) (G o o) o (G o o)
      (fun x y t => G x y = t) i j z ↔ G i j = z := (lawG _).mpr rfl
  have hit {i j} (ij : KernelEdges K i j) :=
    hs_exact_constant_hit F left right zero ((law _).mpr rfl) split detect
      (fun x y a b h g => ((forth x y a).mp h).symm.trans ((forth x y b).mp g)) ij
  have make {i j} (h : F i j = o) : KernelEdges K i j := ⟨o,F o o,h,left⟩
  have dec (i j) : KernelEdges K i j ∨ ¬ KernelEdges K i j := by
    rcases split (F i j) with blank|active
    · have ow : SameRow Q o (F i j) := fun a =>
        ⟨fun h => (zero a h).elim,fun h => (blank a h).elim⟩
      exact .inl ⟨F i j,F o o,rfl,fun k => (first _ _ _).mp
        ⟨o,k,F o o,left k,(rows _ _).mpr ow,hs_exact_name (fun _ => Iff.rfl),
          hs_exact_name (fun _ => Iff.rfl)⟩⟩
    exact .inr (fun h => active ((hit h).1.symm ▸ zero))
  have test (i j) : Q i j ∨ ¬ Q i j := by
    rcases dec i j with h|h
    · exact .inl (.inl h)
    rcases dec j i with g|g
    · exact .inl (.inr g)
    exact .inr (fun r => r.elim h g)
  have fail {x t} (edge : KernelEdges K x t) : False := by
    have nx : ¬ Origin Q x := fun h => h t (.inl edge)
    obtain ⟨val,solo⟩ := hit edge
    have col (u) (nu : ¬ Origin Q u) : G u t = o :=
      (forth _ _ _).mp ⟨F o o,o,x,o,left,hs_exact_flat_sum split detect nu nx,val,
        .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
    apply off
    apply hs_exact_saturated (t := t) (fun _ _ r => r.elim Or.inr Or.inl) live split test detect
    intro u nu
    exact .inl (make (hs_exact_zero_column (Q := Q) F G o (G o o) t gl gr gn go offG
      back solo col nx nu val))
  exact live (fun _ h => h.elim fail fail)

#print axioms hs_exact_constant_hit
#print axioms hs_exact_zero_column
#print axioms hs_exact_saturated
#print axioms hs_exact_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
