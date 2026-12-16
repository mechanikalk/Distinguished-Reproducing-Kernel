import FoldStore
import SignedExactTableSlice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

/-- On the restricted carrier every nonempty finite record still
    expands by actual evaluation. A diagonal answer supplies a fresh
    row, and every old triple keeps exactly its truth value. -/
theorem hs_growth_step (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o)
    {Z : Prop} (nn : ¬ ¬ Z) :
    let Y := {x // Aligned (Links K) e x ∨ Z}
    let U := fun x y z : Y => K x.val y.val z.val
    ∀ S : Y → Prop, Batch S → (∃ x, S x) →
      Batch (Growth.Step U S) ∧
      (∀ x y z, S x → S y → S z →
        (Growth.Seen U (Growth.Step U S) x y z ↔ Growth.Seen U S x y z)) ∧
      ∃ x y, S x ∧ Growth.Seen U (Growth.Step U S) x x y ∧
        ∀ w, S w → ¬ SameRow (Links U) y w := by
  intro Y U S fs live
  obtain ⟨_,_,_,_,_,_,_,thin,_,_,read,_⟩ := hs_exact_table_restrict r h nn
  have image := script_sign_image fs (fun x y => x.val=y)
    (fun x _ => ⟨x.val,rfl⟩) (fun _ _ _ _ a b => a.symm.trans b)
  obtain ⟨p,sp⟩ := live
  obtain ⟨_,_,_,u,⟨x,sx,rfl⟩,seen,fresh⟩ :=
    hs_strict_stage r image ⟨p.val,p,sp,rfl⟩
  obtain ⟨y,_,old,now⟩ := read x x
  have eq := (old u).mp seen.2.2.2
  subst u
  have hit : U x x y := (now y).mpr rfl
  refine ⟨?_,fun _ _ _ sx sy sz =>
      ⟨fun h => ⟨sx,sy,sz,h.2.2.2⟩,fun h => ⟨.inl sx,.inl sy,.inl sz,h.2.2.2⟩⟩,
    x,y,sx,⟨.inl sx,.inl sx,.inr ⟨x,x,sx,sx,hit⟩,hit⟩,?_⟩
  · have total (p : Y × Y) : ∃ z, U p.1 p.2 z := by
      obtain ⟨z,_,_,t⟩ := read p.1 p.2
      exact ⟨z,(t z).mpr rfl⟩
    have one (p : Y × Y) (a b : Y) (pa : U p.1 p.2 a) (pb : U p.1 p.2 b) : a=b := by
      obtain ⟨_,_,_,t⟩ := read p.1 p.2
      exact ((t a).mp pa).trans ((t b).mp pb).symm
    have pairs := script_sign_image (cl_pairs fs fs) (fun p z => U p.1 p.2 z)
      (fun p _ => total p) (fun p _ => one p)
    apply Release.reindex (cl_union fs pairs)
    intro z
    exact or_congr Iff.rfl
      ⟨fun ⟨a,b,sa,sb,k⟩ => ⟨(a,b),⟨sa,sb⟩,k⟩,fun ⟨p,c,k⟩ => ⟨_,_,c.1,c.2,k⟩⟩
  intro w sw row
  exact thin row (fun eq => fresh w.val ⟨w,sw,rfl⟩ (by subst w; exact am_refl))

/-- Ordinary growth holds regardless of Z. For the same restriction,
    storing ordered answers for just one batch emitting zero and one
    has exactly the strength of Z. A three-name batch suffices. -/
theorem hs_growth_store (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o)
    {Z : Prop} (nn : ¬ ¬ Z) :
    let Y := {x // Aligned (Links K) e x ∨ Z}
    let U := fun x y z : Y => K x.val y.val z.val
    let R := hs_exact_slice (Links K) e Z
    ∃ a b c : Y, a.val=e ∧ b.val=o ∧ hs_exact_local R a b ∧ Aligned R a c ∧
      Equivalent R (Links U) ∧ ConstantRow U b a ∧
      (∀ x y z, U x y z → Aligned R a z) ∧
      let S := fun x => (x=a ∨ x=b) ∨ x=c
      Batch S ∧ cl_emits U S a ∧ cl_emits U S b ∧
      ((∃ T y, cl_store U S T y) ↔ Z) ∧ ((∃ T, cl_larger U S T) ↔ Z) := by
  intro Y U R
  obtain ⟨a,b,ea,ob,s,d,row,_,_,_,total,_,whole,pair,_⟩ := hs_exact_table_restrict r h nn
  obtain ⟨c,ac,ca,_⟩ := hs_local_contact s
  let S (x : Y) := (x=a ∨ x=b) ∨ x=c
  have batch : Batch S := Release.insert c (Release.insert b (Release.single a))
  have one : cl_emits U S a := ⟨b,a,.inl (.inr rfl),.inl (.inl rfl),row a⟩
  have blank : cl_emits U S b := by
    have sol := (hs_exact_admission r).mp (hs_exact_exchange_datum.mpr ⟨e,o,h⟩)
    obtain ⟨z,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    have zb := (r.spine.pin (ra_origin w)).trans ob.symm
    have hit := ((hs_links_cells w k l).1 c.val a.val).mp ca
    exact ⟨c,a,.inr rfl,.inl (.inl rfl),Eq.mp (congrArg (K c.val a.val) zb) hit⟩
  have forward : (∃ T y, cl_store U S T y) → Z := by
    rintro ⟨T,y,store⟩
    have full := hs_fold_store s d row blank one store
    exact (hs_exact_slice_iff h nn).mp (hs_exact_exchange_datum.mpr ⟨a,b,full⟩)
  have back : Z → ∃ T, cl_larger U S T := by
    intro z
    obtain ⟨i,j,k,ret⟩ := comparison_one.mp (whole.mpr z)
    have sol := (hs_exact_restore_mark ret).mp ⟨a,U,_,pair.mpr z⟩
    exact (hs_path_growth ret).mp ((hs_path_pair ret).mpr sol) S batch ⟨a,.inl (.inl rfl)⟩
  have forget : (∃ T, cl_larger U S T) → ∃ T y, cl_store U S T y := by
    rintro ⟨T,_,_,y,_,_,store⟩
    exact ⟨T,y,store⟩
  have scalar (x y z : Y) (hit : U x y z) : Aligned R a z := by
    obtain ⟨p,ap,_,read⟩ := total x y
    exact ((read z).mp hit).symm ▸ ap
  exact ⟨a,b,c,ea,ob,s,ac,d,row,scalar,batch,one,blank,⟨forward,fun z => forget (back z)⟩,
    ⟨fun step => forward (forget step),back⟩⟩

/-- Ordinary closure can keep producing fresh rows forever without
    producing the two entries needed by one joint store. This holds
    even when Z is true and storage is possible on the same carrier. -/
theorem hs_growth_run (r : ReturnsAt K e f o) (h : hs_exact_exchange (Links K) e o)
    {Z : Prop} (nn : ¬ ¬ Z) :
    let Y := {x // Aligned (Links K) e x ∨ Z}
    let U := fun x y z : Y => K x.val y.val z.val
    let R := hs_exact_slice (Links K) e Z
    ∃ (a b c : Y) (W : Nat → Y → Prop), hs_exact_local R a b ∧
      (∀ x, W 0 x ↔ (x=a ∨ x=b) ∨ x=c) ∧
      ((∃ T, cl_larger U (W 0) T) ↔ Z) ∧
      ∀ n, Batch (W n) ∧ (∀ x, W n x → Aligned R a x) ∧
        (∀ x y t, W n x → W n y → R x t → R y t → x=y) ∧
        (∀ x, W (n+1) x ↔ Growth.Step U (W n) x) ∧
        (∀ x y z, W n x → W n y → W n z →
          (Growth.Seen U (W (n+1)) x y z ↔ Growth.Seen U (W n) x y z)) ∧
        (∃ x y, W n x ∧ Growth.Seen U (W (n+1)) x x y ∧
          ∀ w, W n w → ¬ SameRow (Links U) y w) ∧
        ∀ m y, ¬ cl_store U (W n) (W m) y := by
  intro Y U R
  obtain ⟨a,b,c,_,_,s,ac,d,row,scalar,fin,one,blank,_,large⟩ := hs_growth_store r h nn
  let S (x : Y) := (x=a ∨ x=b) ∨ x=c
  let W := Nat.rec (motive := fun _ => Y → Prop) S (fun _ => Growth.Step U)
  have law (n : Nat) : Batch (W n) ∧ (∀ x, S x → W n x) ∧
      (∀ x, W n x → Aligned R a x) := by
    induction n with
    | zero =>
      refine ⟨fin,fun _ p => p,?_⟩
      intro x hx
      change S x at hx
      rcases hx with (rfl|rfl)|rfl
      · exact am_unit
      · exact hs_axis_zero s.2.1 _
      exact ac
    | succ n ih =>
      have live : ∃ x, W n x := ⟨a,ih.2.1 a (.inl (.inl rfl))⟩
      refine ⟨(hs_growth_step r h nn (W n) ih.1 live).1,fun x sx => .inl (ih.2.1 x sx),?_⟩
      intro x hx
      change Growth.Step U (W n) x at hx
      rcases hx with old|⟨u,v,_,_,hit⟩
      · exact ih.2.2 x old
      exact scalar u v x hit
  refine ⟨a,b,c,W,s,fun _ => Iff.rfl,large,?_⟩
  intro n
  obtain ⟨fn',keep,line⟩ := law n
  have live : ∃ x, W n x := ⟨a,keep a (.inl (.inl rfl))⟩
  obtain ⟨_,old,fresh⟩ := hs_growth_step r h nn (W n) fn' live
  refine ⟨fn',line,fun x y _ xx yy => hs_store_on_line s (line x xx) (line y yy),
    fun _ => Iff.rfl,old,fresh,?_⟩
  intro m y store
  have lift {t : Y} (p : cl_emits U S t) : cl_emits U (W n) t := by
    obtain ⟨u,v,su,sv,hit⟩ := p
    exact ⟨u,v,keep _ su,keep _ sv,hit⟩
  obtain ⟨z,mz,out⟩ := hs_store_outside s d row (lift blank) (lift one) store
  exact out ((law m).2.2 z mz)

/-- Adding strict diagonal growth at every finite batch to the local
    table requirements still leaves the same universal decision problem.
    No decision principle is assumed in proving this equivalence. -/
theorem hs_growth_rule :
    (∀ (Y : Type) (R : Y → Y → Prop) (U : Y → Y → Y → Prop) a b,
      hs_exact_local R a b → Equivalent R (Links U) → ConstantRow U b a →
      Thin (Links U) → DistinctAxis (Links U) a →
      (∀ x y, ∃ z, Aligned R a z ∧ ∀ t, U x y t ↔ t=z) →
      (∀ S : Y → Prop, Batch S → (∃ x, S x) →
        Batch (Growth.Step U S) ∧
        (∀ x y z, S x → S y → S z →
          (Growth.Seen U (Growth.Step U S) x y z ↔ Growth.Seen U S x y z)) ∧
        ∃ x y, S x ∧ Growth.Seen U (Growth.Step U S) x x y ∧
          ∀ w, S w → ¬ SameRow (Links U) y w) →
      Concise.ContactInput.datum R) ↔ ∀ Z : Prop, Z ∨ ¬ Z := by
  constructor
  · intro recover Z
    obtain ⟨Y,U,a,f,b,_,r,h,_,all⟩ := hs_exact_table_example
    obtain ⟨i,j,_,_,s,d,row,thin,pin,_,read,_⟩ := all Z
    have nn : ¬ ¬ (Z ∨ ¬ Z) := fun no => no (.inr (fun z => no (.inl z)))
    refine (hs_exact_slice_iff h nn).mp (recover _ _ _ i j s d row thin pin ?_
      (hs_growth_step r h nn))
    intro x y
    obtain ⟨z,az,_,t⟩ := read x y
    exact ⟨z,az,t⟩
  intro decide Y R U a b s _ _ _ _ _ _
  exact hs_exact_exchange_datum.mpr
    ⟨a,b,(decide _).resolve_right (hs_exact_local_possible s)⟩

#print axioms hs_growth_step
#print axioms hs_growth_store
#print axioms hs_growth_run
#print axioms hs_growth_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
