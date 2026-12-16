namespace Concise.Front.Scope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveScope ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open Growth Release Temperature
open Projective (Mark)
open Concise.NativeIncidenceDiagram.PencilMoves (zero_axis)

variable {X E : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o x y : X} {Γ : (E → X) → Prop}

def more (Γ : (E → X) → Prop) (u : E × X → X) : Prop :=
  u = Prod.snd ∨ ∃ t, Γ t ∧ u = fun a => t a.1

inductive Drawing (Q : X → X → Prop) (e f : X) (Γ : (E → X) → Prop) : (E → X → Prop) → Prop where
  | axis {v} : Γ v → Drawing Q e f Γ (fun a x => x=v a)
  | point {v} : Mark Q e v → Drawing Q e f Γ (fun _ x => x=v)
  | add {u v} : Drawing Q e f Γ u → Drawing Q e f Γ v →
    Drawing Q e f Γ (fun a z => ∃ x y, u a x ∧ v a y ∧ Plus Q e f x y z)
  | mul {u v} : Drawing Q e f Γ u → Drawing Q e f Γ v →
    Drawing Q e f Γ (fun a z => ∃ x y, u a x ∧ v a y ∧ Times Q e f x y z)

inductive Region (Q : X → X → Prop) (e f : X) :
    {A : Type} → ((A → X) → Prop) → (A → Prop) → Prop where
  | overlap {A Γ u v} : Drawing (E:=A) Q e f Γ u → Drawing Q e f Γ v →
      Region Q e f Γ (fun a => ∃ x, u a x ∧ v a x)
  | compare {A Γ u v} : Drawing (E:=A) Q e f Γ u → Drawing Q e f Γ v →
      Region Q e f Γ (fun a => ∃ x y, u a x ∧ v a y ∧ ¬ NormLess Q e x y)
  | inter {A Γ P R} : Region Q e f (A:=A) Γ P → Region Q e f Γ R →
      Region Q e f Γ (fun a => P a ∧ R a)
  | union {A Γ P R} : Region Q e f (A:=A) Γ P → Region Q e f Γ R →
      Region Q e f Γ (fun a => P a ∨ R a)
  | outside {A Γ P} : Region Q e f (A:=A) Γ P → Region Q e f Γ (fun a => ¬ P a)
  | shadow {A Γ u R} : Drawing (E:=A) Q e f Γ u → Region Q e f (more Γ) R →
      Region Q e f Γ (fun a => ∃ x y, u a x ∧ Mark Q e y ∧ ¬ NormLess Q e x y ∧ R (a,y))

def denotes (Q : X → X → Prop) (e f : X) (n : Nat) (R : X → Prop) :=
  (∃ x, R x) ∧ ∀ x, R x → Numeral Q e f n x

theorem markedIndex (p : Spine Q e f o) (v : Mark Q e x) :
    ∃ n, Numeral Q e f n x :=
  v (fun t => ∃ n, Numeral Q e f n t) (fun _ z => ⟨0,z⟩)
    (fun a b ⟨n,num⟩ step => ⟨n+1,a,num,(p.incidence.projective_plus p.moves _ _ _).mp step⟩)

theorem indexMark (p : Spine Q e f o) {n : Nat} (v : Numeral Q e f n x) : Mark Q e x := by
  obtain ⟨u,_,m,uniq⟩ := index_value p n
  exact (uniq x v).symm ▸ m

theorem addValue (p : Spine Q e f o) {m n : Nat} {A B : X → Prop}
    (a : denotes Q e f m A) (b : denotes Q e f n B) :
    denotes Q e f (m+n) (fun z => ∃ x y, A x ∧ B y ∧ Plus Q e f x y z) := by
  obtain ⟨⟨x,ax⟩,u⟩ := a
  obtain ⟨⟨y,by'⟩,v⟩ := b
  obtain ⟨z,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (indexMark p (u x ax)).radial (indexMark p (v y by')).radial
  exact ⟨⟨z,x,y,ax,by',add⟩,by rintro _ ⟨i,j,ai,bj,h⟩; exact History.index_sum p (u i ai) (v j bj) h⟩

theorem mulValue (p : Spine Q e f o) {m n : Nat} {A B : X → Prop}
    (a : denotes Q e f m A) (b : denotes Q e f n B) :
    denotes Q e f (m*n) (fun z => ∃ x y, A x ∧ B y ∧ Times Q e f x y z) := by
  obtain ⟨⟨x,ax⟩,u⟩ := a
  obtain ⟨⟨y,by'⟩,v⟩ := b
  obtain ⟨z,mul⟩ := p.product (indexMark p (u x ax)).radial (indexMark p (v y by')).radial
  exact ⟨⟨z,x,y,ax,by',mul⟩,by rintro _ ⟨i,j,ai,bj,h⟩; exact History.index_product p (u i ai) (v j bj) h⟩

theorem valueEq (p : Spine Q e f o) (anc : Anchor Q e) {m n : Nat} {A B : X → Prop}
    (a : denotes Q e f m A) (b : denotes Q e f n B) :
    (∃ x, A x ∧ B x) ↔ m=n := by
  constructor
  · rintro ⟨x,ax,bx⟩
    have no : ¬ NormLess Q e x x := fun h => h.2 rfl
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun lt => no ((index_order p anc (b.2 x bx) (a.2 x ax)).mpr lt))
      (Nat.le_of_not_gt fun lt => no ((index_order p anc (a.2 x ax) (b.2 x bx)).mpr lt))
  intro h
  subst n
  obtain ⟨x,ax⟩ := a.1
  obtain ⟨y,by'⟩ := b.1
  obtain ⟨v,_,_,uniq⟩ := index_value p m
  exact ⟨v,uniq x (a.2 x ax) ▸ ax,uniq y (b.2 y by') ▸ by'⟩

theorem valueLe (p : Spine Q e f o) (anc : Anchor Q e) {m n : Nat} {A B : X → Prop}
    (a : denotes Q e f m A) (b : denotes Q e f n B) :
    (∃ x y, A x ∧ B y ∧ ¬ NormLess Q e x y) ↔ n ≤ m := by
  constructor
  · rintro ⟨x,y,ax,by',no⟩
    exact Nat.le_of_not_gt fun lt => no ((index_order p anc (a.2 x ax) (b.2 y by')).mpr lt)
  intro le
  obtain ⟨x,ax⟩ := a.1
  obtain ⟨y,by'⟩ := b.1
  exact ⟨x,y,ax,by',fun lt => Nat.not_lt_of_ge le ((index_order p anc (a.2 x ax) (b.2 y by')).mp lt)⟩

theorem shadowIff (p : Spine Q e f o) (anc : Anchor Q e) {n : Nat} {A : X → Prop}
    (a : denotes Q e f n A) {P : X → Prop} {R : Nat → Prop}
    (test : ∀ j y, Numeral Q e f j y → (P y ↔ R j)) :
    (∃ x y, A x ∧ Mark Q e y ∧ ¬ NormLess Q e x y ∧ P y) ↔ ∃ j, j ≤ n ∧ R j := by
  constructor
  · rintro ⟨x,y,h,m,no,t⟩
    obtain ⟨j,num⟩ := markedIndex p m
    exact ⟨j,Nat.le_of_not_gt fun lt => no ((index_order p anc (a.2 _ h) num).mpr lt),(test _ _ num).mp t⟩
  rintro ⟨j,le,t⟩
  obtain ⟨x,h⟩ := a.1
  obtain ⟨y,num,m,_⟩ := index_value p j
  exact ⟨x,y,h,m,fun lt => Nat.not_lt_of_ge le ((index_order p anc (a.2 _ h) num).mp lt),
    (test _ _ num).mpr t⟩

def encoded (Q : X → X → Prop) (e f : X) (Γ : (E → X) → Prop)
    (J : (Nat → Nat) → E → Prop) : Prop :=
  (∀ g, Γ g → ∃ a : ATerm, ∀ ρ t, J ρ t → Numeral Q e f (evalNumber ρ a) (g t)) ∧
    ∃ n : Nat, ∀ ρ t i j, n ≤ i → J ρ t → J (Function.update ρ i j) t

theorem encodeDrawing (p : Spine Q e f o) {d : E → X → Prop}
    (h : Drawing Q e f Γ d) {J} (ctx : encoded Q e f Γ J) :
    ∃ a : ATerm, ∀ ρ t, J ρ t → denotes Q e f (evalNumber ρ a) (d t) := by
  induction h with
  | @axis g h =>
    obtain ⟨a,u⟩ := ctx.1 g h
    refine ⟨a,fun ρ t m => ⟨⟨g t,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact u ρ t m
  | @point x h =>
    obtain ⟨n,u⟩ := markedIndex p h
    refine ⟨.lit n,fun _ _ _ => ⟨⟨x,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact u
  | add _ _ l r =>
    obtain ⟨a,u⟩ := l
    obtain ⟨b,v⟩ := r
    exact ⟨.plus a b,fun ρ t m => addValue p (u ρ t m) (v ρ t m)⟩
  | mul _ _ l r =>
    obtain ⟨a,u⟩ := l
    obtain ⟨b,v⟩ := r
    exact ⟨.times a b,fun ρ t m => mulValue p (u ρ t m) (v ρ t m)⟩

theorem encodeRegion (p : Spine Q e f o) (anc : Anchor Q e) {P : E → Prop}
    (h : Region Q e f Γ P) {J} (ctx : encoded Q e f Γ J) :
    ∃ φ : NFormula, scFin_Row φ ∧ ∀ ρ t, J ρ t → (P t ↔ numberFormula ρ φ) := by
  induction h with
  | overlap l r =>
    obtain ⟨a,u⟩ := encodeDrawing p l ctx
    obtain ⟨b,v⟩ := encodeDrawing p r ctx
    exact ⟨_,.equal a b,fun ρ t m => valueEq p anc (u ρ t m) (v ρ t m)⟩
  | compare l r =>
    obtain ⟨a,u⟩ := encodeDrawing p l ctx
    obtain ⟨b,v⟩ := encodeDrawing p r ctx
    obtain ⟨j,jf⟩ := scFin_above (ConstructiveScope.termRegisters a)
    obtain ⟨k,kf⟩ := scFin_above (ConstructiveScope.termRegisters b)
    have ja := jf _ (Nat.le_add_right j k)
    have kb := kf _ (Nat.le_add_left k j)
    exact ⟨_,.notLess (j+k) a b ja kb,fun ρ t m => (valueLe p anc (u ρ t m) (v ρ t m)).trans
      (scFin_guard ρ (j+k) a b ja kb).symm⟩
  | inter _ _ l r =>
    obtain ⟨a,ha,u⟩ := l ctx
    obtain ⟨b,hb,v⟩ := r ctx
    exact ⟨_,.conj ha hb,fun ρ t m => and_congr (u ρ t m) (v ρ t m)⟩
  | union _ _ l r =>
    obtain ⟨a,ha,u⟩ := l ctx
    obtain ⟨b,hb,v⟩ := r ctx
    exact ⟨_,.disj ha hb,fun ρ t m => or_congr (u ρ t m) (v ρ t m)⟩
  | outside _ ih =>
    obtain ⟨a,ha,u⟩ := ih ctx
    obtain ⟨b,hb,_,v⟩ := scOne_dual ha
    exact ⟨_,hb,fun ρ t m => (not_congr (u ρ t m)).trans (v ρ).symm⟩
  | @shadow A G d R hd _ ih =>
    obtain ⟨b,u⟩ := encodeDrawing p hd ctx
    obtain ⟨n,fresh⟩ := ctx.2
    obtain ⟨k,avoid⟩ := scFin_above (ConstructiveScope.termRegisters b)
    let i := k+n
    have ni : n ≤ i := Nat.le_add_left _ _
    have ib := avoid i (Nat.le_add_right _ _)
    have kb := avoid i.succ (Nat.le.step (Nat.le_add_right _ _))
    let L := fun ρ : Nat → Nat => fun a : A × X => J ρ a.1 ∧ Numeral Q e f (ρ i) a.2
    have ext : encoded Q e f (more G) L := by
      constructor
      · rintro g (rfl|⟨g,h,rfl⟩)
        · exact ⟨.ref i,fun _ _ m => m.2⟩
        obtain ⟨a,v⟩ := ctx.1 _ h
        exact ⟨a,fun ρ t m => v _ _ m.1⟩
      refine ⟨i.succ,fun ρ t j x ij m => ⟨fresh ρ _ j x (Nat.le_trans ni (Nat.le_of_lt ij)) m.1,?_⟩⟩
      rw [Function.update_of_ne (Nat.ne_of_lt ij)]
      exact m.2
    obtain ⟨φ,hφ,eq⟩ := ih ext
    refine ⟨_,.guarded i i.succ b (Nat.succ_ne_self _) ib kb hφ,?_⟩
    intro ρ t m
    have app (j : Nat) (y : X) (num : Numeral Q e f j y) :
        R (t,y) ↔ numberFormula (Function.update ρ i j) φ := by
      apply eq
      exact ⟨fresh ρ t i j ni m,by rw [Function.update_self]; exact num⟩
    exact (shadowIff p anc (u ρ t m) app).trans (exists_congr fun j => and_congr
      (scFin_limit ρ i j i.succ b (Nat.succ_ne_self _) ib kb).symm Iff.rfl)

def reads (Q : X → X → Prop) (e f : X) (g : Nat → E → X)
    (ρ : Nat → Nat) (t : E) := ∀ i, Numeral Q e f (ρ i) (g i t)

theorem readDrawing (p : Spine Q e f o) {g : Nat → E → X} (coords : ∀ i, Γ (g i)) (a : ATerm) :
    ∃ d, Drawing Q e f Γ d ∧
      ∀ ρ t, reads Q e f g ρ t → denotes Q e f (evalNumber ρ a) (d t) := by
  induction a with
  | ref i =>
    refine ⟨_,.axis (coords i),fun ρ t m => ⟨⟨_,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact m i
  | lit n =>
    obtain ⟨x,num,m,_⟩ := index_value p n
    refine ⟨_,.point m,fun _ _ _ => ⟨⟨_,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact num
  | plus _ _ l r =>
    obtain ⟨_,a,u⟩ := l
    obtain ⟨_,b,v⟩ := r
    exact ⟨_,.add a b,fun ρ t m => addValue p (u ρ t m) (v ρ t m)⟩
  | times _ _ l r =>
    obtain ⟨_,a,u⟩ := l
    obtain ⟨_,b,v⟩ := r
    exact ⟨_,.mul a b,fun ρ t m => mulValue p (u ρ t m) (v ρ t m)⟩

theorem extendAxes {g : Nat → E → X} (coords : ∀ i, Γ (g i)) (i : Nat) :
    ∃ G, (∀ j : Nat, more Γ (G j)) ∧
      ∀ ρ t j y, reads Q e f g ρ t → Numeral Q e f j y →
        reads Q e f G (Function.update ρ i j) (t,y) := by
  let G := fun k : Nat => if k=i then (Prod.snd : E × X → X) else (fun a => g k a.1)
  refine ⟨G,?_,?_⟩
  · intro k
    unfold G
    by_cases h : k=i
    · exact .inl (if_pos h)
    exact .inr ⟨_,coords k,if_neg h⟩
  intro ρ t j y m num k
  unfold G
  by_cases h : k=i
  · subst k
    rw [Function.update_self,if_pos rfl]
    exact num
  rw [Function.update_of_ne h,if_neg h]
  exact m k

theorem readRegion (p : Spine Q e f o) (anc : Anchor Q e) {φ : NFormula} (h : scFin_Row φ)
    {g : Nat → E → X} (coords : ∀ i, Γ (g i)) :
    ∃ P, Region Q e f Γ P ∧ ∀ ρ t, reads Q e f g ρ t → (P t ↔ numberFormula ρ φ) := by
  induction h generalizing E with
  | equal a b =>
    obtain ⟨_,d,u⟩ := readDrawing p coords a
    obtain ⟨_,w,v⟩ := readDrawing p coords b
    exact ⟨_,.overlap d w,fun ρ t m => valueEq p anc (u ρ t m) (v ρ t m)⟩
  | notEqual a b =>
    obtain ⟨_,d,u⟩ := readDrawing p coords a
    obtain ⟨_,w,v⟩ := readDrawing p coords b
    exact ⟨_,.outside (.overlap d w),fun ρ t m => not_congr (valueEq p anc (u ρ t m) (v ρ t m))⟩
  | notLess k a b ha hb =>
    obtain ⟨_,d,u⟩ := readDrawing p coords a
    obtain ⟨_,w,v⟩ := readDrawing p coords b
    exact ⟨_,.compare d w,fun ρ t m => (valueLe p anc (u ρ t m) (v ρ t m)).trans
      (scFin_guard ρ k a b ha hb).symm⟩
  | conj _ _ l r =>
    obtain ⟨_,a,u⟩ := l coords
    obtain ⟨_,b,v⟩ := r coords
    exact ⟨_,.inter a b,fun ρ t m => and_congr (u ρ t m) (v ρ t m)⟩
  | disj _ _ l r =>
    obtain ⟨_,a,u⟩ := l coords
    obtain ⟨_,b,v⟩ := r coords
    exact ⟨_,.union a b,fun ρ t m => or_congr (u ρ t m) (v ρ t m)⟩
  | @guarded i k b row ne hi hk _ ih =>
    obtain ⟨G,new,next⟩ := extendAxes (Q:=Q) (e:=e) (f:=f) coords i
    obtain ⟨_,d,u⟩ := readDrawing p coords b
    obtain ⟨R,l,eq⟩ := ih new
    refine ⟨_,.shadow d l,?_⟩
    intro ρ t m
    have app (j : Nat) (y : X) (num : Numeral Q e f j y) :
        R (t,y) ↔ numberFormula (Function.update ρ i j) row := eq _ _ (next _ _ _ _ m num)
    exact (shadowIff p anc (u ρ t m) app).trans (exists_congr fun j => and_congr
      (scFin_limit ρ i j k b ne hi hk).symm Iff.rfl)
  | @bounded i k b row ne hi hk _ ih =>
    obtain ⟨G,new,next⟩ := extendAxes (Q:=Q) (e:=e) (f:=f) coords i
    obtain ⟨_,d,u⟩ := readDrawing p coords b
    obtain ⟨R,l,eq⟩ := ih new
    refine ⟨_,.outside (.shadow d (.outside l)),?_⟩
    intro ρ t m
    have app (j : Nat) (y : X) (num : Numeral Q e f j y) :
        (¬R (t,y)) ↔ ¬numberFormula (Function.update ρ i j) row := not_congr (eq _ _ (next _ _ _ _ m num))
    exact not_congr ((shadowIff p anc (u ρ t m) app).trans (exists_congr fun j => and_congr
      (scFin_limit ρ i j k b ne hi hk).symm Iff.rfl))

/-- An axial test starts with the moving point and the origin. All
    auxiliary coordinates are introduced by bounded projections. -/
def axial (Q : X → X → Prop) (e f o : X) (P : X → Prop) :=
  Region Q e f (fun g => g = id ∨ g = fun _ => o) P

theorem axialToRow (p : Spine Q e f o) (anc : Anchor Q e) {P : X → Prop}
    (h : axial Q e f o P) :
    ∃ φ, scFin_Row φ ∧ ∀ n x, Numeral Q e f n x → (P x ↔ scOne_hit 0 φ n) := by
  let J := fun ρ : Nat → Nat => fun x => Numeral Q e f (ρ 0) x
  have ctx : encoded Q e f (fun g => g = id ∨ g = fun _ => o) J := by
    constructor
    · rintro _ (rfl|rfl)
      · exact ⟨.ref 0,fun _ _ m => m⟩
      exact ⟨.lit 0,fun _ _ _ => p.origin⟩
    refine ⟨1,fun ρ x i j hi m => ?_⟩
    unfold J
    rw [Function.update_of_ne (Nat.ne_of_lt (show 0 < i from hi))]
    exact m
  obtain ⟨φ,row,eq⟩ := encodeRegion p anc h ctx
  refine ⟨φ,row,fun n x num => eq (Function.update (fun _ => 0) 0 n) x ?_⟩
  unfold J
  rw [Function.update_self]
  exact num

theorem rowToAxial (p : Spine Q e f o) (anc : Anchor Q e) (i : Nat)
    {φ : NFormula} (h : scFin_Row φ) :
    ∃ P, axial Q e f o P ∧ ∀ n x, Numeral Q e f n x → (P x ↔ scOne_hit i φ n) := by
  let g := fun j : Nat => if j=i then (id : X → X) else (fun _ => o)
  have ctx : ∀ j, (g j = id ∨ g j = fun _ => o) := by
    intro j
    by_cases u : j=i
    · exact .inl (if_pos u)
    exact .inr (if_neg u)
  obtain ⟨P,reg,eq⟩ := readRegion p anc h (Γ:=fun j => j = id ∨ j = fun _ => o) ctx
  refine ⟨P,reg,fun n x num => eq (Function.update (fun _ => 0) i n) x ?_⟩
  intro j
  unfold g
  by_cases u : j=i
  · subst j
    rw [Function.update_self,if_pos rfl]
    exact num
  rw [Function.update_of_ne u,if_neg u]
  exact p.origin

def isolatedMark (Q : X → X → Prop) (e : X) (P : X → Prop) :=
  ∀ x y, Mark Q e x → Mark Q e y → P x → P y → x=y

def regionLaw (Q : X → X → Prop) (e f o : X) :=
  ∀ P, axial Q e f o P → isolatedMark Q e P →
    (¬ ∀ x, Mark Q e x → ¬P x) → ∃ x, Mark Q e x ∧ P x

theorem regionExact (r : ReturnsAt K e f o) :
    scOne_complete ↔ regionLaw (Links K) e f o := by
  obtain ⟨p,anc,_⟩ := geometry r
  constructor
  · intro all P reg _ live
    obtain ⟨φ,h,eq⟩ := axialToRow p anc reg
    let ρ := fun _ : Nat => (0:Nat)
    have st := (scClean_derivation_iff ρ).mp (fun a u c => scOne_agree.mpr all a u c ρ)
    have found := scFin_open ρ st _ (.existsReg 0 (scFin_support h)) ρ (by
      intro never
      apply live
      intro x m px
      obtain ⟨n,num⟩ := markedIndex p m
      exact never ⟨n,(eq _ _ num).mp px⟩)
    obtain ⟨n,yes⟩ := found
    obtain ⟨x,num,m,_⟩ := index_value p n
    exact ⟨x,m,(eq _ _ num).mpr yes⟩
  intro law
  apply scOne_exact.mpr
  intro i φ h _ uniq live
  obtain ⟨P,reg,eq⟩ := rowToAxial p anc i h
  have sparse : isolatedMark (Links K) e P := by
    intro x y mx my px py
    obtain ⟨n,nx⟩ := markedIndex p mx
    obtain ⟨m,my⟩ := markedIndex p my
    obtain rfl := uniq n m ((eq _ _ nx).mp px) ((eq _ _ my).mp py)
    obtain ⟨_,_,_,pin⟩ := index_value p n
    exact (pin x nx).trans (pin y my).symm
  obtain ⟨x,m,px⟩ := law P reg sparse (by
    intro no
    apply live
    intro n hit
    obtain ⟨x,num,m,_⟩ := index_value p n
    exact no x m ((eq _ _ num).mpr hit))
  obtain ⟨n,num⟩ := markedIndex p m
  exact ⟨n,(eq _ _ num).mp px⟩

/-- The negative of the successor of each selected mark is the prescribed
    incidence profile on the entire radial axis. -/
def draws (Q : X → X → Prop) (e f o : X) (P : X → Prop) (a : X) :=
  SquareValue Q e f a ∧ ∀ y, Radial Q e y →
    (Q y a ↔ ∃ x t, Mark Q e x ∧ P x ∧ Plus Q e f x e t ∧ Plus Q e f t y o)

theorem oneDrawing (r : ReturnsAt K e f o) (P : X → Prop) {a b : X}
    (u : draws (Links K) e f o P a) (v : draws (Links K) e f o P b) : a=b := by
  have p := r.spine
  apply p.axis_unique (norm_square_fixed p u.1).1 (norm_square_fixed p v.1).1
  intro y ry
  exact ⟨fun h => p.symmetric ((v.2 y ry).mpr ((u.2 y ry).mp (p.symmetric h))),
    fun h => p.symmetric ((u.2 y ry).mpr ((v.2 y ry).mp (p.symmetric h)))⟩

theorem drawEmpty (r : ReturnsAt K e f o) {P : X → Prop}
    (empty : ∀ x, Mark (Links K) e x → ¬ P x) : draws (Links K) e f o P o := by
  have p := r.spine
  refine ⟨⟨o,o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩,fun y ry => ?_⟩
  exact ⟨fun h => (p.origin y (p.reverse ry h)).elim,
    by rintro ⟨x,_,m,h,_⟩; exact (empty x m h).elim⟩

theorem drawFound (r : ReturnsAt K e f o) {P : X → Prop}
    (uniq : isolatedMark (Links K) e P) (m : Mark (Links K) e x) (px : P x) :
    ∃ a, draws (Links K) e f o P a := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨j,num⟩ := markedIndex p m
  obtain ⟨u,a,idx,inv,sq,_⟩ := History.inverse_mark p anc ab j
  have step : Plus (Links K) e f x e u := by
    obtain ⟨y,yn,s⟩ := idx
    obtain ⟨_,_,_,pin⟩ := index_value p j
    exact (pin y yn).trans (pin x num).symm ▸ s
  obtain ⟨t,_,opp,hit⟩ := reciprocalContact p anc sq inv
  refine ⟨a,sq,fun y ry => (hit y ry).trans ?_⟩
  constructor
  · rintro rfl
    exact ⟨x,u,m,px,step,opp⟩
  rintro ⟨z,v,mz,pz,inc,sub⟩
  obtain rfl := uniq _ _ m mz px pz
  have op := Seed.moves p.incidence p.moves
  obtain rfl := op.single p.origin inc step
  exact op.cancel p.origin sub opp

theorem drawRead (r : ReturnsAt K e f o) {P : X → Prop} {a : X}
    (h : draws (Links K) e f o P a) :
    (∀ x, Mark (Links K) e x → ¬ P x) ∨ ∃ x, Mark (Links K) e x ∧ P x := by
  obtain ⟨p,anc,_⟩ := geometry r
  have ra := (norm_square_fixed p h.1).1
  rcases p.split ra with zero|live
  · left
    intro x m px
    have op := Seed.moves p.incidence p.moves
    obtain ⟨u,inc⟩ := op.sum_exists p.origin (b:=e) m.radial (.inl rfl)
    obtain ⟨t,neg⟩ := op.solve p.origin inc.1 (zero_axis p.origin)
    have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
    exact zero t (p.reverse rt ((h.2 t rt).mpr ⟨x,u,m,px,inc,neg⟩))
  obtain ⟨b,_,_,_,inv,_⟩ := p.two_sided_inverse ra live
  obtain ⟨t,rt,_,ht⟩ := reciprocalContact p anc h.1 inv
  obtain ⟨x,_,m,px,_⟩ := (h.2 t rt).mp ((ht t rt).mpr rfl)
  exact .inr ⟨x,m,px⟩

def profileLaw (Q : X → X → Prop) (e f o : X) : Prop :=
  ∀ P, axial Q e f o P → isolatedMark Q e P →
    (¬ ∀ x, Mark Q e x → ¬P x) → ∃ a, draws Q e f o P a

theorem profileExact (r : ReturnsAt K e f o) :
    scOne_complete ↔ profileLaw (Links K) e f o := by
  refine (regionExact r).trans ?_
  constructor
  · intro law P reg u ne
    obtain ⟨x,m,h⟩ := law P reg u ne
    exact drawFound r u m h
  intro law P reg u ne
  obtain ⟨_,h⟩ := law P reg u ne
  exact (drawRead r h).resolve_left ne

def window (Q : X → X → Prop) (e q : X) (P : X → Prop) (x : X) : Prop :=
  P x ∧ ¬ NormLess Q e q x

theorem isolatedWindow (q : X) {P : X → Prop} (h : isolatedMark Q e P) :
    isolatedMark Q e (window Q e q P) :=
  fun x y a b u v => h x y a b u.1 v.1

/-- On every bounded window the requested point exists unconditionally.
    The point still answers the entire radial row. -/
theorem windowDrawing (r : ReturnsAt K e f o) {q : X} (m : Mark (Links K) e q)
    {P : X → Prop} (reg : axial (Links K) e f o P) (u : isolatedMark (Links K) e P) :
    ∃ a, draws (Links K) e f o (window (Links K) e q P) a := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨φ,h,t⟩ := axialToRow p anc reg
  obtain ⟨j,num⟩ := markedIndex p m
  let b := fun n => scFin_eval (Function.update (fun _ => 0) 0 n) φ
  have hit (n : Nat) (x : X) (v : Numeral (Links K) e f n x) :
      b n = true ↔ P x := (scFin_eval_iff h _).trans (t _ _ v).symm
  by_cases seen : scFin_any j b = true
  · obtain ⟨n,nj,y⟩ := (scFin_some _ _).mp seen
    obtain ⟨x,nx,mx,_⟩ := index_value p n
    exact drawFound r (isolatedWindow q u) mx
      ⟨(hit n x nx).mp y,fun lt => Nat.not_lt_of_ge nj ((index_order p anc num nx).mp lt)⟩
  refine ⟨o,drawEmpty r ?_⟩
  rintro x mx ⟨px,no⟩
  obtain ⟨n,nx⟩ := markedIndex p mx
  exact seen ((scFin_some _ _).mpr ⟨n,Nat.le_of_not_gt fun lt => no
    ((index_order p anc num nx).mpr lt),(hit n x nx).mpr px⟩)

theorem foundWindow (r : ReturnsAt K e f o) {P : X → Prop} (u : isolatedMark (Links K) e P)
    (m : Mark (Links K) e x) (px : P x) {q a : X} (le : ¬ NormLess (Links K) e q x)
    (h : draws (Links K) e f o P a) :
    draws (Links K) e f o (window (Links K) e q P) a := by
  refine ⟨h.1,fun y ry => (h.2 y ry).trans ?_⟩
  constructor
  · rintro ⟨z,b,mz,pz,rest⟩
    exact ⟨z,b,mz,⟨pz,u x z m mz px pz ▸ le⟩,rest⟩
  rintro ⟨z,b,mz,pz,rest⟩
  exact ⟨z,b,mz,pz.1,rest⟩

theorem windowTransition (r : ReturnsAt K e f o) {P : X → Prop}
    (u : isolatedMark (Links K) e P) {a b q s : X}
    (ha : draws (Links K) e f o (window (Links K) e q P) a)
    (hb : draws (Links K) e f o (window (Links K) e s P) b) :
    a=o ∨ b=o ∨ a=b := by
  rcases drawRead r ha with empty|⟨x,m,px⟩
  · exact .inl (oneDrawing r _ ha (drawEmpty r empty))
  rcases drawRead r hb with empty|⟨y,n,py⟩
  · exact .inr (.inl (oneDrawing r _ hb (drawEmpty r empty)))
  obtain ⟨d,hd⟩ := drawFound r u m px.1
  exact .inr (.inr ((oneDrawing r _ ha (foundWindow r u m px.1 px.2 hd)).trans
    (oneDrawing r _ (foundWindow r u n py.1 py.2 hd) hb)))

/-- Repetition along arbitrarily large marks, with no modulus or
    predetermined point. -/
def recurrent (Q : X → X → Prop) (e f o : X) (P : X → Prop) :=
  ∃ a, ∀ x, Mark Q e x → ∃ q, Mark Q e q ∧ ¬ NormLess Q e q x ∧
    draws Q e f o (window Q e q P) a

theorem largerMark (r : ReturnsAt K e f o) (a : Mark (Links K) e x) (b : Mark (Links K) e y) :
    ∃ q, Mark (Links K) e q ∧ ¬ NormLess (Links K) e q x ∧ ¬ NormLess (Links K) e q y := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨i,h⟩ := markedIndex p a
  obtain ⟨j,t⟩ := markedIndex p b
  obtain ⟨q,v,m,_⟩ := index_value p (i+j)
  exact ⟨q,m,fun lt => Nat.not_lt_of_ge (Nat.le_add_right i j) ((index_order p anc v h).mp lt),
    fun lt => Nat.not_lt_of_ge (Nat.le_add_left j i) ((index_order p anc v t).mp lt)⟩

theorem recurrenceIff (r : ReturnsAt K e f o) {P : X → Prop}
    (u : isolatedMark (Links K) e P) :
    recurrent (Links K) e f o P ↔ ∃ a, draws (Links K) e f o P a := by
  have p := r.spine
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨q,_,_,d⟩ := h o (Mark.zero p.origin)
    rcases drawRead r d with empty|⟨x,m,px⟩
    · have eq := oneDrawing r _ d (drawEmpty r empty)
      refine ⟨o,drawEmpty r ?_⟩
      intro x m px
      obtain ⟨s,_,le,b⟩ := h x m
      have op := Seed.moves p.incidence p.moves
      obtain ⟨t,inc⟩ := op.sum_exists p.origin (b:=e) m.radial (.inl rfl)
      obtain ⟨y,sub⟩ := op.solve p.origin inc.1 (zero_axis p.origin)
      have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
      exact p.origin _ (eq ▸ p.reverse ry ((b.2 y ry).mpr ⟨x,t,m,⟨px,le⟩,inc,sub⟩))
    exact drawFound r u m px.1
  rintro ⟨a,h⟩
  refine ⟨a,fun x m => ?_⟩
  rcases drawRead r h with empty|⟨y,n,py⟩
  · obtain rfl := oneDrawing r _ h (drawEmpty r empty)
    exact ⟨x,m,fun lt => lt.2 rfl,drawEmpty r fun z k t => empty z k t.1⟩
  obtain ⟨q,mq,lx,ly⟩ := largerMark r m n
  exact ⟨q,mq,lx,foundWindow r u n py ly h⟩

def recurrenceLaw (Q : X → X → Prop) (e f o : X) :=
  ∀ P, axial Q e f o P → isolatedMark Q e P →
    (¬ ∀ x, Mark Q e x → ¬P x) → recurrent Q e f o P

theorem recurrenceExact (r : ReturnsAt K e f o) :
    scOne_complete ↔ recurrenceLaw (Links K) e f o :=
  (profileExact r).trans
    ⟨fun law P d u n => (recurrenceIff r u).mpr (law P d u n),
      fun law P d u n => (recurrenceIff r u).mp (law P d u n)⟩

theorem recurrenceChart (r : ReturnsAt K e f o) :
    recurrenceLaw (Links K) e f o ↔ chartSearch (Links K) e f o :=
  (recurrenceExact r).symm.trans (scOne_return_exact.trans (chartExact r))

end Concise.Front.Scope
