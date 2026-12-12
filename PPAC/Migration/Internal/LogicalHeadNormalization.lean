import PPAC.Migration.Internal.LogicalStaticQueries
import PPAC.Migration.Internal.HornExprExistence

/-! Normalize a nested logical axiom head in the original order of its existential codes. -/
namespace PPAC.Migration.Internal.LogicalHeadNormalization
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

inductive Ref (n s : Nat) where
  | arg : Fin n → Ref n s
  | prior : Fin s → Ref n s

def Ref.value {α} (env : Fin n → α) (prior : Fin s → α) : Ref n s → α
  | .arg i => env i
  | .prior i => prior i

/-- The list order fixes the field vector in the original constructor formula. -/
def fields {α} (env : Fin n → α) (prior : Fin s → α) :
    (args : List (Ref n s)) → Fin args.length → α
  | List.nil, i => Fin.elim0 i
  | a :: tail, i => Fin.cases (a.value env prior) (fields env prior tail) i

private theorem fields_map {α β} (f : α → β) (env : Fin n → α) (p : Fin s → α)
    (args : List (Ref n s)) :
    (fun i => f (fields env p args i)) = fields (fun i => f (env i)) (fun i => f (p i)) args := by
  induction args with
  | nil => funext i; exact Fin.elim0 i
  | cons a tail ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases a <;> rfl
    · exact congrFun ih j

structure Node (n s : Nat) where
  tag : Nat
  args : List (Ref n s)

def Node.expr (node : Node n s) (p : Fin s → Expr n) : Expr n :=
  .node (.literal node.tag) (List.ofFn (fields Expr.var p node.args))

def Node.code (node : Node n s) (w y : Fin m) (env : Fin n → Fin m) (p : Fin s → Fin m) : Formula m :=
  SyntaxNodeSyntax.constructor node.args.length node.tag w (fields env p node.args) y

private theorem Node.code_rename (node : Node n s) (w y : Fin m) (env : Fin n → Fin m)
    (p : Fin s → Fin m) (r : Fin m → Fin l) :
    (node.code w y env p).rename r = node.code (r w) (r y) (r ∘ env) (r ∘ p) := by
  simp only [code, SyntaxNodeSyntax.constructor_rename, fields_map, Function.comp_def]

private theorem Node.graph_iff {Γ : Context m} (hZ : ZFContext.Evidence Γ) (node : Node n s)
    (w y : Fin m) (env : Fin n → Fin m) (p : Fin s → Expr n) (xs : Fin s → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat n w env))
    (hp : ∀ i, Derives Γ (graph (p i) w env (xs i))) :
    Derives Γ ((graph (node.expr p) w env y).iff (node.code w y env xs)) := by
  apply HornExprConstructor.constructor_iff hZ _ _ _ _ _ _ _ hw hn
  obtain ⟨_, args⟩ := node
  induction args with
  | nil => intro i; exact Fin.elim0 i
  | cons a tail ih =>
    intro i
    refine Fin.cases ?_ (fun j => ih j) i
    cases a with
    | arg j => exact .conjI (environmentNat_at w env hn j) (.eqRefl _)
    | prior j => exact hp j

/-- Each bind records one node before nodes that use it. Index zero refers to the newest node. -/
inductive Program (n : Nat) : Nat → Nat → Type where
  | root {s} : Node n s → Program n s 0
  | bind {s k} : Node n s → Program n (s+1) k → Program n s (k+1)

namespace Program

def result : Program n s k → (Fin s → Expr n) → Expr n
  | .root a, p => a.expr p
  | .bind a rest, p => rest.result (Fin.cases (a.expr p) p)

def parts : Program n s k → (Fin s → Expr n) → Fin k → Expr n
  | .root _, _ => Fin.elim0
  | .bind a rest, p => Fin.cases (a.expr p) (rest.parts (Fin.cases (a.expr p) p))

def atValues : Program n s k → (w row : Fin m) → (Fin n → Fin m) → (Fin s → Fin m) →
    (Fin k → Fin m) → Formula m
  | .root a, w, row, env, p, _ => a.code w row env p
  | .bind a rest, w, row, env, p, ys => (a.code w (ys 0) env p).conj
      (rest.atValues w row env (Fin.cases (ys 0) p) (fun i => ys i.succ))

private theorem map_cases {α β} (f : α → β) (a : α) (p : Fin s → α) :
    f ∘ Fin.cases a p = Fin.cases (f a) (f ∘ p) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem atValues_rename (P : Program n s k) (w row : Fin m) (env : Fin n → Fin m)
    (p : Fin s → Fin m) (ys : Fin k → Fin m) (r : Fin m → Fin l) :
    (P.atValues w row env p ys).rename r = P.atValues (r w) (r row) (r ∘ env) (r ∘ p) (r ∘ ys) := by
  induction P with
  | root a => exact a.code_rename _ _ _ _ _
  | bind a rest ih =>
    simp only [atValues, Formula.rename, Node.code_rename, ih, map_cases, Function.comp_apply]
    rfl

/-- At fixed witnesses, evaluate each child before its parent in both directions. -/
private theorem atValues_spec {Γ : Context m} (hZ : ZFContext.Evidence Γ) (P : Program n s k)
    (w row : Fin m) (env : Fin n → Fin m) (p : Fin s → Expr n) (xs : Fin s → Fin m)
    (ys : Fin k → Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat n w env))
    (hp : ∀ i, Derives Γ (graph (p i) w env (xs i))) :
    Derives Γ (P.atValues w row env xs ys) ↔
      (Derives Γ (graph (P.result p) w env row) ∧ ∀ i, Derives Γ (graph (P.parts p i) w env (ys i))) := by
  induction P with
  | root a =>
    have h := a.graph_iff hZ w row env p xs hw hn hp
    exact ⟨fun c => ⟨.impE (.conjR h) c, fun i => Fin.elim0 i⟩, fun ⟨g, _⟩ => .impE (.conjL h) g⟩
  | bind a rest ih =>
    have h := a.graph_iff hZ w (ys 0) env p xs hw hn hp
    let p' : Fin (_+1) → Expr n := Fin.cases (a.expr p) p
    let xs' : Fin (_+1) → Fin m := Fin.cases (ys 0) xs
    have tail (first : Derives Γ (graph (a.expr p) w env (ys 0))) :=
      ih p' xs' (fun i => ys i.succ) (Fin.cases first hp)
    constructor
    · intro c
      have first := Derives.impE (.conjR h) (.conjL c)
      obtain ⟨root, other⟩ := (tail first).mp (.conjR c)
      exact ⟨root, Fin.cases first other⟩
    · rintro ⟨root, values⟩
      exact .conjI (.impE (.conjL h) (values 0)) ((tail (values 0)).mpr ⟨root, fun i => values i.succ⟩)

/-- The external rule has no prior nodes. The existential block introduces exactly its intermediate codes. -/
def matrix (P : Program n 0 k) (w row : Fin m) (env : Fin n → Fin m) (ys : Fin k → Fin m) :=
  P.atValues w row env Fin.elim0 ys

theorem matrix_rename (P : Program n 0 k) (w row : Fin m) (env : Fin n → Fin m)
    (ys : Fin k → Fin m) (r : Fin m → Fin l) :
    (P.matrix w row env ys).rename r = P.matrix (r w) (r row) (r ∘ env) (r ∘ ys) := by
  have empty : r ∘ (Fin.elim0 : Fin 0 → Fin m) = Fin.elim0 := funext fun i => Fin.elim0 i
  simp only [matrix, atValues_rename, empty]

def body (P : Program n 0 k) (w row : Fin m) (env : Fin n → Fin m) :=
  P.matrix (old k w) (old k row) (old k ∘ env) (slot k)

def normalized (P : Program n 0 k) (w row : Fin m) (env : Fin n → Fin m) :=
  existsMany k (P.body w row env)

theorem body_lift (P : Program n 0 k) (w row : Fin m) (env : Fin n → Fin m) (r : Fin m → Fin l) :
    (P.body w row env).rename (lift k r) = P.body (r w) (r row) (r ∘ env) := by
  simp only [body, matrix_rename, Function.comp_def, lift_old, lift_slot]

theorem normalized_rename (P : Program n 0 k) (w row : Fin m) (env : Fin n → Fin m) (r : Fin m → Fin l) :
    (P.normalized w row env).rename r = P.normalized (r w) (r row) (r ∘ env) := by
  simp only [normalized, existsMany_rename, body_lift]

theorem intro_normalized (P : Program n 0 k) {Γ : Context m} (w row : Fin m) (env : Fin n → Fin m)
    (ys : Fin k → Fin m) (hc : Derives Γ (P.matrix w row env ys)) : Derives Γ (P.normalized w row env) := by
  apply HornBinderRules.intro_many k _ ys
  exact of_eq (by simp only [body, matrix_rename, Function.comp_def, assign_old, assign_slot]) hc

theorem head_iff (P : Program n 0 k) {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m)
    (env : Fin n → Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat n w env)) :
    Derives Γ ((graph (P.result Fin.elim0) w env row).iff (P.normalized w row env)) := by
  let H := graph (P.result Fin.elim0) w env row
  apply Derives.conjImpI
  · have root : Derives (Context.add H Γ) H := .hyp (Or.inl rfl)
    apply HornExprExistence.with_values (ZFContext.add hZ H) k (P.parts Fin.elim0) w env (add hw H) (add hn H) _
    intro l Δ r ys hz homega henv move values
    have spec := P.atValues_spec hz (r w) (r row) (r ∘ env) Fin.elim0 Fin.elim0 ys homega henv
      (fun i => Fin.elim0 i)
    apply of_eq (P.normalized_rename w row env r).symm
    exact P.intro_normalized _ _ _ ys (spec.mpr ⟨of_eq (graph_rename _ _ _ _ r) (move root), values⟩)
  · let E := P.normalized w row env
    let B := P.body w row env
    let Δ := Context.add B (raisedContext k (Context.add E Γ))
    apply HornBinderRules.eliminate_many k B _ (.hyp (Or.inl rfl))
    have hz := HornBinderRules.zf_body k (ZFContext.add hZ E) B
    have homega := of_eq (omega_rename w (old k)) (HornBinderRules.under_body k (add hw E) B)
    have henv := of_eq (environmentNat_rename n w env (old k)) (HornBinderRules.under_body k (add hn E) B)
    have matrix : Derives Δ B := .hyp (Or.inl rfl)
    have spec := P.atValues_spec hz (old k w) (old k row) (old k ∘ env) Fin.elim0 Fin.elim0 (slot k)
      homega henv (fun i => Fin.elim0 i)
    exact of_eq (graph_rename _ _ _ _ (old k)).symm (spec.mp matrix).1

/-- Normalize an expression inside the original existential query, preserving its test at the witness. -/
theorem query_iff (P : Program n 0 k) {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m)
    (env : Fin n → Fin m) (guard : Formula (m+1)) (hw : Derives Γ (omega w))
    (hn : Derives Γ (environmentNat n w env)) :
    Derives Γ ((Formula.ex ((graph (P.result Fin.elim0) w.castSucc (Fin.castSucc ∘ env) (Fin.last m)).conj guard)).iff
      (.ex ((P.normalized w.castSucc (Fin.last m) (Fin.castSucc ∘ env)).conj guard))) := by
  apply FormulaCodeCongruence.ex_congr
  apply FormulaCodeCongruence.conj_congr _ (SyntaxTypeLocalTransfer.iff_refl guard)
  exact P.head_iff (ZFContext.rename hZ Fin.castSucc) w.castSucc (Fin.last m) (Fin.castSucc ∘ env)
    (of_eq (omega_rename w _) (Derives.rename Fin.castSucc hw))
    (of_eq (environmentNat_rename n w env _) (Derives.rename Fin.castSucc hn))

end Program

end PPAC.Migration.Internal.LogicalHeadNormalization
