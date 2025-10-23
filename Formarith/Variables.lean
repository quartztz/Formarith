inductive Expr where
| Cst (n : Nat)
| Var (x : String)
| Add (e1 : Expr) (e2 : Expr)
| Mul (e1 : Expr) (e2 : Expr)
-- | Let (x : String) (v : Expr) (body : Expr) -- :(

abbrev Ctx := String -> Option Nat
def Ctx.empty: Ctx := λ _ => none
def Ctx.lookup {ctx : Ctx} (x : String): Option Nat := ctx x
def Ctx.insert {ctx : Ctx} (x : String) (v : Nat): Ctx := λ y =>
  if x == y then some v else ctx.lookup y

@[simp]
def eval (ctx: Ctx) : Expr -> Option Nat
| .Cst n => some n
| .Var x => ctx.lookup x
| .Add e1 e2 =>
  eval ctx e1 >>= λ v1 =>
  eval ctx e2 >>= λ v2 =>
  v1 >>= λ n1 => pure (n1 + v2)
| .Mul e1 e2 =>
  eval ctx e1 >>= λ v1 =>
  eval ctx e2 >>= λ v2 =>
  v1 >>= λ n1 => pure (n1 * v2)

-- test term!
#eval @eval (Ctx.empty.insert "x" 2) (.Mul (.Add (.Var "x") (.Cst 1)) (.Cst 4))

-- the original changes in semantics that were planned are still given. In the
-- end, they weren't implemented due to technical problems.

-- they are still sound and can be proven on paper! lean is just bothersome with
-- this sort of stuff.

-- for every existing "_l", "_r" rule, we add a context, like this:
/-
      (ctx, e1) ~> (ctx', e1')
----------------------------------- add_l
 (ctx, Add e1 e2) ~> (ctx', Add e1' e2)
-/
-- "_eval" rules for binops don't change the context.

-- additionally, we add the following rules for lets and vars.
/-
          ctx[x] = n
-------------------------------- var_eval
  (ctx, Var x) ~> (ctx, Cst n)

      (ctx, v) ~> (ctx', v')
-------------------------------- let_l
(ctx, Let x v b) ~> (ctx, Let x v' b)

-------------------------------- let_eval
(ctx, Let x (Cst n) b) ~> ((x -> n) ++ ctx, b)

fig 3: smallsteps semantics for variables in this arith language.
-/

inductive Step {ctx: Ctx} : Expr -> Expr -> Prop where
| add_l :
  Step e1 e1' -> Step (.Add e1 e2) (.Add e1' e2)
| add_r :
  Step e2 e2' -> Step (.Add (.Cst n) e2) (.Add (.Cst n) e2')
| add_eval :
  Step (.Add (.Cst n1) (.Cst n2)) (.Cst (n1 + n2))
| mul_l :
  Step (e1) (e1') -> Step (.Mul e1 e2) (.Mul e1' e2)
| mul_r :
  Step e2 e2' -> Step (.Mul (.Cst n) e2) (.Mul (.Cst n) e2')
| mul_eval :
  Step (.Mul (.Cst n1) (.Cst n2)) (.Cst (n1 * n2))
| var_eval :
  ctx.lookup x = some n -> Step (.Var x) (.Cst n)
-- vestiges of a long gone era
-- | let_l :
--   Step (ctx, v) (ctx', v') -> Step (ctx, .Let x v b) (ctx', .Let x v' b)
-- | let_eval :
--   Step (ctx, .Let x (.Cst n) b) (ctx.insert x n, b)

notation:40 ctx "⊢" e " ~> " e' => @Step ctx e e'

inductive Steps {ctx : Ctx} : Expr -> Expr -> Prop where
| refl {e} : @Steps ctx e e
| tail {e1 e2 e3} : @Steps ctx e1 e2 -> @Step ctx e2 e3 -> @Steps ctx e1 e3

notation:40 ctx "⊢" e " ~>* " e' => @Steps ctx e e'

theorem Steps.trans {ctx s1 s2 s3} :
  (ctx ⊢ s1 ~>* s2) -> (ctx ⊢ s2 ~>* s3) -> (ctx ⊢ s1 ~>* s3) := by
  intros h1 h2
  induction h2 with
  | refl => assumption
  | tail h2' h3' ih =>
    apply Steps.tail ih h3'

theorem step_preserves_eval {ctx s s'} : (ctx ⊢ s ~> s') -> @eval ctx s = @eval ctx s' := by
  intro hstep
  induction hstep <;> simp [*] at *

theorem steps_preserve_eval {e e' ctx} : (ctx ⊢ e ~>* e') -> @eval ctx e = @eval ctx e' := by
  intro hsteps
  induction hsteps with
  | refl => simp [*]
  | tail ee2 e2e3 ih =>
    rename_i e2 e3
    rw [ih]
    exact step_preserves_eval e2e3

theorem eval_impl_sound {e n ctx} : (ctx ⊢ e ~>* .Cst n) -> @eval ctx e = some n := by
  intros hsteps
  simp [steps_preserve_eval hsteps]

theorem eval_impl_complete {e ctx n} : @eval ctx e = some n -> ctx ⊢ e ~>* (.Cst n) := by
  induction e generalizing n with
  | Cst n =>
    simp
    intros h; rw [h]
    constructor
  | Var x =>
    simp; intro h
    apply Steps.tail (Steps.refl)
    constructor
    assumption
  | Add e1 e2 ih1 ih2 =>
    have left : ∀ e1', (ctx ⊢ e1 ~>* e1') -> ctx ⊢ (.Add e1 e2) ~>* (.Add e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    have right {n1} : ∀ e2', (ctx ⊢ e2 ~>* e2') -> ctx ⊢ (.Add (.Cst n1) e2) ~>* (.Add (.Cst n1) e2') := by
      intros e2' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption

    let on1 := @eval ctx e1
    let on2 := @eval ctx e2
    cases heq1 : on1 <;> unfold on1 at heq1
    case none =>
      simp; rw [heq1]; simp
    rename_i n1
    cases heq2 : on2 <;> unfold on2 at heq2
    case none =>
      simp; rw [heq2]; simp
    rename_i n2
    simp; rw [heq1, heq2]; simp
    intro hsum
    apply Steps.trans (left (.Cst n1) (@ih1 n1 heq1))
    apply Steps.tail (right (.Cst n2) (@ih2 n2 heq2))
    rw [<- hsum]
    constructor
  | Mul e1 e2 ih1 ih2 =>
    have left : ∀ e1', (ctx ⊢ e1 ~>* e1') -> ctx ⊢ (.Mul e1 e2) ~>* (.Mul e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    have right {n1} : ∀ e2', (ctx ⊢ e2 ~>* e2') -> ctx ⊢ (.Mul (.Cst n1) e2) ~>* (.Mul (.Cst n1) e2') := by
      intros e2' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption

    let on1 := @eval ctx e1
    let on2 := @eval ctx e2
    cases heq1 : on1 <;> unfold on1 at heq1
    case none =>
      simp; rw [heq1]; simp
    rename_i n1
    cases heq2 : on2 <;> unfold on2 at heq2
    case none =>
      simp; rw [heq2]; simp
    rename_i n2
    simp; rw [heq1, heq2]; simp
    intro hsum
    apply Steps.trans (left (.Cst n1) (@ih1 n1 heq1))
    apply Steps.tail (right (.Cst n2) (@ih2 n2 heq2))
    rw [<- hsum]
    constructor
