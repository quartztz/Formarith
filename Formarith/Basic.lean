inductive Expr where
| Cst (n : Nat)
| Add (e1 : Expr) (e2 : Expr)
| Mul (e1 : Expr) (e2 : Expr)

@[simp]
def eval : Expr -> Nat
| .Cst n => n
| .Add e1 e2 => (eval e1) + (eval e2)
| .Mul e1 e2 => (eval e1) * (eval e2)

-- test term!
#eval eval (.Mul (.Add (.Cst 2) (.Cst 1)) (.Cst 4))

-- the semantics we choose are the following (somewhat straightforward):
/-
                e1 ~> e1'
----------------------------------------- add_l
         Add e1 e2 ~> Add e1' e2

                e2 ~> e2'
----------------------------------------- add_r
   Add (Cst n1) e2 ~> Add (Cst n1) e2'

----------------------------------------- add_eval
 Add (Cst n1) (Cst n2) ~> Cst (n1 + n2)

                e1 ~> e1'
----------------------------------------- mul_l
         Mul e1 e2 ~> Mul e1' e2

                e2 ~> e2'
----------------------------------------- mul_r
   Mul (Cst n1) e2 ~> Mul (Cst n1) e2'

----------------------------------------- mul_eval
 Mul (Cst n1) (Cst n2) ~> Cst (n1 * n2)

fig 1: smallsteps semantics of our small arith language. we enforce left-to-right
       evaluation.
-/

-- here, we formalize these induction rules.
inductive Step : Expr -> Expr -> Prop where
| add_l : Step e1 e1' -> Step (.Add e1 e2) (.Add e1' e2)
| add_r : Step e2 e2' -> Step (.Add (.Cst n) e2) (.Add (.Cst n) e2')
| add_eval : Step (.Add (.Cst n1) (.Cst n2)) (.Cst (n1 + n2))
| mul_l : Step e1 e1' -> Step (.Mul e1 e2) (.Mul e1' e2)
| mul_r : Step e2 e2' -> Step (.Mul (.Cst n) e2) (.Mul (.Cst n) e2')
| mul_eval : Step (.Mul (.Cst n1) (.Cst n2)) (.Cst (n1 * n2))

notation:40 e " ~> " e' => Step e e'

-- and we compute their refltrans closure.
inductive Steps : Expr -> Expr -> Prop where
| refl {e} : Steps e e
| tail {e1 e2 e3} : Steps e1 e2 -> Step e2 e3 -> Steps e1 e3

notation:40 e " ~>* " e' => Steps e e'

-- helper lemma about composition of steps
theorem Steps.trans {e1 e2 e3} : (e1 ~>* e2) -> (e2 ~>* e3) -> (e1 ~>* e3) := by
  intros h1 h2
  induction h2 with
  | refl => assumption
  | tail h2' h3' ih =>
    exact Steps.tail ih h3'

-- (e ~> e') -> eval e = eval e'
theorem step_preserves_eval {e e'} : (e ~> e') -> eval e = eval e' := by
  intro hstep
  induction hstep
  all_goals simp [*]

-- (e ~>* e') -> eval e = eval e'
theorem steps_preserve_eval {e e'} : (e ~>* e') -> eval e = eval e' := by
  intro hsteps
  induction hsteps with
  | refl => simp [*]
  | tail ee2 e2e3 ih =>
    rename_i e2 e3
    rw [ih]
    exact step_preserves_eval e2e3

-- fun theorem to prove:
-- if e reduces to a constant term, then it evaluates to the value of that
-- constant term.
-- given our previous lemma, this is pretty straightforward.
theorem eval_impl_sound {e n} : (e ~>* .Cst n) -> eval e = n := by
  intros hsteps
  simp [steps_preserve_eval hsteps]

-- big theorem we need to prove
-- for every expression e, e reduces to a constant term whose value is its
-- evaluation through eval.
-- in other words, the implementation of e agrees with the smallstep semantics.
theorem eval_impl_complete {e} : e ~>* (.Cst (eval e)) := by
  -- we perform this proof by induction on the structure of the expression: this
  -- ensures that at every step we have the right induction hypothesis to properly
  -- reduce the current term.
  induction e with
  -- for constants, this is true by definition
  | Cst n => constructor

  -- for addition and multiplication, we have to prove a statement of the form:
  -- Add e1 e2 ~>* Add (Cst n1) e2 ~>* Add (Cst n1) (Cst n2) ~>* Cst (n1 + n2)
  -- while our context tells us that e1 ~>* Cst n1 and e2 ~>* Cst n2.

  -- this is straightforward enough, and it's proved by repeated application
  -- of the rules. it does, however, lead to verbose and repeated proofs.

  -- this could be made more succint probably, or at least more readable, with
  -- lemmas and automation.
  | Add e1 e2 ih1 ih2 =>
    -- repeated application of left, properly generalized to allow for induction
    have left : ∀ e1', (e1 ~>* e1') -> (.Add e1 e2) ~>* (.Add e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    -- repeated application of right, similarly generalized. the proof is the
    -- exact same.
    have right : ∀ e2', (e2 ~>* e2') -> (.Add (.Cst (eval e1)) e2) ~>* (.Add (.Cst (eval e1)) e2') := by
      intros e2' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption

    apply Steps.trans (left (.Cst (eval e1)) ih1)
    apply Steps.tail (right (.Cst (eval e2)) ih2)
    constructor
  -- the proof of this is equal to that of Addition, so it won't be discussed in
  -- detail.
  | Mul e1 e2 ih1 ih2 =>
    have left : ∀ e1', (e1 ~>* e1') ->  (.Mul e1 e2) ~>* (.Mul e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    have right : ∀ e2', (e2 ~>* e2') -> (.Mul (.Cst (eval e1)) e2) ~>* (.Mul (.Cst (eval e1)) e2') := by
      intros e2' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption

    apply Steps.trans (left (.Cst (eval e1)) ih1)
    apply Steps.tail (right (.Cst (eval e2)) ih2)
    constructor
