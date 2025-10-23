inductive Expr where
| Cst (n : Nat)
| Add (e1 : Expr) (e2 : Expr)
| Mul (e1 : Expr) (e2 : Expr)
| Lt (e1 : Expr) (e2 : Expr)
| Eq (e1 : Expr) (e2 : Expr)
| Ite (c : Expr) (t : Expr) (e : Expr)

@[simp]
def eval : Expr -> Nat
| .Cst n => n
| .Lt e1 e2 => if (eval e1) < (eval e2) then 1 else 0
| .Eq e1 e2 => if (eval e1) = (eval e2) then 1 else 0
| .Add e1 e2 => (eval e1) + (eval e2)
| .Mul e1 e2 => (eval e1) * (eval e2)
| .Ite c t e => if (eval c) != 0 then eval t else eval e

-- for conditionals, we add the following rules:
/-
-- less than

                e1 ~> e1'
----------------------------------------- lt_l
         Lt e1 e2 ~> Lt e1' e2

                e2 ~> e2'
----------------------------------------- lt_r
    Lt (Cst n1) e2 ~> Lt (Cst n1) e2'

                n1 < n2
----------------------------------------- lt_t
           Lt n1 n2 ~> Cst 1

                n1 >= n2
----------------------------------------- lt_f
           Lt n1 n2 ~> Cst 0

-- equals

                e1 ~> e1'
----------------------------------------- eq_l
         Eq e1 e2 ~> Eq e1' e2

                e2 ~> e2'
----------------------------------------- eq_r
    Eq (Cst n1) e2 ~> Eq (Cst n1) e2'

                n1 = n2
----------------------------------------- eq_t
           Eq n1 n2 ~> Cst 1

                n1 ≠ n2
----------------------------------------- eq_f
           Eq n1 n2 ~> Cst 0

-- if then else

                c ~> c'
----------------------------------------- ite_c
        Ite c t e ~> Ite c' t e

----------------------------------------- ite_f
         Ite (Cst 0) t e ~> e

                 n ≠ 0
----------------------------------------- ite_t
         Ite (Cst n) t e ~> t
fig 2: smallsteps semantics for conditionals.
-/

inductive Step : Expr -> Expr -> Prop where
| add_l : Step e1 e1' -> Step (.Add e1 e2) (.Add e1' e2)
| add_r : Step e2 e2' -> Step (.Add (.Cst n) e2) (.Add (.Cst n) e2')
| add_eval : Step (.Add (.Cst n1) (.Cst n2)) (.Cst (n1 + n2))
| mul_l : Step e1 e1' -> Step (.Mul e1 e2) (.Mul e1' e2)
| mul_r : Step e2 e2' -> Step (.Mul (.Cst n) e2) (.Mul (.Cst n) e2')
| mul_eval : Step (.Mul (.Cst n1) (.Cst n2)) (.Cst (n1 * n2))
| lt_l : Step e1 e1' -> Step (.Lt e1 e2) (.Lt e1' e2)
| lt_r : Step e2 e2' -> Step (.Lt (.Cst n) e2) (.Lt (.Cst n) e2')
| lt_t : n < m -> Step (.Lt (.Cst n) (.Cst m)) (.Cst 1)
| lt_f : n >= m -> Step (.Lt (.Cst n) (.Cst m)) (.Cst 0)
| eq_l : Step e1 e1' -> Step (.Eq e1 e2) (.Eq e1' e2)
| eq_r : Step e2 e2' -> Step (.Eq (.Cst n) e2) (.Eq (.Cst n) e2')
| eq_t : n = m -> Step (.Eq (.Cst n) (.Cst m)) (.Cst 1)
| eq_f : n ≠ m -> Step (.Eq (.Cst n) (.Cst m)) (.Cst 0)
| ite_c : Step c c' -> Step (.Ite c t e) (.Ite c' t e)
| ite_f : Step (.Ite (.Cst 0) t e) (e)
| ite_t : n ≠ 0 -> Step (.Ite (.Cst n) t e) (t)

notation:40 e " ~> " e' => Step e e'

inductive Steps : Expr -> Expr -> Prop where
| refl {e} : Steps e e
| tail {e1 e2 e3} : Steps e1 e2 -> Step e2 e3 -> Steps e1 e3

notation:40 e " ~>* " e' => Steps e e'

def testIte : Expr :=
  .Ite (.Eq (.Cst 5) (.Add (.Cst 2) (.Cst 3)))
        (.Cst 100)
        (.Cst 200)

#eval eval testIte

def testIteFalse : Expr :=
  .Ite (.Lt (.Cst 2) (.Cst 1))
        (.Cst 100)
        (.Cst 200)

#eval eval testIteFalse

theorem Steps.trans {e1 e2 e3} : (e1 ~>* e2) -> (e2 ~>* e3) -> (e1 ~>* e3) := by
  intros h1 h2
  induction h2 with
  | refl => assumption
  | tail h2' h3' ih =>
    exact Steps.tail ih h3'

theorem step_preserves_eval {e e'} : (e ~> e') -> eval e = eval e' := by
  intro hstep
  induction hstep
  all_goals simp [*]

theorem steps_preserve_eval {e e'} : (e ~>* e') -> eval e = eval e' := by
  intro hsteps
  induction hsteps with
  | refl => simp [*]
  | tail ee2 e2e3 ih =>
    rename_i e2 e3
    rw [ih]
    exact step_preserves_eval e2e3

theorem eval_impl_sound {e n} : (e ~>* .Cst n) -> eval e = n := by
  intros hsteps
  simp [steps_preserve_eval hsteps]

theorem eval_impl_complete {e} : e ~>* (.Cst (eval e)) := by
  induction e with
  -- pre-existing code from the basic task
  | Cst n => constructor
  | Add e1 e2 ih1 ih2 =>
    have left : ∀ e1', (e1 ~>* e1') -> (.Add e1 e2) ~>* (.Add e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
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
  -- proof of conditionals: follows the same structure, mostly...
  | Lt e1 e2 ih1 ih2 =>
    have left : ∀ e1', (e1 ~>* e1') ->  (.Lt e1 e2) ~>* (.Lt e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    have right : ∀ e2', (e2 ~>* e2') -> (.Lt (.Cst (eval e1)) e2) ~>* (.Lt (.Cst (eval e1)) e2') := by
      intros e2' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption

    apply Steps.trans (left (.Cst (eval e1)) ih1)
    apply Steps.tail (right (.Cst (eval e2)) ih2)

    -- but oh! we don't have one constructor to apply, but two! we need to
    -- destruct on cases...
    by_cases cmp : eval e1 < eval e2
    case pos =>
      -- if it's true, then it's straightforward.
      have h := Step.lt_t cmp
      simpa [cmp] using h
    -- otherwise we do a bit of arithmetic work.
    simp
    have cmp' := cmp
    rw [Nat.not_lt_eq] at cmp
    have h := Step.lt_f cmp
    simpa [cmp'] using h
  -- the second conditional is proved in much the same way as the first.
  | Eq e1 e2 ih1 ih2 =>
    have left : ∀ e1', (e1 ~>* e1') ->  (.Eq e1 e2) ~>* (.Eq e1' e2) := by
      intros e1' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    have right : ∀ e2', (e2 ~>* e2') -> (.Eq (.Cst (eval e1)) e2) ~>* (.Eq (.Cst (eval e1)) e2') := by
      intros e2' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption

    apply Steps.trans (left (.Cst (eval e1)) ih1)
    apply Steps.tail (right (.Cst (eval e2)) ih2)
    by_cases cmp : eval e1 = eval e2
    case pos =>
      have h := Step.eq_t cmp
      simpa [cmp] using h
    simp
    have cmp' := cmp
    have h := Step.eq_f cmp
    simpa [cmp'] using h

  -- if-then-else construct. much of the same.
  | Ite c t e ihc iht ihe =>
    have cond : ∀ c', (c ~>* c') -> (.Ite c t e) ~>* (.Ite c' t e) := by
      intros c' hred
      induction hred with
      | refl => constructor
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        constructor
        assumption
    apply Steps.trans (cond (.Cst (eval c)) ihc)

    by_cases cmp : eval c = 0
    simp
    case pos =>
      rw [cmp]; simp
      have els : ∀ e', (e ~>* e') -> (.Ite (.Cst 0) t e) ~>* e' := by
        intros e' hred
        induction hred with
        | refl =>
          apply Steps.tail (Steps.refl)
          constructor
        | tail hsteps hstep ih =>
          apply Steps.tail ih
          assumption
      apply els
      exact ihe

    have thn : ∀ t' n, n ≠ 0 -> (t ~>* t') -> (.Ite (.Cst n) t e) ~>* t' := by
      intros t' n hneq hred
      induction hred with
      | refl =>
        apply Steps.tail (Steps.refl)
        constructor
        assumption
      | tail hsteps hstep ih =>
        apply Steps.tail ih
        assumption

    apply thn
    simpa using cmp
    simp [cmp]
    exact iht
