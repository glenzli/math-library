# 第九章　存在消去：临时见证与可计算数据

知道一只架子上至少有一本蓝皮书，可以证明“这里至少有一本书”。不必先问那本书在第几格，也不必猜所有蓝皮书是不是同一本。但若任务换成“给一个能直接打开那一格的编号”，仅有存在性结论便不是同一份交付。在形式化里，区别不仅在措辞：把一个存在命题作为证明目标，与把带有一个具体见证的数据作为程序输出，接到的是两种不同的类型。

## 9.1 取一个临时见证，最后只交出原目标

设 $A$ 是类型，$P$ 是 $A$ 上的命题族。沿用[第二章](02_propositions_and_quantifiers.md)，存在命题 $\exists x:A,\ P(x)$ 的引入需要给定 $a:A$ 和 $p:P(a)$。反过来，要使用存在证明 $h$ 来证明一个命题 $R$，可以开一个临时子论证，在其中设 $x:A$ 且 $p:P(x)$，再证明同一个 $R$。

**规则 9.1（存在消去）。** 在共同假设下，若有
$$
h:\exists x:A,\ P(x),\qquad
k:\forall x:A,\ P(x)\to R,
$$
其中 $R$ 是不含这个临时 $x$ 的命题，就可构造 $R$ 的证明。输入若明确由见证 $a$ 与证明 $p$ 引入，得到的证明便是 $k(a)(p)$。

这个条件不禁止在子论证中使用 $x$，也不禁止在结论里再次绑定变量。它禁止把一个只在子论证中命名的对象当成外层已有的固定对象。比如若能在该子论证中由 $P(x)$ 得 $Q(f(x))$，可先以 $f(x)$ 为见证得到 $\exists y,\ Q(y)$；这个整个存在命题不再含自由的 $x$，因此可交出。

**命题 9.2（映射见证）。** 给定 $f:A\to B$ 和 $\forall x:A,\ P(x)\to Q(f(x))$，可从 $\exists x:A,\ P(x)$ 推出 $\exists y:B,\ Q(y)$。

**证明。** 用规则 9.1，临时取一对 $x,p$，其中 $p:P(x)$。由已知得 $Q(f(x))$，用 $f(x)$ 引入右边的存在命题。对任意临时见证都能交出相同类型的结论，故存在消去完成。$\square$

以下 Lean 片段把这个子论证写成函数。`Exists.elim` 的第二个参数关起临时变量，`Exists.intro` 在目标里重新绑定见证。

```lean
universe u v

theorem existence_map {α : Type u} {β : Type v}
    {P : α → Prop} {Q : β → Prop}
    (f : α → β) (step : ∀ x, P x → Q (f x)) (h : ∃ x, P x) :
    ∃ y, Q y :=
  Exists.elim h (fun x hx => Exists.intro (f x) (step x hx))
```

## 9.2 检查一个见证要同时满足几项条件

**例 9.3（两个见证未必是同一个）。** 从 $\exists x,\ P(x)\land Q(x)$ 可以推出 $(\exists x,\ P(x))\land(\exists y,\ Q(y))$。在临时见证 $x$ 上取出合取的两项，分别重新引入两个存在命题即可。但反过来不成立，即使对象只有 $0,1$ 两个：令 $P(x)$ 表示 $x=0$，$Q(x)$ 表示 $x=1$。左右两个存在都可证明，却没有对象同时满足二者。

类似地，$\forall x:A,\ \exists y:B,\ R(x,y)$ 的每次实例都允许依照 $x$ 改变见证；$\exists y:B,\ \forall x:A,\ R(x,y)$ 则要求一开始就给出统一的 $y$。若要写一个对固定 $x$ 选出 $y$ 的程序，还得说明这个选择怎样得到，不能把量词交换当成实现。

## 9.3 证明存在与提供数据是两种接口

在 Lean 中，`∃ x, P x` 的类型属于 `Prop`。即使其引入项含一个见证，一般的 `Exists` 消去也只能消去到命题；不能直接对存在证明进行模式匹配，并把临时见证照搬为一个 `Nat` 类型的函数输出。下面是故意不能通过的尝试：

```text
def pick_data (h : ∃ n : Nat, n = 1) : Nat :=
  match h with
  | ⟨n, _⟩ => n
```

在 Lean 4.35.0 对这一段单独检查时，核心诊断是 `Exists.casesOn` 只能消去到 `Prop`。这不等于说这个特定的题目无解：由题面我们本来就能直接返回 `1` 并证明合法。被禁止的是用这个模式匹配来定义一个一般的数据提取过程。

若接口需要同时交付对象及其性质，可写 `{x : A // P x}`，即一个 **Subtype**。它是数据类型：一项包含值 `val`，另一项证明该值满足 `property`。若第二个分量本身也需要是可计算数据，则可用依赖和类型，而不必把它压成命题。

```lean
def succ_witness (n : Nat) : {m : Nat // m = n + 1} :=
  ⟨n + 1, rfl⟩

theorem succ_witness_exists (n : Nat) : ∃ m : Nat, m = n + 1 :=
  ⟨(succ_witness n).val, (succ_witness n).property⟩

#eval (succ_witness 5).val
```

这个计算返回 `6`。因此可从数据忘掉选法，得到命题；反方向却不能只靠同一个存在消去规则。若调用经典选择，可以另行指定一个非计算性的见证，下一章比较这种接口与可执行的选择。

## 习题

<div data-mb-exercise="ch09-ex01">

**练习 9.1（使用临时见证，但不把它带出来）。** 用 $A=\mathbb N$，$P(x)$ 为 $2<x<4$，$f(x)=x+1$，$Q(y)$ 为 $3<y<5$。先构造 $\exists x,\ P(x)$，再逐步写出命题 9.2 的使用；指出子论证的自由变量和最终的已绑定变量。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2（两个存在性假设合不到一起）。** 证明从 $\exists x,\ P(x)\land Q(x)$ 可以推出两个分开的存在，并在两元素类型上给一个明确反例，说明从两个分开的存在不能反向推出同一个见证。再加条件 $\forall x,\ P(x)\to Q(x)$，说明哪些假设已经足够推出共同见证。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3（外层结论不看见证）。** 若 $R$ 是不含该临时见证的命题，证明 $\bigl((\exists x:A,\ P(x))\to R\bigr)\leftrightarrow\bigl(\forall x:A,\ P(x)\to R\bigr)$。$A$ 为空时两个方向是否仍成立？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4（把见证作为数据交付）。** 给每个自然数 $n$ 构造一个属于 $\mathrm{Subtype}(m\mapsto m=n+2)$ 的项，写出其值和性质分量，并由它推出存在命题。说明为什么只改变表达式的输出类型，不能用一般的存在消去从后一个命题重新实现前一个程序。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5（两层临时见证与条件保留）。** 已知 $\exists a:A,\ P(a)$，以及 $\forall a:A,\ P(a)\to\exists b:B,\ R(a,b)$。证明 $\exists a:A,\ \exists b:B,\ P(a)\land R(a,b)$。再令 $A=B=\{0,1\}$，给一个例子说明同样的假设不足以得到 $\exists b:B,\ \forall a:A,\ P(a)\to R(a,b)$。

</div>

[查看本章题解](SOLUTIONS.md#第九章)
