# 第十章　可以判定、可以分情况，不是一回事

拿到一个自然数，的确可以比较它与 $4$ 的大小，然后用不同的代码路径处理结果。若拿到的不是具体比较，而是任意命题 $P$，一句「它要么成立，要么不成立」最多是在说明有两种逻辑分支。它是否提供了真正可执行的分支选择，要看假设里给的是判定数据，还是只接受经典的存在与推理原则。把两者分清，既能写正确的证明，也能知道检查器到底检查了什么。

## 10.1 判定数据怎样让证明和程序共享一条分支

对一个命题 $P$，Lean 的 `Decidable P` 是一个数据类型，有两种构造方式：`isTrue p` 给出 $p:P$，`isFalse n` 给出 $n:\neg P$。它与第八章的析取命题 $P\lor\neg P$ 不是同一个类型。前者的两种构造可用于选择数据输出；后者在共同目标为命题时允许析取消去。给定 `Decidable P` 后，能得到 $P\lor\neg P$，但不能用普通的析取消去将论证倒过来，直接构造 `Decidable P`。

**命题 10.1（对可判定命题去掉双重否定）。** 给定 $P$ 的判定数据及 $h:\neg\neg P$，可以得到 $P$。

**证明。** 判定若给 $p:P$，直接用它。若给 $n:\neg P$，则 $h(n)$ 产生矛盾，从矛盾消去可得 $P$。这两条分支只用已经提供的判定数据，没有要求所有命题都可判定。$\square$

```lean
def mark (P : Prop) [Decidable P] : Bool :=
  if P then true else false

theorem dne_from_decidable {P : Prop} [d : Decidable P] (nn : ¬¬P) : P :=
  match d with
  | isTrue p => p
  | isFalse np => False.elim (nn np)

#eval mark (3 < 4)
#eval mark (4 < 3)
```

这里两个标准自然数比较分别算出 `true` 和 `false`，因为它们的判定数据会由具体比较构造。一个抽象的 `[Decidable P]` 是一个输入接口，并不自行承诺获得它的方法总是可计算的。

## 10.2 经典原理的两个等价入口

记 $\mathrm{EM}$ 为对所有命题的排中律 $\forall P,\ P\lor\neg P$，$\mathrm{DNE}$ 为全称的双重否定消去 $\forall P,\ \neg\neg P\to P$。

**命题 10.2（两个推理原则互相导出）。** 在第八章的构造逻辑规则之上，$\mathrm{EM}$ 与 $\mathrm{DNE}$ 互相推出。

**证明。** 若给定 $\mathrm{EM}$，对 $P\lor\neg P$ 分支，沿命题 10.1 的同样论证即可；这里共同的目标是命题，所以普通析取消去已经够用。反向先不用任何经典假设证明 $\neg\neg(P\lor\neg P)$：若 $d$ 反驳该析取，那么对任意 $p:P$，把 $p$ 左引入析取后交给 $d$ 就得矛盾，所以已经得到 $\neg P$。但这又可右引入同一析取，再应用 $d$，再次得到矛盾。因此 $d$ 不可能，双重否定得证。若有 $\mathrm{DNE}$，应用在整个 $P\lor\neg P$ 上，才能得出排中律。$\square$

```lean
theorem excluded_middle_from_dne
    (dne : ∀ P : Prop, ¬¬P → P) (P : Prop) : P ∨ ¬P :=
  dne _ (fun deny => deny (Or.inr (fun hp => deny (Or.inl hp))))

theorem classical_double_negation (P : Prop) (h : ¬¬P) : P :=
  Classical.byContradiction h

#print axioms dne_from_decidable
#print axioms excluded_middle_from_dne
#print axioms classical_double_negation
```

在 Lean 4.35.0，这两个以输入条件为前提的定理未依赖任何额外公理；`classical_double_negation` 的输出则列出 `propext`、`Classical.choice`、`Quot.sound`。这里的「未依赖公理」不等于「从无前提证明了经典原理」：`excluded_middle_from_dne` 的第一参数明确给了 $\mathrm{DNE}$。反过来，某种 Lean 实现列出多个基础前提，也不是对每个逻辑结论最小公理集合的定理；它只报告这份证明项的实际依赖。

上一章的存在接口也有类似区别。下面的经典选择确实给回一个满足性质的值，但不提供可执行的见证搜索；所以值级声明标记为 `noncomputable`。

```lean
universe u

noncomputable def classical_witness {α : Type u}
    (P : α → Prop) (h : ∃ x, P x) : α :=
  Classical.choose h

theorem classical_witness_ok {α : Type u}
    (P : α → Prop) (h : ∃ x, P x) :
    P (classical_witness P h) :=
  Classical.choose_spec h

#print axioms classical_witness_ok
```

## 10.3 用两个信息状态看出构造规则的界线

只说「没有写出构造证明」，还不足以判定构造规则做不到什么。可以给出一个小语义模型，检查这些规则在其中都保真，而目标命题在其中不成立。

**定义 10.3（有限 Kripke 框架的命题读法）。** 用偏序 $w\le v$ 表示信息状态 $v$ 至少保留了 $w$ 已知的证据。原子命题一旦在 $w$ 被迫真，就在每个 $v\ge w$ 被迫真。记 $w\Vdash P$ 为状态 $w$ 迫真 $P$；$\bot$ 不在任何状态被迫真。合取要求两项都在当前状态迫真，析取要求至少一项在当前状态迫真。蕴含 $w\Vdash P\to Q$ 则要求每个 $v\ge w$，若 $v\Vdash P$，就有 $v\Vdash Q$。所以 $w\Vdash\neg P$ 等价于没有 $v\ge w$ 迫真 $P$。

这一读法与这里的构造命题规则相容。由结构归纳，各种复合命题也保持迫真性随信息增加不丢失。比如作蕴含引入时，在任一更强状态里，其余已迫真的假设仍成立；将蕴含前件作为临时假设即可验证后件。作析取消去时，当前至少有一项迫真，用已经对该项做完的分支即可；矛盾消去因为没有状态迫真 $\bot$，不可能产生一个反例。合取的两种规则和蕴含消去直接按定义验证，因此从这些规则给出的证明在每个这种模型中都保真。

**例 10.4（根上尚未判定）。** 两个状态 $w_0<w_1$，原子命题 $p$ 只在 $w_1$ 迫真。根 $w_0$ 不迫真 $p$，也不迫真 $\neg p$，因为更强的 $w_1$ 已迫真 $p$。所以根不迫真 $p\lor\neg p$。但两个状态都不迫真 $\neg p$，因而根迫真 $\neg\neg p$。这说明仅用前述构造命题规则，既不能普遍得到排中律，也不能普遍消去双重否定。

「$w_0$ 不迫真 $p$」并不是「$w_0$ 迫真 $\neg p$」。前者是当前没有所需证据，后者还要排除任何允许的后续状态拿到证据。正是这一点，让两个状态的模型和普通的二值真值表有了区别。

## 习题

<div data-mb-exercise="ch10-ex01">

**练习 10.1（把判定器的两个结果说完整）。** 给定 $P$ 的判定数据，说明怎样得到 $P\lor\neg P$，再构造 $(P\to Q)\to(\neg Q\to\neg P)$ 的证明，并判断第二个构造实际上是否需要这个判定器。以 $P=(4<3)$ 时的 `mark P` 为例，说明哪个部分得到布尔数据。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2（无需经典公理的一条 De Morgan 律）。** 证明 $\neg(P\lor Q)\leftrightarrow(\neg P\land\neg Q)$。分别指出一个方向如何构造否定，另一个方向如何选共同的分支目标。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3（两个状态的复查）。** 在例 10.4 的两个状态分别确定 $p,\neg p,\neg\neg p,\neg\neg p\to p$ 是否迫真，并说明判断蕴含时为什么不能只检查当前状态中的前件。但若把原子 $p$ 改为两个状态都不迫真，根上的 $p\lor\neg p$ 状态如何改变？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4（另一条 De Morgan 律为什么有障碍）。** 取一个根和两个互不可比的叶，根以下无其他状态。一个叶只迫真 $p$，另一个叶只迫真 $q$，根不迫真二者。检查 $w_0\Vdash\neg(p\land q)$ 是否成立，以及 $w_0\Vdash\neg p\lor\neg q$ 是否成立，说明这否定的是哪一个方向的普遍构造规则。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5（双重否定可以保留，不一定要消去）。** 不用排中律证明 $(\neg\neg P\land\neg\neg Q)\to\neg\neg(P\land Q)$，写出所用的临时假设。说明为什么由这个结果不能用同一条构造规则再得到 $P\land Q$。

</div>

[查看本章题解](SOLUTIONS.md#第十章)
