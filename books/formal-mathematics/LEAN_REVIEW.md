# 形式化校核记录

## 可复验材料

2026-12-20，使用本机 Lean 4.35.0 执行第一章的 [完整 Lean 源码](examples/TwoPow.lean)，与第一章代码块的文字一致。复验命令在该卷目录下运行。

```sh
lean examples/TwoPow.lean
```

实测退出码为 0，输出如下。

```text
two_pow_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n
'two_pow_ge_succ' depends on axioms: [propext, Quot.sound]
```

该文件使用 Lean 自带的声明，源码无占位证明。输出未列出 `sorryAx`。依赖中的命题外延性和商类型原则是这份证明项所使用的 Lean 公理。

## 命题语义与数学范围

- 《数学分析》第一章二分区间的编号从正整数 $n$ 开始，折半次数是 $k=n-1$。
- 将 $k$ 解释为 `Nat`，域恰是非负整数。自然数运算和嵌入整数后使用的加法、幂与序相容，因此声明对应 $k+1\le 2^k$。
- 通过人工换元将此结论接回 $2^{n-1}\ge n$。当前 Lean 文件只检查自然数不等式。区间递推、实数嵌入和倒数比较的纸笔论证见第一章 1.5。
- 复核等号情形 $k=0,1$，以及 $k\ge2$ 的严格性。初始区间长度为 4 的例题两种误差上界分别给出最小编号 21 与 6。

有关 Lean 的表达式、策略与证明项的官方解释见 [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)。

## 第二章可复验材料

[LogicBasics.lean](examples/LogicBasics.lean) 全部代码与第二章原样引用的代码块一致。使用 Lean 4.35.0 实测运行。

```sh
lean examples/LogicBasics.lean
```

退出码为 0，核查输出如下。

```text
and_swap (P Q : Prop) : P ∧ Q → Q ∧ P
all_to_one (P : Nat → Prop) (h : ∀ (n : Nat), P n) : P 0
has_successor_witness (n : Nat) : ∃ m, m = n + 1
'and_swap' does not depend on any axioms
'all_to_one' does not depend on any axioms
'has_successor_witness' does not depend on any axioms
```

语义复核包括三个具体命题：合取交换，全称命题在零处的实例，以及每个自然数都有后继作为存在见证。第三条中 $\forall n$ 在 $\exists m$ 之前，允许见证依赖 $n$。反过来的量词命题在纸笔上有反例（取 $n=0,1$）；这项反例并未包含于 Lean 文件的三条声明中。
