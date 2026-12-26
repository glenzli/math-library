# 习题解答

## 第一章

[返回本章习题](01_simple_roots_and_coprime_factorizations.md#习题)

<div data-mb-solution="answer-hensel-01-two-roots" data-mb-for="hensel-01-two-roots">

**1.1。** 对 $3$，有 $f(3)/7=1$，$f'(3)\equiv6\bmod7$，线性方程 $1+6c\equiv0\bmod7$ 给 $c\equiv1$，故根是 $10\bmod49$。对 $4$，有 $f(4)/7=2$，$f'(4)\equiv1\bmod7$，所以 $c\equiv-2\equiv5$，得 $4+7\cdot5=39\bmod49$。分别平方，$10^2-2=98$，$39^2-2=1519=31\cdot49$。任何模 $49$ 的根都降到模 $7$ 的根，域上二次多项式已有两个不同根，故无第三种余数。每个模 $7$ 根的下一层修正唯一，故模 $49$ 也无第三根。

</div>

<div data-mb-solution="answer-hensel-01-nonunit-derivative" data-mb-for="hensel-01-nonunit-derivative">

**1.2。** $f'(1)=2$，故 $r=1$，而 $f(1)=-16$ 的赋值是 $4>2r$。计算
$$
g(T)=\frac{(1+2T)^2-17}{4}=T^2+T-4.
$$
其单根从 $b\equiv0\bmod2$ 起步。模 $4$ 下，$b$ 的候选 $0,2$ 分别给 $g(b)\equiv0,2$，故 $b\equiv0\bmod4$。模 $8$ 的候选为 $0,4$，$g(0)\equiv4$、$g(4)=16\equiv0$，故 $b\equiv4\bmod8$。于是 $x=1+2b\equiv9\bmod16$。

若只解模 $16$ 的同余式，余数 $1$ 也满足题中的模 $4$ 条件。但 $x\equiv1\bmod16$ 时必有 $x^2\equiv1\bmod32$，所以这个余数无法提升到模 $32$ 的根。

</div>

<div data-mb-solution="answer-hensel-01-incomplete-example" data-mb-for="hensel-01-incomplete-example">

**1.3。** 若 $x=A/B\in\mathbb Q$ 且 $x^2=2$，取既约整数 $A,B$，则 $A^2=2B^2$。$A$ 为偶数，代入给 $B$ 也为偶数，矛盾。因此连 $\mathbb Q$ 都没有根，$R$ 自然也没有。$3$ 模 $7$ 是单根，因为 $f(3)\equiv0$ 而 $f'(3)\equiv6\ne0$。每层的修正仍可在这个离散赋值环中做出，得到兼容余类。但如果 $R$ 完备，这些余类会实现为 $R$ 中的根，与已经证明的不存在矛盾。所以这里缺少的是完备性。

</div>

<div data-mb-solution="answer-hensel-01-cubic-factor" data-mb-for="hensel-01-cubic-factor">

**1.4。** 直接展开 $(T-2)(T^2+2T+2)$，得 $T^3-2T-4\equiv T^3+T+2\bmod3$，确为 $\bar F$。代 $T=2$ 到二次因子，值为 $10\equiv1\bmod3$，故互素。为求一次因子的根，将 $2$ 改成 $2+3c$。$F(2)/3=5$，$F'(2)=13$，所以 $5+13c\equiv0\bmod3$ 给 $c\equiv1$。模 $9$ 的分解由此为
$$
(T-5)(T^2+5T+8).
$$
相乘得到 $T^3-17T-40\equiv T^3+T+5\bmod9$。该因子对模 $3$ 符合指定次序，定理 1.4 的逐阶唯一性保证模 $9$ 的这个答案就是两因子的相应余数。

</div>

<div data-mb-solution="answer-hensel-01-noncoprime-boundary" data-mb-for="hensel-01-noncoprime-boundary">

**1.5。** 若 $T^2-3$ 有首一一次因子，则有 $a\in\mathbb Z_3$ 满足 $a^2=3$。赋值给 $2v(a)=1$，但 $v(a)$ 是整数，所以不可能。$T^2-9=(T-3)(T+3)$，交换两个因子的次序后仍为同一乘积；因为 $3\ne-3$ 在 $\mathbb Z_3$ 中成立，故这是两个不同的有序因子对。两对都模 $3$ 降为 $(T,T)$，但这个因子对不互素，所以定理 1.4 的线性同构论证不适用，无法从中得到存在性或唯一性。

</div>
