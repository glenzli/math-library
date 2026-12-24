# 第十七章　从正的微小整数证明无理性

一个小数算得再长，也不能因此证明它不会循环。相反，整数有一个可以利用的限制：只要不等于零，绝对值就至少为一。本章把这个限制变成两个证明。一是用阶乘消去指数级数前若干项的分母，再估计剩下的尾；二是构造一个很小的正积分，却让它的值等于若干整系数端点值之和。后一方法说明，定积分不仅能算出常数，还能通过端点的算术结构证明常数不可能是有理数。

## 17.1 有理数的非零线性形式有一道下界

若 $\alpha=p/q$，其中 $p,q\in\mathbb Z,\ q>0$，则对任意整数 $A,B$，
$$
 q(A\alpha-B)=Ap-Bq\in\mathbb Z.
$$
因此 $A\alpha-B\ne0$ 时，$|A\alpha-B|\ge1/q$。反过来，只要能找到整数列 $A_n,B_n$，使 $0<|A_n\alpha-B_n|\to0$，就证明了 $\alpha$ 无理。这个条件和仅仅有 $B_n/A_n\to\alpha$ 不同：逼近误差还必须在乘回分母以后变小。例如 $\lfloor n\alpha\rfloor/n\to\alpha$ 对有理数也成立，且只保证未缩放误差不超过 $1/n$。

## 17.2 指数级数留下一个不能是整数的尾

**定理。** $e$ 是无理数。

**证明。** 由指数的幂级数 $e=\sum_{k\ge0}1/k!$。对 $n\ge1$ 写
$$
 B_n=\sum_{k=0}^n\frac{n!}{k!}\in\mathbb Z,\qquad
 R_n=n!e-B_n=\sum_{h\ge1}\frac1{(n+1)(n+2)\cdots(n+h)}.
$$
第一项为 $1/(n+1)$，后面还有正项，故 $R_n>1/(n+1)$。每个分母的因子都至少为 $n+1$，从 $h=2$ 起第一项之后的某因子严格更大，所以
$$
 \frac1{n+1}<R_n<\sum_{h\ge1}\frac1{(n+1)^h}=\frac1n .
$$
用上一节判据，取 $A_n=n!$ 即得。等价地，若 $e=p/q$，就取 $n\ge q$，此时 $q\mid n!$，导致 $R_n$ 是严格位于 $0$ 与 $1$ 之间的整数。

整数性和误差估计做的是两件事：阶乘并不是让 $e$ 自己变小，而是保证所有已截取项恰好成为整数。余量的正号也不可省略；若截断后尾恒为零，便不会给出矛盾。

## 17.3 从正积分把无理性推到 $\pi^2$

**定理（Niven 型端点论证）。** $\pi^2$ 是无理数，因而 $\pi$ 也是无理数。

**证明。** 反设 $\pi^2=a/b$，其中 $a,b$ 是正整数。对 $n\ge1$ 定义多项式
$$
 f_n(x)=\frac{b^n}{n!}x^n(\pi-x)^n .
$$
先只检查它在 $0,\pi$ 处的**偶阶**导数。展开得
$$
 f_n(x)=\frac{b^n}{n!}\sum_{h=0}^{n}
                 (-1)^h\binom nh\pi^{n-h}x^{n+h}.
$$
在 $0$ 处，导数若不为零，阶数恰为 $m=n+h$。若 $m$ 偶，则 $n-h=m-2h$ 亦偶；令 $j=(n-h)/2$，有 $b^n\pi^{n-h}=b^{n-j}a^j\in\mathbb Z$，因为 $0\le j\le n$。又因 $m\ge n$，$m!/n!\in\mathbb Z$。所以 $f_n^{(m)}(0)$ 在每个偶阶 $m$ 都为整数（没有对应项时是零）。对称关系 $f_n(\pi-x)=f_n(x)$ 把这个结论送到 $x=\pi$。

取截断的交错和
$$
 F_n(x)=\sum_{j=0}^n(-1)^j f_n^{(2j)}(x).
$$
因为 $\deg f_n=2n$，相邻偶阶导数抵消，$F_n''+F_n=f_n$。于是
$$
 \begin{aligned}
 I_n
 &=\int_0^\pi f_n(x)\sin x\,dx\\
 &=\bigl[F_n'(x)\sin x-F_n(x)\cos x\bigr]_{0}^{\pi}
   =F_n(\pi)+F_n(0).
 \end{aligned}
$$
到此右端是整数，注意 $F_n'$ 的端点值根本未被使用，因为它所乘的正弦在两端为零。另一方面，$0<x<\pi$ 时 $f_n(x)\sin x>0$，而 $x(\pi-x)\le\pi^2/4$，故
$$
 0<I_n\le \frac{(a/4)^n}{n!}\int_0^\pi\sin x\,dx
       =\frac{2(a/4)^n}{n!}\longrightarrow0.
$$
最后的极限由相邻项之比 $a/[4(n+1)]\to0$ 得到，和 $I_n$ 是正整数矛盾。若 $\pi$ 有理，则其平方必有理，因此 $\pi$ 也无理。

[Niven 关于 $\pi$ 的原文](https://www.colorado.edu/amath/sites/default/files/attached-files/niven_pi_irrational_bams_1947.pdf)引入了这一短积分论证。这里把整性精确限制到边界公式实际读取的偶阶导数，因而可以直接假设 $\pi^2$ 有理，而不必假设 $\pi$ 有理。

## 习题

<div data-mb-exercise="ch17-ex01">

设 $S_n=\sum_{k=0}^n1/k!$。将本章的尾项估计转成 $e-S_n$ 的两个显式界，说明它们给出的主量级为何是 $1/(n+1)!$。

</div>

<div data-mb-exercise="ch17-ex02">

证明对每个整数 $p$ 和 $q\ge2$，有 $|e-p/q|>1/[q!(q+1)]$。解释为什么证法里需区别整数部分与小数部分。

</div>

<div data-mb-exercise="ch17-ex03">

仍在 $\pi^2=a/b$ 的反设下，对 $n=1,2$ 逐项算出 $F_n(0)$ 以及 $I_n$ 的端点表达式。指出即使 $f_n'(0)$ 或某个更高奇阶导数不能断言为整数，论证也不受影响。

</div>

<div data-mb-exercise="ch17-ex04">

对任意多项式 $P$，写出一个满足 $F''+F=P$ 的多项式，并证明这个多项式唯一。用公式算 $\int_0^\pi x^2\sin x\,dx$。

</div>

<div data-mb-exercise="ch17-ex05">

证明对每个非零整数 $m$，$e^{1/m}$ 无理。解释为什么仅知道 $e$ 无理，并不能用同一种推理推出 $e^{s}$ 对所有非零整数 $s$ 无理。

</div>

[查看本章题解](SOLUTIONS.md#第十七章)
