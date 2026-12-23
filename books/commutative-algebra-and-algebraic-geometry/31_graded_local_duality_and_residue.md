# 第三十一章　分次局部对偶：用 Laurent 留数换成 Ext

上一章在最高局部上同调中留下全负指数的单项式。它们的次数向负无穷延伸，却与普通多项式有逐项对应：只要乘起来时恰好出现每个指数都是负一的单项，就读出一份系数。把这个读数放进有限自由分解，高阶局部上同调就能从一个有限的 Ext 复形反方向计算。本章把次数平移、同调反转以及两个不同方向的复形比较都写清楚。

## 31.1　先把顶次的对偶配对定准

仍令 $S=k[x_1,\ldots,x_d]$ 标准分次，$\mathfrak m=(x_1,\ldots,x_d)$，并记 $E=H^d_{\mathfrak m}(S)$。本章约定平移 $M(s)_t=M_{t+s}$，于是 $S(-d)$ 的生成元在次数 $d$。对于任意分次 $k$ 向量空间 $M$，记
$$
(M^\vee)_t=\operatorname{Hom}_k(M_{-t},k)
$$
并把这些分量直和起来，而不取全空间的未分次对偶。若 $M$ 是 $S$ 模，作用定为 $(s\lambda)(v)=\lambda(sv)$；若 $s$、$\lambda$ 齐次，等式在相应输入次数上求值。

用 (30.3) 定义 $\operatorname{res}:E\to k$：取 $x_1^{-1}\cdots x_d^{-1}$ 的系数。它只在 $E_{-d}$ 上可能非零。配对
$$
(a,\eta)\longmapsto \operatorname{res}(a\eta)
\tag{31.1}
$$
给出分次 $S$ 模同构 $S(-d)\cong E^\vee$。确实，对每个非负指数组 $\boldsymbol\alpha$，$x^{\boldsymbol\alpha}$ 与 $x^{-\boldsymbol\alpha-\boldsymbol 1}$ 正好配对到一，与所有其他全负指数单项式配对到零；每个总次数中只有有限个。这说明各个次数的配对都是完美的。乘法可以从一边移到另一边，因为它们用的是同一个 $S$ 模作用；若某个中间指数越过零，得到零类，并不会在后续乘正指数时重新回到全负区域。次数上，普通多项式的 $a$ 次单项式在 $S(-d)$ 中位于 $a+d$ 次，正好对偶于 $E_{-a-d}$。若忽略平移，映射仍是底层向量空间的对应，却不是此处的分次同构。

## 31.2　用有限自由分解比较两份复形

以 $\underline{\operatorname{Hom}}_S(P,Q)$ 表示包含所有齐次次数的分次 Hom：其 $t$ 次分量由把 $P_j$ 送到 $Q_{j+t}$ 的 $S$ 线性映射组成。相应 Ext 记作 $\underline{\operatorname{Ext}}_S^q(M,Q)$。我们使用 Hilbert syzygy 定理的分次形式：标准分次多项式环上的有限生成分次模有有限分次自由分解。下面的论证只要给定这样的有限分解便成立，不重新证明有限长度的存在。

**定理 31.1（多项式环上的分次局部对偶）。** 若 $M$ 是有限生成分次 $S$ 模，则
$$
\big(H^i_{\mathfrak m}(M)\big)^\vee
\cong \underline{\operatorname{Ext}}_S^{\,d-i}\big(M,S(-d)\big).
\tag{31.2}
$$
这是固定上述留数归一化后关于 $M$ 自然的同构。它不是把所有次数揉作一个未分次对偶，也没有将结论扩张到任意局部环。

**证明。** 取有限分次自由分解 $F_\bullet\to M$。把 (30.2) 对 $S$ 的复形写成 $C^\bullet$；其每一项都是有限个局部化的直和，因而平坦。考察有界双复形 $C^q\otimes F_p$，总次数取 $q-p$（在分解方向的微分乘 $(-1)^q$）。先固定 $q$，用平坦性，沿分解方向取同调只在 $p=0$ 留下 $C^q\otimes M$。因此通过增广映射得到总复形到 $C^\bullet\otimes M$ 的拟同构；理由是可按有限个 $q$ 过滤，逐层比较就是刚才的自由分解，逐层拟同构推出总拟同构。由第三十章，这一边计算 $H^i_{\mathfrak m}(M)$。

另一路走法是将 $C^\bullet$ 投影到只在 $q=d$ 有一项 $E$ 的复形。投影在第 $d$ 项是取顶次上同调的商，故杀掉前一微分，确为链映射；由 (30.3) 它是拟同构。每项 $F_p$ 自由，张量后仍为拟同构；现在按分解次数过滤，同样比较得到总拟同构。因此
$$
H^i_{\mathfrak m}(M)\cong H_{d-i}(E\otimes_S F_\bullet).
\tag{31.3}
$$
只剩一行之后，分解方向的统一符号 $(-1)^d$ 不改变核与像；次数 $d-i$ 则来自 $d-p=i$，不能省略。

逐次数取 $k$ 线性对偶是正合的反变函子，因此把 (31.3) 右侧的同调反转为对偶复形的同次数上同调。对有限分次自由项，有分次伴随
$$
(E\otimes_S F_p)^\vee
\cong\underline{\operatorname{Hom}}_S(F_p,E^\vee)
\cong\underline{\operatorname{Hom}}_S(F_p,S(-d)).
$$
具体把一个线性读数 $\lambda$ 送到 $f\mapsto(\eta\mapsto\lambda(\eta\otimes f))$，与 $S$ 作用及分次相容；反向将配对接回张量积即可。故最终得到右端 Ext。分解的比较映射在链同伦意义下唯一，这些构造与比较映射相容，给出自然性。$\square$

这个证明的核心并非一个先验的留数定理：先用 Laurent 单项式确定顶次对偶，再把有限自由分解移过这份配对。更一般的局部环还涉及典范模、完备性与注入包；可对照 [Jeffries 的 Local Cohomology 讲义第 4 章](https://jack-jeffries.github.io/UM/LCnotes.pdf#page=76)，本章只用多项式环上的分次形式。

## 31.3　超曲面方程的次数如何进入对偶

设 $g\in S$ 为次数 $m\ge1$ 的非零齐次多项式，$M=S/(g)$。分解 $0\to S(-m)\xrightarrow{g}S\to M\to0$ 在施加 $\underline{\operatorname{Hom}}_S(-,S(-d))$ 后给
$$
S(-d)\xrightarrow{g} S(m-d).
$$
因为 $g$ 非零且 $S$ 是整域，核为零，余核为 $M(m-d)$，没有更高项。因此只有 $H^{d-1}_{\mathfrak m}(M)$ 可能非零，且其分次对偶为 $M(m-d)$。若 $g=x_1^m$，这也可以直接检查：所有倒置 $x_1$ 的 Čech 项均为零，余下只对 $x_2,\ldots,x_d$ 取 Čech，系数是 $k[x_1]/(x_1^m)$。于是非零类可写为
$$
x_1^j x_2^{-a_2}\cdots x_d^{-a_d},
\qquad 0\le j<m,\quad a_i\ge1.
$$
若 $d=1$，没有剩余的负指数，此式只剩 $x_1^j$，非零次数是 $H^0$；这符合模已被 $\mathfrak m$ 的某次幂杀掉。$d\ge2$ 时，$j-\sum_{i=2}^d a_i$ 可以很负，但对偶仍由有限生成的 $M(m-d)$ 记录。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 求 $E_{-d-r}$ 的维数，其中 $r\ge0$。在 $d=3,r=2$ 时，说明哪一个 Laurent 基元与多项式 $x_1x_2$ 配对为一，并写清它们在 $E$ 与 $S(-3)$ 中的次数。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 对 $S=k[x,y]$、$M=S/(x^3)$，用 Ext 和直接 Čech 计算分别核对 $H^1_{\mathfrak m}(M)_0$ 的维数。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 对 $M=k[x,y]/(x^2,y^3)$，求各次局部上同调及 $\underline{\operatorname{Ext}}^2_S(M,S(-2))$。用某个单项式系数给出对应的完美分次配对。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 对 $S=k[x,y]$ 及 $M=(x,y)$，从 $0\to M\to S\to k\to0$ 的 Ext 长正合列求各次 $\underline{\operatorname{Ext}}^q_S(M,S(-2))$，并与练习 30.4 的局部上同调比较。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 对节点状商 $M=k[x,y]/(xy)$，分别用超曲面 Ext 公式和增广 Čech 验证 $\big(H^1_{\mathfrak m}(M)\big)^\vee\cong M$。从 Čech 侧找出一条零次基元，并追踪 $x$、$y$ 如何把各自的一条负一次基元送到它。

</div>
