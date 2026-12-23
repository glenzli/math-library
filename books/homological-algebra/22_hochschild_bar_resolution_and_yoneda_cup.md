# 第二十二章　Hochschild 上同调：双模分解与杯积

在矩阵代数里，每个导子都可以写成与一张固定矩阵取交换子。但在多项式代数里，普通的求导不是从交换子来的。这两句话都关乎乘法，却不能只从代数的左模读出：对左模来说，代数本身已经是自由的，正次自扩张全部消失。若同时保留左乘和右乘，问题就不同了。本章先把两种乘法放在一个环里，再造出一条能直接计算的自由分解。最后回到第二十一章：在这条特殊分解上，拼接扩张正好是在参数表中间切一刀。

## 22.1　把左右作用合成一个环

固定一个域 $k$，令 $A$ 为含单位的结合 $k$-代数，不要求交换。以下所说的 $A$-双模 $M$，左右作用都是 $k$-线性的，且两侧标量作用相同。把第二因子的乘法反过来，定义包络代数
$$
A^e=A\otimes_k A^{\mathrm{op}},\qquad
(a\otimes b^{\mathrm{op}})(c\otimes d^{\mathrm{op}})
=ac\otimes (db)^{\mathrm{op}}.
$$
对任意双模，令 $(a\otimes b^{\mathrm{op}})m=amb$。两次作用的右端依次乘 $d,b$，所以包络代数的乘法正需要反序。反过来，分别限制到 $A\otimes1$ 和 $1\otimes A^{\mathrm{op}}$ 就还原双模，而且双模映射恰是 $A^e$-线性映射。由此可以定义
$$
\operatorname{HH}^q(A,M)=\operatorname{Ext}_{A^e}^q(A,M),
$$
其中来源 $A$ 自身用通常的左右乘法。这与只在左 $A$-模中求 $\operatorname{Ext}_A^q(A,M)$ 不是一回事。

对 $q\ge0$，取 $B_q=A^{\otimes_k(q+2)}$，把纯张量写成 $(a_0|\cdots|a_{q+1})$。$A^e$ 只作用在两个外端，右端从右乘。增广 $\varepsilon:B_0\to A$ 是乘法。对 $q\ge1$，合并相邻因子定义
$$
d_q(a_0|\cdots|a_{q+1})
=\sum_{i=0}^{q}(-1)^i
 (a_0|\cdots|a_i a_{i+1}|\cdots|a_{q+1}).
\tag{22.1}
$$

**定理 22.1（双模 bar 分解）。** $(B_\bullet,d,\varepsilon)$ 是 $A$ 的自由 $A^e$-分解。

**证明。** $A^e\otimes_k A^{\otimes_k q}\to B_q$ 把 $(a\otimes b^{\mathrm{op}})\otimes(c_1|\cdots|c_q)$ 送到 $(a|c_1|\cdots|c_q|b)$，是 $A^e$-线性同构。中间张量幂是域上的向量空间，可取一组基，故各项自由；式 (22.1) 和增广均与外端作用交换。设 $\partial_i$ 表示第 $i$ 次相邻合并，对 $i<j$ 有 $\partial_i\partial_j=\partial_{j-1}\partial_i$，右边先合并原来的第 $i$ 对，因少了一项而把后一次合并的指标减一。两次合并重叠时，这个等式就是结合律。因此相同合并结果在 $d_{q-1}d_q$ 内分别带符号 $(-1)^{i+j}$ 与 $(-1)^{i+j-1}$，两两抵消；$\varepsilon d_1=0$ 也是结合律。

令 $s_{-1}(a)=(1|a)$，并令 $s_q(a_0|\cdots|a_{q+1})=(1|a_0|\cdots|a_{q+1})$。先加一项再合并第零对，得原张量；其余合并是先做原有合并再加一项，符号相反。于是 $\varepsilon s_{-1}=\mathrm{id}_A$ 且 $d_{q+1}s_q+s_{q-1}d_q=\mathrm{id}_{B_q}$，这里 $q=0$ 时 $d_0$ 解释为 $\varepsilon$。这些收缩是 $k$-线性的，不必是 $A^e$-线性的：对判定核和像是否相等，忘掉外端作用后作这个等式已足够。由正合性得自由分解。

## 22.2　导子是哪一个核，交换子是哪一个像

任给 $A^e$-线性映射 $B_q\to M$，在两个外端都取 $1$，得到一个 $k$-多线性映射 $f$；反向扩张是在外端乘回去。因此计算 Ext 所用的上链群及微分为
$$
C^q(A,M)=\operatorname{Hom}_k(A^{\otimes_k q},M),
$$
$$
\begin{aligned}
(\delta f)(a_1,\ldots,a_{q+1})
={}&a_1 f(a_2,\ldots,a_{q+1})\\
 &+\sum_{i=1}^{q}(-1)^i
 f(a_1,\ldots,a_i a_{i+1},\ldots,a_{q+1})\\
 &+(-1)^{q+1} f(a_1,\ldots,a_q)a_{q+1}.
\end{aligned}
\tag{22.2}
$$
零次直接读作 $\delta m(a)=am-ma$。因而 $\operatorname{HH}^0(A,A)=Z(A)$。一次的条件 $\delta D=0$ 恰是 $D(ab)=aD(b)+D(a)b$，零次边界是内导子 $a\mapsto am-ma$，所以 $\operatorname{HH}^1(A,A)$ 是导子模内导子。

例如令 $A=k[t]$，任给 $u\in A$，$D_u(f)=u\, df/dt$ 是导子；由 Leibniz 公式逐次算出 $D(t^j)=jt^{j-1}D(t)$，所以没有别的导子。由于 $A$ 交换，内导子为零。这里即使特征为正，$D(t^j)$ 在某些指数上为零，$D(t)$ 仍可任意指定。

## 22.3　杯积为什么就是扩张拼接

系数取 $A$。对 $f\in C^p(A,A)$、$g\in C^q(A,A)$，定义
$$
(f\smile g)(a_1,\ldots,a_{p+q})
=f(a_1,\ldots,a_p)\,g(a_{p+1},\ldots,a_{p+q}).
\tag{22.3}
$$
乘积顺序不能交换。式 (22.2) 中，合并发生在左块的项形成 $(\delta f)\smile g$，在右块的项形成 $(-1)^p f\smile(\delta g)$。这两个展开还各有一项 $f(a_1,\ldots,a_p)a_{p+1}g(a_{p+2},\ldots,a_{p+q+1})$，系数分别为 $(-1)^{p+1}$ 和 $(-1)^p$，正好相消。于是 $\delta(f\smile g)=(\delta f)\smile g+(-1)^p f\smile(\delta g)$，乘积诱导到上同调。结合律与单位分别来自 $A$ 的结合律与 $1\in C^0(A,A)$。

**定理 22.2（拼接等于杯积）。** 以上乘积和 $\operatorname{Ext}_{A^e}^\ast(A,A)$ 中先放右因子、再接左因子的 Yoneda 乘积相同。

**证明。** 若 $\delta g=0$，把右因子在降次数分解上提升：
$$
L_j^g(a_0|\cdots|a_{j+q+1})
=(a_0|\cdots|a_j|g(a_{j+1},\ldots,a_{j+q})a_{j+q+1}).
\tag{22.4}
$$
外端作用未被改变，故各 $L_j^g$ 是双模映射；增广后在 $j=0$ 给出由 $g$ 延拓的循环。对 $j\ge1$ 比较 $d_jL_j^g$ 与 $L_{j-1}^g d_{j+q}$：合并指标 $i<j$ 的项逐项相同；余项在两边都有相同前缀 $(a_0|\cdots|a_{j-1})$。在末因子中，右边减左边等于 $(-1)^{j-1}(\delta g)(a_j,\ldots,a_{j+q})a_{j+q+1}$，由 (22.2) 展开即得：首项带符号 $(-1)^{j-1}$，余下合并的指标依次为 $j,\ldots,j+q$。该差为零。[引理 21.1](21_yoneda_products_for_truncated_polynomial_modules.md) 因而允许用 $fL_p^g$ 代表拼接；将两外端取为 $1$，正是式 (22.3)。零次循环是中心元，作为实际双模自同态在一端复合；(22.4) 对右边零次仍成立，左边零次则直接用 $L_0^g$。

补充阅读可看 Sarah Witherspoon 的 [Hochschild Cohomology for Algebras，第 1.1、1.2、2.2 节](https://people.tamu.edu/~sjw/pub/gsm204.pdf)；本章用未归一化 bar 分解及固定的拼接方向。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 算出 $d_1$、$d_2$ 在纯张量上的表达。直接在 $B_1$ 上验证 $d_2s_1+s_0d_1=\mathrm{id}$，并指出为什么 $s_0$ 一般不左 $A$-线性；可用 $A=k[t]$ 试验。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 令 $A=k[x]/(x^2)$。按特征是否为 $2$ 分类写出 $\operatorname{HH}^0(A,A)$ 和 $\operatorname{HH}^1(A,A)$ 的 $k$-基。证明列出的所有 $D(x)$ 确实能定义导子。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 令 $A=M_r(k)$，$r\ge1$，并令 $E_{uv}$ 为矩阵单位。验证 $e=\sum_{i=1}^r E_{i1}\otimes E_{1i}^{\mathrm{op}}$ 满足 $\mu(e)=1$ 和 $(a\otimes1)e=(1\otimes a^{\mathrm{op}})e$，其中 $\mu:A^e\to A$ 为乘法。推出任意双模 $M$ 有 $\operatorname{HH}^q(A,M)=0$（$q>0$），并求 $\operatorname{HH}^0(A,A)$。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在 $A=k[x]/(x^2)$ 上定义双线性上链 $b(x,x)=1$，凡有参数为 $1$ 的基张量上取零。证明 $[b]\ne0$；若特征为 $2$，求一个导子 $D$ 使 $D\smile D=b$。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 对 $A=k[u,v]$，已知导子 $D$ 满足 $D(u)=v^2$、$D(v)=u$。求 $D(u^3v^2)$，并证明这两个取值既唯一确定导子，又无其它约束。解释为何特征为 $2$ 时所得导子仍非零。

</div>
