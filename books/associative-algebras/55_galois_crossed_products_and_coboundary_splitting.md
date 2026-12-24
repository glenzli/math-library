# 第五十五章　一般 Galois 交叉积：从循环变量到二阶上同调的分裂判据

此前循环代数只需一个实施 Galois 生成元的变量，其完整周期留下一个底域标量，范数决定这个标量能否消去。对于一般的有限 Galois 扩张，自同构群可能并非循环群，甚至并非交换群。此时自然的做法是为每个自同构引入一个可逆实施元；两个实施元相乘不必恰为乘积自同构的实施元，而可以差一个扩张域中的非零系数。结合律迫使这些系数满足带 Galois 作用的二阶上循环条件，重新缩放实施元又会产生二阶上边界。我们将直接构造相应的中心单代数，并证明它分裂当且仅当该组系数为上边界，这将范数判据推广到任意有限 Galois 群。

## 55.1 二阶上循环与改变实施元

设 $L/k$ 为有限 Galois 扩张，$G=\operatorname{Gal}(L/k)$，阶 $n=[L:k]$，群乘法表示自同构复合 $(gh)(x)=g(h(x))$。记 $1$ 为群单位。一个**归一化二阶上循环**是映射
$$
 \alpha:G\times G\to L^\times
$$
满足
$$
 \alpha(g,h)\alpha(gh,t)=g(\alpha(h,t))\alpha(g,ht),
 \qquad \alpha(1,g)=\alpha(g,1)=1 .
$$
这里 $L^\times$ 并不是赋予平凡 $G$ 作用的系数群，而是 $G$ 按域自同构作用于其上，因此右侧的 $g(\alpha(h,t))$ 不可省略。

若选择一组标量 $b_g\in L^\times$，$b_1=1$，定义
$$
 (\delta b)(g,h)=\frac{b_g\,g(b_h)}{b_{gh}}.
$$
它是一个归一化二阶上循环：左边两因子连乘得到 $b_g g(b_h)(gh)(b_t)/b_{ght}$，右侧两因子连乘也完全相同。这类上循环称为**二阶上边界**。所有归一化二阶上循环在逐点乘法下构成交换群（$L^\times$ 可交换，且 $g$ 保持乘法），所有上边界构成其子群，因为 $\delta(bc)=\delta b\,\delta c$。这个商群记为
$$
 H^2(G,L^\times)=Z^2(G,L^\times)/B^2(G,L^\times).
$$
这里已经给出了群上同调二阶所需的具体归一化定义，不需要先构造长正合列或导出函子。

## 55.2 交叉积的中心单代数结构

定义对应的 Galois 交叉积
$$
 C(\alpha)=\bigoplus_{g\in G} L u_g
$$
为 $k$ 向量空间，其中 $u_1=1$。对基形式规定
$$
 (l u_g)(m u_h)=l\,g(m)\,\alpha(g,h)\,u_{gh}.
$$
这给关系 $u_g l=g(l)u_g$ 与 $u_g u_h=\alpha(g,h)u_{gh}$。

**定理。** 该乘法使 $C(\alpha)$ 成为次数 $n$ 的中心单 $k$ 代数，包含 $L$ 为满次数内部子域。

**证明。** 对三个基形式 $l u_g,m u_h,z u_t$ 比较两种括号方式，左边的系数为
$l g(m)(gh)(z)\alpha(g,h)\alpha(gh,t)$；右边的系数为
$l g(m)(gh)(z)g(\alpha(h,t))\alpha(g,ht)$。二者由上循环方程相等，因此乘法结合。归一化使 $1_Lu_1$ 为单位。所以定义确立，且 $k$ 维数等于 $n^2$。

每个 $u_g$ 都可逆。事实上 $u_g u_{g^{-1}}=\alpha(g,g^{-1})$，故 $u_{g^{-1}}\alpha(g,g^{-1})^{-1}$ 为右逆；由上循环方程
$\alpha(g,g^{-1})=g(\alpha(g^{-1},g))$，可直接核对它也是左逆。

若 $x=\sum_g l_g u_g$ 与全部 $m\in L$ 交换，则
$$
 0=xm-mx=\sum_g l_g(g(m)-m)u_g .
$$
每个非单位自同构 $g$ 都存在某个 $m$ 使 $g(m)\ne m$，所以 $l_g=0$ 对 $g\ne1$ 成立。故 $L$ 的中心化子恰等于 $L$。要使 $l\in L$ 位于整个代数的中心，还需 $g(l)=l$ 对所有 $g$ 成立，Galois 不动域为 $k$，中心恰为 $k$。

设非零双侧理想 $I$ 内有一个非零系数数目最少的元素。通过右乘适当的 $u_g^{-1}$ 将一个非零项移动到单位方向，再左乘其非零 $L$ 系数的逆，使该项系数为一。最少项数不变，于是可记所得元素为 $x=1+\sum_{g\ne1}l_g u_g$。如果有某个非零的 $l_h$，选择 $m\in L$ 使 $h(m)\ne m$，则交换子 $xm-mx\in I$ 非零，但单位方向系数为零，其非零项数严格减少，矛盾。故 $x=1$，$I$ 为全代数。这就证明单性。次数 $n$ 与 $[L:k]=n$ 一并表明 $L$ 为满次数内部子域，并由[满次数子域分裂命题](50_splitting_degrees_and_real_division_algebras.md)得到 $C(\alpha)\otimes_k L\simeq M_n(L)$。

## 55.3 上边界恰对应分裂

若改换实施元 $u'_g=b_g u_g$，其中所有 $b_g$ 非零且 $b_1=1$，则依旧实施同一个自同构 $g$。但相乘时，
$$
 u'_g u'_h=b_g\,g(b_h)\,\alpha(g,h)u_{gh}
           =(\delta b)(g,h)\,\alpha(g,h)u'_{gh}.
$$
因此 $C(\alpha)$ 与 $C(\alpha\delta b)$ 同构，映射可以具体写作将后一代数的 $u'_g$ 送到 $b_g u_g$，并固定 $L$；因为各方向乘非零标量，所以这是线性双射。

**定理（上边界分裂判据）。** $C(\alpha)$ 在 $k$ 上分裂当且仅当 $\alpha$ 为一个二阶上边界，亦即其 $H^2(G,L^\times)$ 类平凡。

**证明。** 若 $\alpha=\delta b$，令 $L$ 在 $k$ 向量空间 $V=L$ 上以左乘表示，并令 $u_g$ 表示为 $U_g:v\mapsto b_g g(v)$。有
$$
 U_g m=g(m)U_g,\qquad
 U_gU_h=\frac{b_g\,g(b_h)}{b_{gh}}U_{gh}=\alpha(g,h)U_{gh},
$$
故构造保单位代数同态 $C(\alpha)\to\operatorname{End}_k(L)$。源单，故单射；两边均为 $n^2$ 维，所以同构，进而分裂。

反之，若分裂，则 $C(\alpha)\simeq\operatorname{End}_k(V)$，其中 $\dim_k V=n$。内部子域 $L$ 的作用使 $V$ 成为一维 $L$ 向量空间。选一非零 $L$ 基向量 $v$，可写 $u_g v=b_g v$，其中 $b_g\in L^\times$ 且 $b_1=1$。由于 $u_g l=g(l)u_g$，计算
$$
 u_g u_h v=g(b_h)b_g v=\alpha(g,h)b_{gh}v.
$$
比较系数，得到 $\alpha(g,h)=b_g\,g(b_h)/b_{gh}$，故为二阶上边界。

该证明与循环代数的范数判据完全平行：分裂时，满次数子域使自然的简单矩阵模变成一维 $L$ 空间，因此所有非交换实施元变成半线性标量算子。二阶上边界记录的就是这些系数能否由普通标量一次性协调起来。

## 55.4 循环情形的显式上循环及范数

若 $G=\langle\sigma\rangle$ 为循环群，次数 $n$，给 $a\in k^\times$，定义
$$
 \alpha_a(\sigma^i,\sigma^j)=a^{\lfloor(i+j)/n\rfloor},
 \qquad 0\le i,j<n.
$$
这是归一化上循环：系数都在底域，群作用无影响，而三个指数相加时两种进位数都等于 $\lfloor(i+j+h)/n\rfloor$。交叉积中把 $u_{\sigma^i}$ 认作 $u^i$，便得到[循环代数](51_cyclic_algebras_and_norm_splitting_criterion.md) $A(a)$。

反方向任取循环群上的一个归一化上循环 $\alpha$，在交叉积中置 $u=u_\sigma$。由乘法公式可知每个 $u^i$ 是 $u_{\sigma^i}$ 的某个非零 $L$ 倍数（当 $i=0$ 时系数为一）。故 $u^n=a\in L^\times$；又 $u$ 与 $u^n$ 交换，结合半线性规则迫使 $\sigma(a)=a$，因此 $a\in k^\times$。改用 $1,u,u^2,\ldots,u^{n-1}$ 作为实施基，乘法系数恰变成 $\alpha_a$，这正是一次二阶上边界变换。所以每个循环群上的二阶上循环在归一化上同调意义下均有这个进位形式。因为 $A(a)$ 分裂当且仅当 $a$ 是 $L/k$ 范数，而参数乘法 $\alpha_a\alpha_b=\alpha_{ab}$，我们进一步得到
$$
 H^2(G,L^\times)\simeq k^\times/N_{L/k}(L^\times)
$$
在循环情形下成立。这样上一章的范数商群也就获得了二阶群上同调的解释。

## 习题

<div data-mb-exercise="ch55-ex01">

给定三个非单位群元 $g,h,t$，直接比较 $(u_g u_h)u_t$ 与 $u_g(u_hu_t)$，说明为什么上循环方程中必须出现 $g(\alpha(h,t))$，而不能一般改为 $\alpha(h,t)$。

</div>

<div data-mb-exercise="ch55-ex02">

设 $G=C_2=\{1,\sigma\}$。证明归一化二阶上循环完全由一个非零底域标量 $a=\alpha(\sigma,\sigma)$ 决定，并说明它为上边界当且仅当 $a$ 是范数。

</div>

<div data-mb-exercise="ch55-ex03">

设 $G=(\mathbb Z/2)^2$ 为两个不同的二次扩张的合成域 $L/k$ 的 Galois 群，$\operatorname{char}k\ne2$。用加法写群运算，令 $\alpha(p,q)=(-1)^{p_1q_2}$。验证其上循环条件，并计算 $u_{(1,0)}u_{(0,1)}$ 与反序乘积。这一计算能否单独说明交叉积不分裂？

</div>

<div data-mb-exercise="ch55-ex04">

证明交叉积中 $u_g^{-1}=\alpha(g^{-1},g)^{-1}u_{g^{-1}}$，并由此计算 $u_g l u_g^{-1}$。解释为什么当 $g\ne1$ 时 $u_g$ 不在 $L$ 的中心化子内。

</div>

<div data-mb-exercise="ch55-ex05">

设循环群次数为三，给任意上循环 $\alpha$，将 $u_\sigma^3$ 用 $\alpha$ 的两个具体取值表示。验证该参数被 $\sigma$ 固定。

</div>
