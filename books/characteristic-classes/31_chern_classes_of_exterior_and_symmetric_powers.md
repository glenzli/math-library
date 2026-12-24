# 第三十一章　外幂、对称幂的第一和第二 Chern 类

第二十九章用外幂的 Chern 特征生成函数计算了 chi-y 属。除了将所有外幂放进一个生成函数，还经常需要知道某一个外幂或对称幂的前几个整数 Chern 类，例如研究张量表示所给的向量丛、比较行列式线丛或计算低维底空间上的指数。本章从分裂原理把这些运算变成根的子集和或重集和，通过生成函数精确计算权重的一、二次矩，从而得到秩、第一 Chern 类与第二 Chern 类的封闭组合公式。所有最终 Chern 类公式均为整系数，多项式中的二分之一由明确的奇偶关系消去。

## 31.1　权重列表如何决定前两个 Chern 类

设 $E$ 为秩 $r$ 的复向量丛，形式 Chern 根为 $x_1,\ldots,x_r$。若某个丛运算 $F(E)$ 在分裂后具有权重根列表 $w_\alpha=\sum_i m_{\alpha i}x_i$，则
$$
c_1(F)=\sum_\alpha w_\alpha,\qquad
2c_2(F)=\left(\sum_\alpha w_\alpha\right)^2-\sum_\alpha w_\alpha^2.
\tag{31.1}
$$
这是第一、二基本对称多项式的恒等式。

**命题 31.1（对称权重的低次 Chern 计算）。** 假设权重列表在 $r$ 个根的置换下保持（计重数），记
$$
A=\sum_\alpha m_{\alpha i},\qquad
B=\sum_\alpha m_{\alpha i}^2,\qquad
C=\sum_\alpha m_{\alpha i}m_{\alpha j}\quad(i\ne j).
\tag{31.2}
$$
三个数分别与具体 $i$ 或不同指标对无关。则
$$
c_1(F)=A c_1(E),\qquad
c_2(F)=\frac{A^2-B}{2}c_1(E)^2+(B-C)c_2(E).
\tag{31.3}
$$

**证明。** 将定义代入根的一次和得到 $\sum_\alpha w_\alpha=A\sum_i x_i$。二次和为
$$
\sum_\alpha w_\alpha^2
=B\sum_i x_i^2+2C\sum_{i<j}x_ix_j
=Bc_1^2+2(C-B)c_2.
$$
代入 (31.1) 即得公式。所有 $m_{\alpha i}$ 为整数，所以
$$
A^2-B\equiv A-B
=\sum_\alpha(m_{\alpha i}-m_{\alpha i}^2)\equiv0\pmod2,
$$
故系数 $(A^2-B)/2$ 确为整数。由分裂原理，这些整系数对称多项式下降到原空间上的 Chern 类恒等式，而不仅仅是有理 Chern 特征的等式。证毕。

## 31.2　外幂的 Chern 类

设 $r\ge2$，$0\le p\le r$。形式分裂后，$\Lambda^pE$ 的根为各 $p$ 元子集 $S$ 对应的权重
$$
w_S=\sum_{i\in S}x_i.
$$

**定理 31.2（外幂低次 Chern 公式）。** 令
$$
a=\binom{r-1}{p-1},\qquad b=\binom{r-2}{p-2},
$$
下标为负或超过上标时二项式按零定义。则
$$
\operatorname{rank}\Lambda^pE=\binom rp,\qquad
c_1(\Lambda^pE)=a c_1(E),
\tag{31.4}
$$
$$
c_2(\Lambda^pE)=\binom a2 c_1(E)^2+(a-b)c_2(E).
\tag{31.5}
$$

**证明。** 外幂的根恰按所有 $p$ 元子集标号，其数为 $\binom rp$。固定一个指标 $i$，含它的子集数为 $\binom{r-1}{p-1}=a$，每个权重中系数 $m_{Si}$ 仅为零或一，所以 $\sum_S m_{Si}=\sum_S m_{Si}^2=a$。固定两个不同指标 $i,j$，同时含它们的子集数为 $b$。把 $A=B=a,C=b$ 代入命题 31.1，立即得到两式。证毕。

例如当 $p=1$ 时 $a=1,b=0$，恢复原丛 Chern 类。当 $p=r$ 时 $a=b=1$，得到行列式线丛的第一 Chern 类 $c_1(E)$ 与第二 Chern 类零。当 $p=0$ 时所有权重为零，得到平凡线丛，公式同样正确。秩一情形则外幂只可能为自身、平凡丛或零丛，可直接处理。

## 31.3　对称幂的权重矩

设 $r\ge2$、$m\ge0$。对称幂 $\operatorname{Sym}^m E$ 的根对应于 $r$ 元非负整数向量 $\alpha=(\alpha_1,\ldots,\alpha_r)$，满足 $\sum_i\alpha_i=m$；相应根为 $\sum_i\alpha_i x_i$。每个向量对应一个单项式，因而当形式根相同的时候仍应按向量分别计重数。

**命题 31.3（对称幂权重的一、二次矩）。** 令
$$
R=\binom{m+r-1}{r-1},\qquad
a=\binom{m+r-1}{r},\qquad b=\binom{m+r-1}{r+1}.
\tag{31.6}
$$
对于所有上述非负整数向量 $\alpha$，
$$
\sum_\alpha1=R,\quad
\sum_\alpha\alpha_i=a,\quad
\sum_\alpha\alpha_i^2=a+2b,\quad
\sum_\alpha\alpha_i\alpha_j=b\ (i\ne j).
\tag{31.7}
$$

**证明。** 总数生成函数为 $\prod_i(1-t)^{-1}=(1-t)^{-r}$，取 $t^m$ 系数得 $R$。加权某一指标的一次和、阶乘二次和可由
$$
\sum_{k\ge0}kt^k=\frac{t}{(1-t)^2},\qquad
\sum_{k\ge0}k(k-1)t^k=\frac{2t^2}{(1-t)^3}
$$
分别把该指标的几何级数替换。其他 $r-1$ 个指标仍各贡献 $(1-t)^{-1}$，因此生成函数依次为 $t/(1-t)^{r+1}$、$2t^2/(1-t)^{r+2}$。取 $t^m$ 系数得 $a$、$2b$。由 $k^2=k(k-1)+k$ 得第三个矩。两个不同指标各换成一次加权生成函数，得到 $t^2/(1-t)^{r+2}$，其系数为 $b$。当 $m=0,1$，需要的负次数系数为零，按 (31.6) 的二项式约定也自动适用。证毕。

**定理 31.4（对称幂低次 Chern 公式）。** 用 (31.6) 的记号，有
$$
\operatorname{rank}\operatorname{Sym}^mE=R,\qquad
c_1(\operatorname{Sym}^mE)=a c_1(E),
\tag{31.8}
$$
$$
c_2(\operatorname{Sym}^mE)=
\left(\binom a2-b\right)c_1(E)^2+(a+b)c_2(E).
\tag{31.9}
$$

**证明。** 由命题 31.3 得 $A=a,B=a+2b,C=b$，代入 (31.3) 的二次项，
$$
\frac{A^2-B}{2}=\frac{a(a-1)}2-b=\binom a2-b,\qquad
B-C=a+b.
$$
于是公式成立。证毕。

例如秩二丛取 $m=2$，$R=3,a=3,b=1$，故
$$
c_1(\operatorname{Sym}^2E)=3c_1(E),\quad
c_2(\operatorname{Sym}^2E)=2c_1(E)^2+4c_2(E).
$$
也可以从三个根 $2x_1,x_1+x_2,2x_2$ 的直接计算核对。对秩一丛，$\operatorname{Sym}^m E=E^{\otimes m}$，第一 Chern 类为 $m c_1(E)$，第二 Chern 类为零。

## 31.4　两类生成函数的统一核对

Chern 特征生成函数分别为
$$
\sum_{p=0}^r\operatorname{ch}(\Lambda^pE)t^p
=\prod_{i=1}^r(1+t e^{x_i}),
$$
$$
\sum_{m\ge0}\operatorname{ch}(\operatorname{Sym}^mE)t^m
=\prod_{i=1}^r(1-t e^{x_i})^{-1}.
\tag{31.10}
$$
前者来自选择每个形式线丛至多一次，后者允许每个形式线丛重复任意次。二者乘积在把前者的 $t$ 换为 $-t$ 后恒为一。这也说明外幂与对称幂在虚丛层面存在互逆的生成函数关系。本文所推导的第一、二 Chern 类甚至不需要使用分母有理化的 Chern 特征，因为权重矩本身是整系数计算；生成函数 (31.10) 则可进一步计算任意固定次数的 Chern 特征。

## 习题

<div data-mb-exercise="ch31-ex01" data-mb-answer="ch31-ex01-answer">

**习题 31.1。** 设 $E$ 秩三，计算 $\Lambda^2E$ 的秩、第一和第二 Chern 类，并用三个根的直接列举核对。

</div>

<div data-mb-exercise="ch31-ex02" data-mb-answer="ch31-ex02-answer">

**习题 31.2。** 设 $E$ 秩三，求 $\operatorname{Sym}^2E$ 的秩与前两个 Chern 类。

</div>

<div data-mb-exercise="ch31-ex03" data-mb-answer="ch31-ex03-answer">

**习题 31.3。** 设 $E=L\oplus L^{-1}$，$c_1(L)=x$。求 $\operatorname{Sym}^3E$ 的根列表及其第一、第二 Chern 类。

</div>

<div data-mb-exercise="ch31-ex04" data-mb-answer="ch31-ex04-answer">

**习题 31.4。** 若秩 $r$ 的复丛 $E$ 有 $c_1(E)=0$，分别写出 $\Lambda^pE$ 和 $\operatorname{Sym}^mE$ 的第二 Chern 类系数，并说明何时两个第一 Chern 类均为零。

</div>

<div data-mb-exercise="ch31-ex05" data-mb-answer="ch31-ex05-answer">

**习题 31.5。** 对秩二丛的一般对称幂 $\operatorname{Sym}^mE$，将 (31.9) 化简成关于 $m$ 的多项式系数，并核对 $m=0,1,2$。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
