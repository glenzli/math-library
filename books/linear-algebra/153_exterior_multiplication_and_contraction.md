# 第一百五十三章　外乘算子与缩并算子

外积中的因子可以通过楔乘一个新向量而增加，但也有一种与此相对的线性操作：选择一个线性泛函，通过它对各个原因子求值，将外积的次数降低一阶。这种缩并并非随意删去某一个因子，而是对所有位置按交替符号求和。它和外乘之间满足简洁而重要的反交换恒等式；在实内积空间中，缩并还恰是外乘的伴随。本章从多线性定义建立这些关系，并利用它们写出由单个方向确定的两个互补正交投影。

## 153.1 外乘与缩并

设 $V$ 为 $n$ 维实或复向量空间。对于 $0\le k\le n$，记 $\bigwedge^k V$ 为第 $k$ 次外幂，并约定次数小于零或大于 $n$ 的外幂空间均为零空间。令
$$
\mathcal E=\bigoplus_{k=0}^n\bigwedge^kV
$$
为整个外代数的底层分次向量空间。

对 $v\in V$，定义外乘算子 $\epsilon_v:\mathcal E\to\mathcal E$，其第 $k$ 次分量为
$$
\epsilon_v\omega=v\wedge\omega.
$$
它将次数增加一。对线性泛函 $f\in V^*$，定义缩并算子 $\iota_f$，其第 $k$ 次分量为
$$
\iota_f(v_1\wedge\cdots\wedge v_k)
=\sum_{j=1}^k(-1)^{j-1} f(v_j)
v_1\wedge\cdots\wedge\widehat v_j\wedge\cdots\wedge v_k
\quad(k\ge1),
\tag{153.1}
$$
其中帽子表示省略该因子；次数零时定义 $\iota_f=0$。它将次数降低一。

(153.1) 的右侧关于 $v_1,\ldots,v_k$ 是交替多线性函数，故根据外积的交替泛性质良好定义一个线性映射。举例说明其交替性：若相邻两个输入相等，删去其他位置所得的每项仍含这两个相同向量，因此为零；删去这两个相邻位置所产生的两项具有相同其余因子但相反符号，因而抵消。又由于多线性，这等价于交换相邻输入改变符号。由此公式确实与外积的表示方式无关。

例如针对基 $e_1,\ldots,e_n$ 的对偶基 $\eta_1,\ldots,\eta_n$，有
$$
\iota_{\eta_2}(e_1\wedge e_2\wedge e_3)=-e_1\wedge e_3,
$$
负号来自删去的是第二个位置，而不是第一个位置。

## 153.2 分次反交换恒等式

**命题 153.1。** 对齐次外向量 $\alpha\in\bigwedge^pV$、$\beta\in\bigwedge^qV$，有
$$
\iota_f(\alpha\wedge\beta)
=(\iota_f\alpha)\wedge\beta+(-1)^p\alpha\wedge\iota_f\beta.
\tag{153.2}
$$

**证明。** 先设 $\alpha=v_1\wedge\cdots\wedge v_p$、$\beta=w_1\wedge\cdots\wedge w_q$ 都为纯外积。应用 (153.1)，若被删去的是前 $p$ 个因子之一，就得到第一项；若被删去的是后 $q$ 个因子之一，其在整个外积中的位置比在 $\beta$ 中的位置多 $p$，所以额外乘上 $(-1)^p$，得到第二项。两类项覆盖所有被删位置。对 $\alpha,\beta$ 线性延拓即可得到一般结论，包括次数零的标量情形。$\square$

**定理 153.2。** 对所有 $v,w\in V$ 与 $f,g\in V^*$，有
$$
\begin{aligned}
\epsilon_v\epsilon_w+\epsilon_w\epsilon_v&=0,\\
\iota_f\iota_g+\iota_g\iota_f&=0,\\
\iota_f\epsilon_v+\epsilon_v\iota_f&=f(v)I_{\mathcal E}.
\end{aligned}
\tag{153.3}
$$
特别地 $\epsilon_v^2=\iota_f^2=0$。

**证明。** 第一条由 $v\wedge w=-w\wedge v$ 直接得到。对第二条，作用在纯外积 $v_1\wedge\cdots\wedge v_k$ 上。若 $k<2$，两种双重缩并皆为零。若 $k\ge2$，考虑固定两个原位置 $a<b$。先删位置 $a$、后删位置 $b$ 时，第二个位置在删去首项后从 $b$ 变为 $b-1$；相应总符号为 $(-1)^{a-1+b-2}=(-1)^{a+b-3}$。先删位置 $b$ 再删位置 $a$ 时，总符号为 $(-1)^{b-1+a-1}=(-1)^{a+b-2}$，正好相反。匹配 $\iota_f\iota_g$ 与 $\iota_g\iota_f$ 中对同两个位置以相同泛函取值、但删去顺序相反的项，则它们抵消。对所有指标对求和，再线性延拓，得到第二条。

由 (153.2) 应用于 $v\wedge\omega$，有 $\iota_f(v\wedge\omega)=f(v)\omega-v\wedge\iota_f\omega$，这就是第三条。第一、二条分别取 $w=v$ 和 $g=f$，因数域特征零，得到两个平方为零的关系。$\square$

这些恒等式在次数零、顶次数以及中间次数中都成立，因为已约定超出外幂次数范围的映射取零；不会在端点额外产生未定义的项。

## 153.3 内积下的伴随关系

以下令 $V$ 为实内积空间，并赋予每个 $\bigwedge^kV$ 第147章采用的外幂内积，不同次数的空间在直和 $\mathcal E$ 中彼此正交。对 $v\in V$，定义其对应的线性泛函 $v^\flat(w)=\langle v,w\rangle$。

**定理 153.3。** 在内积空间 $\mathcal E$ 上，外乘算子 $\epsilon_v$ 的伴随等于缩并算子 $\iota_{v^\flat}$。

**证明。** 先取正交归一基向量 $e_i$。若外幂基元素为 $e_I$，且 $i\in I$，则 $\epsilon_{e_i}e_I=0$。若 $i\notin I$，则 $\epsilon_{e_i}e_I=e_i\wedge e_I$，将其按递增指标排序后得到带符号的 $e_{I\cup\{i\}}$，符号由 $e_i$ 越过的较小指标数决定。相反，$\iota_{e_i^\flat} e_J$ 若 $i\notin J$ 为零；若 $i\in J$，则仅删去 $i$ 所在位置，并带上完全相同的排序符号。这证明在外幂正交基上二者的矩阵互为转置，因而互为伴随。对任意 $v=\sum_i v_ie_i$，由两算子对实系数 $v_i$ 线性延拓得到结论。$\square$

这里选择实内积空间是为了使 $v^\flat$ 显然为线性泛函而不涉及复内积的单双线性约定；前面的代数恒等式则已同时覆盖实、复数域。

## 153.4 单个方向诱导的正交投影

设 $v\ne0$，记 $f=v^\flat$、$a=\|v\|^2$。考虑两个保持次数不变的算子
$$
P=\frac1a\epsilon_v\iota_f,\qquad
Q=\frac1a\iota_f\epsilon_v.
$$
由 (153.3) 的第三条得 $P+Q=I$。又因 $\iota_f^2=\epsilon_v^2=0$，有
$$
PQ=QP=0.
$$
由此 $P^2=P$、$Q^2=Q$；而伴随关系给 $P^*=P,Q^*=Q$。所以它们是互补正交投影。

更具体地，$P$ 的像恰为 $\epsilon_v(\mathcal E)$。它的输出显然属于该像；若 $w=\epsilon_v\eta$，则
$$
Pw=\frac1a\epsilon_v\iota_f\epsilon_v\eta
=\frac1a\epsilon_v(aI-\epsilon_v\iota_f)\eta=w,
$$
故反向也成立。取以 $v/\|v\|$ 为首向量的正交归一基，$P$ 就保留各次数外幂基中含有这一首方向的部分；$Q$ 保留没有这一方向、仅由 $v^\perp$ 的基向量张成的部分。这在任意外幂次数下提供一个正交的二分解。

## 习题

<div data-mb-exercise="ch153-ex01">

**153.1** 在 $\mathbb R^4$ 的标准基及其对偶基中，分别计算 $\iota_{\eta_1},\iota_{\eta_3},\iota_{\eta_4}$ 作用于 $e_1\wedge e_3\wedge e_4$ 的结果，检查各位置符号。

</div>

<div data-mb-exercise="ch153-ex02">

**153.2** 对 $\mathbb R^3$ 中的 $\alpha=e_1\wedge e_2,\beta=e_3$ 和 $f=\eta_2$，直接算出 (153.2) 左右两边，核对次数二给出的符号。

</div>

<div data-mb-exercise="ch153-ex03">

**153.3** 在 $\mathbb R^3$ 中取 $v=e_1,f=\eta_1$，分别对 $\omega=e_1\wedge e_2$ 和 $\omega=e_2\wedge e_3$ 计算 $(\iota_f\epsilon_v+\epsilon_v\iota_f)\omega$，验证反交换恒等式。

</div>

<div data-mb-exercise="ch153-ex04">

**153.4** 取 $v=2e_1$，在标准内积的 $\mathbb R^3$ 外代数中写出次数二上的两个投影 $P,Q$ 对基 $e_{12},e_{13},e_{23}$ 的作用，并计算各投影秩。

</div>

<div data-mb-exercise="ch153-ex05">

**153.5** 对任意内积向量 $v\ne0$ 和每个外向量 $\omega\in\mathcal E$，证明 $\|\epsilon_v\omega\|^2+\|\iota_{v^\flat}\omega\|^2=\|v\|^2\|\omega\|^2$，解释这一恒等式与互补投影之间的联系。

</div>
