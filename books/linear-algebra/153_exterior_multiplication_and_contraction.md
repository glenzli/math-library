# 第一百五十三章　外乘、缩并及反交换恒等式

外乘算子由给定向量左楔乘外向量而提高外幂次数；缩并算子则由线性泛函对各因子求值并降低次数。缩并按各因子的位置带交替符号求和。缩并与外乘满足分次反交换恒等式；在实内积空间中，缩并是外乘的伴随。本章从多线性定义建立这些关系，并利用它们写出由单个方向确定的两个互补正交投影。

## 153.1 外乘算子与缩并算子的定义

设 $V$ 为 $n$ 维实或复向量空间。对于 $0\le k\le n$，记 $\bigwedge^k V$ 为第 $k$ 次外幂，并约定次数小于零或大于 $n$ 的外幂空间均为零空间。令
$$
\mathcal E=\bigoplus_{k=0}^n\bigwedge^kV
$$
为外代数的分次向量空间。

对 $v\in V$，定义外乘算子 $\epsilon_v:\mathcal E\to\mathcal E$，在第 $k$ 次外幂上的作用为
$$
\epsilon_v\omega=v\wedge\omega.
$$
它将次数增加一。对线性泛函 $f\in V^*$，定义缩并算子 $\iota_f$，在第 $k$ 次外幂上的作用为
$$
\iota_f(v_1\wedge\cdots\wedge v_k)
=\sum_{j=1}^k(-1)^{j-1} f(v_j)
v_1\wedge\cdots\wedge\widehat v_j\wedge\cdots\wedge v_k
\quad(k\ge1),
\tag{153.1}
$$
其中帽记号表示省略相应因子；次数零时定义 $\iota_f=0$。它将次数降低一。

(153.1) 的右侧关于 $v_1,\ldots,v_k$ 是交替多线性函数，故由外幂的交替泛性质确定唯一线性映射。其交替性可如下验证：若相邻两个输入相等，省略其他位置的因子所得的每项仍含这两个相同向量，因此为零；分别省略这两个位置所得的两项具有相同的剩余因子、相反的符号，因而抵消。又由于多线性，这等价于交换相邻输入改变符号。故该定义与外积的具体表达无关。

例如，对基 $e_1,\ldots,e_n$ 的对偶基 $\eta_1,\ldots,\eta_n$，有
$$
\iota_{\eta_2}(e_1\wedge e_2\wedge e_3)=-e_1\wedge e_3,
$$
负号由省略因子在外积中的位置二决定。

## 153.2 分次反交换恒等式

**命题 153.1（缩并的分次 Leibniz 公式）。** 对齐次外向量 $\alpha\in\bigwedge^pV$、$\beta\in\bigwedge^qV$，有
$$
\iota_f(\alpha\wedge\beta)
=(\iota_f\alpha)\wedge\beta+(-1)^p\alpha\wedge\iota_f\beta.
\tag{153.2}
$$

**证明。** 先设 $\alpha=v_1\wedge\cdots\wedge v_p$、$\beta=w_1\wedge\cdots\wedge w_q$ 都为纯外积。应用 (153.1)，若省略的是前 $p$ 个因子之一，相应各项构成第一项；若省略的是后 $q$ 个因子之一，其在整个外积中的位置比在 $\beta$ 中的位置多 $p$，故额外出现符号 $(-1)^p$，得到第二项。上述两类包含全部位置。对 $\alpha,\beta$ 线性延拓即可得到一般结论，包括次数零的标量情形。$\square$

**定理 153.2（外乘与缩并的反交换关系）。** 对所有 $v,w\in V$ 与 $f,g\in V^*$，有
$$
\begin{aligned}
\epsilon_v\epsilon_w+\epsilon_w\epsilon_v&=0,\\
\iota_f\iota_g+\iota_g\iota_f&=0,\\
\iota_f\epsilon_v+\epsilon_v\iota_f&=f(v)I_{\mathcal E}.
\end{aligned}
\tag{153.3}
$$
特别地 $\epsilon_v^2=\iota_f^2=0$。

**证明。** 第一条由 $v\wedge w=-w\wedge v$ 直接得到。对第二条，作用在纯外积 $v_1\wedge\cdots\wedge v_k$ 上。若 $k<2$，两种双重缩并皆为零。若 $k\ge2$，考虑固定两个原位置 $a<b$。先省略位置 $a$、后省略位置 $b$ 时，第二个位置在省略第一个选定位置后从 $b$ 变为 $b-1$；相应总符号为 $(-1)^{a-1+b-2}=(-1)^{a+b-3}$。先省略位置 $b$ 再删位置 $a$ 时，总符号为 $(-1)^{b-1+a-1}=(-1)^{a+b-2}$，相反。将 $\iota_f\iota_g$ 与 $\iota_g\iota_f$ 中针对同一对位置、泛函取值相同而省略次序相反的项配对，所得各项相消。对所有指标对求和，再线性延拓，得到第二条。

由 (153.2) 应用于 $v\wedge\omega$，有 $\iota_f(v\wedge\omega)=f(v)\omega-v\wedge\iota_f\omega$，即得第三个等式。第一、二条分别取 $w=v$ 和 $g=f$，因数域特征零，得到两个平方为零的恒等式。$\square$

这些恒等式在次数零、顶次数以及中间次数中都成立，因为已约定超出外幂次数范围的映射取零；故端点处各项亦有定义。

## 153.3 实外代数上的伴随关系

以下令 $V$ 为实内积空间，并赋予每个 $\bigwedge^kV$ 第147章采用的外幂内积，不同次数的空间在直和 $\mathcal E$ 中彼此正交。对 $v\in V$，定义其对应的线性泛函 $v^\flat(w)=\langle v,w\rangle$。

**定理 153.3（实外乘算子的伴随）。** 在内积空间 $\mathcal E$ 上，外乘算子 $\epsilon_v$ 的伴随等于缩并算子 $\iota_{v^\flat}$。

**证明。** 先取正交归一基向量 $e_i$。若外幂基元素为 $e_I$，且 $i\in I$，则 $\epsilon_{e_i}e_I=0$。若 $i\notin I$，则 $\epsilon_{e_i}e_I=e_i\wedge e_I$，将其按递增指标排序后得到带符号的 $e_{I\cup\{i\}}$，符号由 $e_i$ 越过的较小指标数决定。相反，$\iota_{e_i^\flat} e_J$ 若 $i\notin J$ 为零；若 $i\in J$，则仅删去 $i$ 所在位置，并带上相同的排列符号。这证明在外幂正交归一基下二者的矩阵互为转置，因而互为伴随。对任意 $v=\sum_i v_ie_i$，由两算子对实系数 $v_i$ 线性延拓得到结论。$\square$

这里选择实内积空间使得 $v^\flat$ 是实线性泛函，无须区分复内积的共轭线性约定；前面的代数恒等式则已同时覆盖实、复数域。

## 153.4 单向量诱导的互补正交投影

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

更具体地，$P$ 的像恰为 $\epsilon_v(\mathcal E)$。由定义其像包含于该空间；若 $w=\epsilon_v\eta$，则
$$
Pw=\frac1a\epsilon_v\iota_f\epsilon_v\eta
=\frac1a\epsilon_v(aI-\epsilon_v\iota_f)\eta=w,
$$
故反向包含亦成立。取以 $v/\|v\|$ 为首向量的正交归一基，$P$ 保留包含首基向量的各外幂基分量；$Q$ 保留不含首基向量、由 $v^\perp$ 的基向量张成的部分。由此得到每个次数空间的正交直和分解。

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

**153.5** 在本节的实内积空间中，对任意向量 $v\ne0$ 和每个外向量 $\omega\in\mathcal E$，证明 $\|\epsilon_v\omega\|^2+\|\iota_{v^\flat}\omega\|^2=\|v\|^2\|\omega\|^2$，解释这一恒等式与互补投影之间的联系。

</div>
