# 第一百二十章　Parseval 框架的正交投影表示

若框架的分析算子为等距嵌入，则合成算子直接给出恢复公式，无须另求框架算子的逆。这种框架称为 Parseval 框架。这种框架可包含冗余向量，同时满足与正交归一基相同的能量恒等式。本章给出一般框架的 Parseval 归一化，并建立 Parseval 框架与更高维空间中标准正交归一基的正交投影之间的对应。

## 120.1 紧框架与 Parseval 归一化

沿用第119章的记号，$F$ 为 $n\times m$ 合成矩阵，$S=FF^*$ 正定。若对某个实数 $a>0$ 有 $S=aI_n$，称框架为紧框架，此时 (119.1) 的两个最优界均为 $a$；若 $a=1$，称为 Parseval 框架。Parseval 框架满足
$$
\sum_{j=1}^m |f_j^*x|^2=\|x\|^2,\qquad
x=\sum_{j=1}^m(f_j^*x)f_j.
\tag{120.1}
$$
第一式是能量恒等式，第二式是恢复公式，二者均由 $FF^*=I_n$ 得到。

对于任意原框架，定义归一化向量 $\widehat f_j=S^{-1/2} f_j$，其中 $S^{-1/2}$ 为正定逆平方根。其合成矩阵 $\widehat F=S^{-1/2}F$ 满足
$$
\widehat F\widehat F^*=S^{-1/2}FF^*S^{-1/2}=I_n.
$$
因此归一化后的向量族为 Parseval 框架。一般的紧框架将所有向量同乘 $1/\sqrt a$ 即可归一化。

## 120.2 Gram 矩阵的正交投影刻画

设 $F$ 的列向量是一个 Parseval 框架，分析算子 $J=F^*$ 则满足 $J^*J=I_n$。特别地，$J:H\to\mathbb C^m$ 是等距嵌入。

**命题 120.1（Parseval Gram 矩阵的刻画）。** 矩阵 $Q=F^*F$ 是 $\mathbb C^m$ 中的秩 $n$ 正交投影，且其第 $i,j$ 项为 $f_i^*f_j$。反过来，对任意秩 $n$ 的 $m\times m$ 正交投影 $Q$（$1\le n\le m$），存在 $n$ 维空间中的 Parseval 框架，使其 Gram 矩阵恰为 $Q$；任意两个具有相同 $Q$ 的这样的框架只差一个左侧酉变换。

**证明。** 先证必要性。有 $Q^*=Q$、$Q^2=F^*(FF^*)F=Q$，其值域为 $\operatorname{im}F^*$，维数 $n$，各矩阵条目由乘积直接得到。再证存在性。取 $Q$ 的像的一组正交归一基，组成 $m\times n$ 矩阵 $J$，则 $J^*J=I_n$、$JJ^*=Q$。令 $F=J^*$，便有 $FF^*=I_n$、$F^*F=Q$。若 $F,\widetilde F$ 是两个具有同一 Gram 矩阵的 Parseval 框架的合成矩阵，则设 $V=\widetilde F F^*$。注意 $FQ=F$、$\widetilde FQ=\widetilde F$，因此
$$
VV^*=\widetilde FQ\widetilde F^*
=\widetilde F\widetilde F^*=I_n.
$$
故 $V$ 是酉方阵，且 $VF=\widetilde FQ=\widetilde F$。因此两个框架向量族通过同一个酉变换对应。$\square$

对角元 $Q_{jj}=\|f_j\|^2$ 又等于 $\varepsilon_j^*Q\varepsilon_j=\|Q\varepsilon_j\|^2$，其中 $\varepsilon_j$ 为第 $j$ 个标准基向量。因此 $0\le \|f_j\|^2\le1$，等号 $\|f_j\|^2=1$ 当且仅当 $\varepsilon_j\in\operatorname{im}Q$，等号 $\|f_j\|^2=0$ 当且仅当 $\varepsilon_j\in\ker Q$。另一方面 $\operatorname{tr}Q=n$，所以
$$
\sum_{j=1}^m\|f_j\|^2=n.
\tag{120.2}
$$
如果 Parseval 框架的所有向量等长，则其共同范数平方必须为 $n/m$。因此等长冗余 Parseval 框架的向量范数小于一。

## 120.3 正交归一基的投影表示

**定理 120.2（有限维正交投影表示）。** 设 $F$ 是 Parseval 框架合成矩阵，取 $J=F^*$、$Q=JJ^*$。则对于 $\mathbb C^m$ 的标准正交归一基 $\varepsilon_1,\ldots,\varepsilon_m$，有
$$
Jf_j=Q\varepsilon_j\qquad(1\le j\le m).
\tag{120.3}
$$
反过来，将任意有限维内积空间的一组正交归一基投影到非零子空间，会得到该子空间上的 Parseval 框架。

**证明。** 因 $F\varepsilon_j=f_j$，有 $Q\varepsilon_j=F^*F\varepsilon_j=Jf_j$，得所述等距识别。反之，设扩大的空间为 $K$，$\{\varepsilon_j\}_{j=1}^m$ 为其正交归一基，$Q$ 为到子空间 $H\subseteq K$ 的正交投影。取 $f_j=Q\varepsilon_j$。任意 $x\in H$ 满足 $Qx=x$，故
$$
\sum_{j=1}^m|f_j^*x|^2
=\sum_{j=1}^m|\varepsilon_j^*Qx|^2
=\sum_{j=1}^m|\varepsilon_j^*x|^2
=\|x\|^2.
$$
末式由正交归一基的 Parseval 恒等式得到，因此所得向量族为 Parseval 框架。$\square$

该表示说明，冗余 Parseval 框架可由更高维空间的正交归一基投影得到。虽然原空间未必存在 $m$ 个两两正交的非零向量，但仍可通过正交投影从 $m$ 维空间的标准正交归一基中得到框架。若要求使用 $m$ 个正交归一向量来实现上述投影，扩大的空间维数至少为 $m$，而 (120.3) 达到此下界。

## 120.4 Naimark 互补框架

进一步取 $\mathbb C^m$ 中 $\operatorname{im}J$ 的正交补的一组正交归一基，组成 $m\times(m-n)$ 矩阵 $J_\perp$。设 $m>n$，令 $G=J_\perp^*$，其列向量记为 $g_j$。由于 $J_\perp^*J_\perp=I_{m-n}$，$\{g_j\}$ 是 $\mathbb C^{m-n}$ 中的 Parseval 框架，满足
$$
F^*F+G^*G=JJ^*+J_\perp J_\perp^*=I_m.
\tag{120.4}
$$
也就是对所有 $1\le i,j\le m$，
$$
f_i^*f_j+g_i^*g_j=\delta_{ij}.
$$
因此各对 $(f_j,g_j)$ 构成 $n+(m-n)=m$ 维空间中的正交归一基；事实上，由 (120.4) 可知堆叠方阵 $\binom FG$ 的列向量正交归一。

对角元关系给出 $\|g_j\|^2=1-\|f_j\|^2$。若原框架等长且 $m>n$，则互补框架也等长，共同范数平方为 $(m-n)/m$。互补框架虽依赖于正交补基的选择，但其 Gram 矩阵固定为 $I_m-Q$；由命题 120.1，它们只差互补空间中的酉变换。

## 习题

<div data-mb-exercise="ch120-ex01">

**120.1** 取实向量族 $f_1=e_1,f_2=e_2,f_3=e_1,f_4=e_2$。计算框架算子，归一化为 Parseval 框架并写出能量恒等式，确定归一化向量的共同范数平方。

</div>

<div data-mb-exercise="ch120-ex02">

**120.2** 在 $\mathbb R^2$ 中取合成矩阵 $F=(1/\sqrt2)\begin{pmatrix}1&0&1&0\\0&1&0&1\end{pmatrix}$。求 Gram 矩阵，验证投影性质并写出其像与核。

</div>

<div data-mb-exercise="ch120-ex03">

**120.3** 在 $\mathbb R^3$ 中取到直线 $\{(t,t,t):t\in\mathbb R\}$ 的正交投影 $Q$。将三个标准基向量投影并以该直线的单位方向为坐标基，写出所得 Parseval 框架与 Gram 矩阵。

</div>

<div data-mb-exercise="ch120-ex04">

**120.4** 对习题 120.2 的 Parseval 框架，构造二维互补框架 $G$，验证 $F^*F+G^*G=I_4$ 及堆叠矩阵的正交性。

</div>

<div data-mb-exercise="ch120-ex05">

**120.5** 证明在 $n$ 维空间中，恰含 $n$ 个向量的 Parseval 框架必为正交归一基；若含 $m>n$ 个等长向量，证明各向量的范数严格小于一。

</div>
