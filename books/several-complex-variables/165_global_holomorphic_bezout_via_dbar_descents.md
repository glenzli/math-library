# 第一百六十五章　无公共零点的全局全纯 Bezout 等式

如果一组全纯函数在一个域上没有公共零点，每个点附近总能找到它们生成常数 $1$ 的全纯线性组合。然而局部倒数选在哪个函数上会随位置变化，无法靠通常的光滑分割统一得到全纯系数。本章由一个显式的光滑线性组合出发，利用 Koszul 复形把它的非全纯误差送往更高的外次数，然后用拟凸域上的高次数 Dolbeault 求解从上往下修正，最终构造全域可用的全纯线性组合，并推广到所有正次数关系的全域正合。

## 165.1　光滑解与两生成元修正

设 $D\subset\mathbb C^n$ 是拟凸域，$f=(f_1,\ldots,f_m)$ 为全纯函数，且在 $D$ 内没有公共零点。令

$$
 h_j(z)=\frac{\overline{f_j(z)}}{\sum_{i=1}^m|f_i(z)|^2},\qquad
                    \sum_j f_jh_j=1 .
\tag{165.1}
$$

分母严格为正，故 $h_j$ 都光滑，却通常不全纯。目标是以不改变这条代数等式的方式消除 $\bar\partial h$。

先设 $m=2$，取 $h=h_1e_1+h_2e_2$。把第 164 章的 Koszul 收缩作用在光滑 $(0,q)$ 形式值的外代数上：外代数的基向量始终放在形式系数之前，$\delta$ 只作用于外代数，$\bar\partial$ 只作用于形式系数。用这套约定，两算子交换，因为所有 $f_j$ 全纯：

$$
                    \delta\bar\partial=\bar\partial\delta .
\tag{165.2}
$$

对外次数 $k$，$\delta$ 仍满足 (164.2) 的外楔积符号规则。由 $\delta h=1$ 得 $\delta(\bar\partial h)=0$。令

$$
 \eta=h_1\bar\partial h_2-h_2\bar\partial h_1,\qquad
 u_1=(e_1\wedge e_2)\eta.
$$

即 $u_1=h\wedge\bar\partial h$，沿外代数收缩有 $\delta u_1=\bar\partial h$。再取 $\bar\partial$ 得 $\delta\bar\partial u_1=0$。而 $\delta$ 在最高外次数 $2$ 上单射：如果 $\delta u=0$，(164.5) 给 $u=\delta(h\wedge u)=0$，因为三重外积为零。因此 $\bar\partial u_1=0$，也就是 $\bar\partial\eta=0$。

由第 48 章的光滑 Dolbeault 消失性，在拟凸域中可取光滑函数 $v$ 使 $\bar\partial v=\eta$（无需对 $v$ 预先施加边界界限）。现在令

$$
   g=h-\delta((e_1\wedge e_2)v),\qquad
   g_1=h_1+f_2v,\quad g_2=h_2-f_1v .
\tag{165.3}
$$

由 $\delta^2=0$，$\delta g=1$；并且 $\bar\partial g=\bar\partial h-\delta u_1=0$。所以 $g_1,g_2$ 全纯且 $f_1g_1+f_2g_2=1$。这里特意把符号展开，以说明修正项沿原线性组合的零方向移动，既保持等式又去除了非全纯误差。若 $m=1$，原函数处处不零，直接取 $g_1=1/f_1$ 即可。

## 165.2　一般外代数值形式的上行构造

记 $C^{k,q}$ 为 $\bigwedge^k\mathbb C^m$ 值光滑 $(0,q)$ 形式，超出 $0\le k\le m,\,0\le q\le n$ 时视为零。$\delta:C^{k,q}\to C^{k-1,q}$、$\bar\partial:C^{k,q}\to C^{k,q+1}$ 各自平方为零且满足 (165.2)。令外次数为 $1$ 的光滑 $h$ 由 (165.1) 给出；对任意外代数值形式 $u$，

$$
       \delta(h\wedge u)+h\wedge\delta u=u.
\tag{165.4}
$$

这里只让 $h$ 的外代数部分参与左楔乘，不给 $h$ 额外形式次数。

设 $0\le k<m$，$a$ 是外次数 $k$ 的全纯系数截面，而且 $\delta a=0$（$k=0$ 时自动成立）。欲找全纯 $b$ 满足 $\delta b=a$。先取 $u_0=h\wedge a\in C^{k+1,0}$，则 $\delta u_0=a$；再递推

$$
          u_i=h\wedge\bar\partial u_{i-1}\in C^{k+i+1,i},
                    \qquad 1\le i\le N,
 \qquad N=\min(n,m-k-1).
\tag{165.5}
$$

由 (165.4) 和 (165.2) 得

$$
                        \delta u_i=\bar\partial u_{i-1}
                          \quad(1\le i\le N).
\tag{165.6}
$$

具体地，$i=1$ 时 $\delta\bar\partial u_0=\bar\partial a=0$，其余 $i$ 时 $\delta\bar\partial u_{i-1}=\bar\partial^2u_{i-2}=0$，于是 (165.4) 就给出所需等式。

递推在有限步后终止，因为 $N=n$ 或 $k+N+1=m$。此时

$$
                            \bar\partial u_N=0.
\tag{165.7}
$$

若 $N=n$，由形式次数知此式成立；若 $k+N+1=m$，由 (165.2) 与 (165.6)（当 $N=0$ 时用 $\delta u_0=a$）得 $\delta\bar\partial u_N=0$。而 $\delta$ 在最高外次数的核为零，这是 (165.4) 与最高次数上 $h\wedge u=0$ 的直接结果。所以 (165.7) 成立。此处不需要无限级数收敛或整个域上的一致估计；两个有界的次数保证构造能在有限步结束。

## 165.3　用 Dolbeault 消失性下行

**定理 165.1。** 在拟凸域 $D\subset\mathbb C^n$ 上，若 $f_1,\ldots,f_m$ 无公共零点，则全域全纯函数环 $\mathcal O(D)$ 上的 Koszul 复形完全正合。特别存在 $g_j\in\mathcal O(D)$ 使 $\sum_j f_jg_j=1$。

**证明。** 对外次数 $0\le k<m$ 的全纯循环 $a$ 作 (165.5)。若 $N=0$，则 $u_0$ 已闭于 $\bar\partial$，即全纯，且 $\delta u_0=a$。若 $N>0$，由 (165.7) 及第 48 章的求解结论，取 $v_N\in C^{k+N+1,N-1}$ 使 $\bar\partial v_N=u_N$；外代数分量是有限多个，逐分量求解即可。将 $u_{N-1}$ 改为

$$
              \widetilde u_{N-1}=u_{N-1}-\delta v_N.
\tag{165.8}
$$

由 (165.2) 与 (165.6)，

$$
  \bar\partial\widetilde u_{N-1}
     =\bar\partial u_{N-1}-\delta u_N=0.
$$

由于 $\delta^2=0$，$\delta\widetilde u_{N-1}=\delta u_{N-1}$。若 $N-1>0$，这仍等于 $\bar\partial u_{N-2}$；若 $N-1=0$，则等于 $a$。因此可用修正后的 $u_{N-1}$ 重复同一步，依次沿形式次数向下，最终得到 $\widetilde u_0$ 满足 $\bar\partial\widetilde u_0=0$、$\delta\widetilde u_0=a$，即所求全纯截面。

最高外次数 $k=m$ 的循环直接为零，因为 (165.4) 中 $h\wedge a=0$、$\delta a=0$；故此处也正合。最后取 $k=0$ 的 $a=1$，令 $\widetilde u_0=\sum g_je_j$，便得到 $\sum f_jg_j=1$，证毕。

这一全局结论不只是原先的一个等式：对于全纯系数的任意关系 $\sum f_ja_j=0$，它确保该关系由两两生成的 Koszul 关系 $\delta(e_i\wedge e_j)=f_ie_j-f_je_i$ 经全纯系数组合得到；更高次数的关系也同样正合。与上一章有公共零集下的正则序列不同，本章先有全域无公共零点，再用解析求解消除了局部组合之间的障碍。

## 165.4　存在性、增长与非拟凸反例

这里的结论没有给出有界全纯系数。即使 $D=\mathbb D$，取单个函数 $f(z)=1-z$，它在域内无零，解只能是 $g(z)=(1-z)^{-1}$。当实数 $z\uparrow1$ 时该解无界。这说明不带任何公共下界假设的全纯存在性不能直接替代有界函数代数中的 corona 型问题。即使另加下界，以上使用的是可任意增长的光滑 Dolbeault 解，也不能直接推断有界解。

拟凸假设也不可简单去掉。例如 $n\ge2$，令 $D=\mathbb B^n\setminus\{0\}$，取 $f_j=z_j$（$1\le j\le n$）；它们在 $D$ 中无公共零点。但若存在全纯 $g_j$ 满足 $\sum_jz_jg_j=1$，则由第 11 章 Hartogs 延拓，$g_j$ 均延拓到整个球。恒等式也延拓到球内，代入原点得到 $0=1$，矛盾。因此局部存在性尽管在穿孔球的各点都成立，全域全纯组合却失败。结合定理 165.1，此穿孔球不可能是拟凸域，这是一个直接的反例检验。

此外，如果允许公共零点存在，则连最初的 $1$ 都不在局部生成理想中；这与拟凸、求解算子是否存在无关。要处理该情形，必须改问函数何时属于由 $f_j$ 生成的理想，并保留公共零点的重数与局部代数结构。

## 习题

<div data-mb-exercise="ch165-ex01">

**练习 165.1。** 对两个无公共零点的函数 $f_1,f_2$，从 (165.1) 和 (165.3) 独立验证 $f_1g_1+f_2g_2=1$ 以及 $\bar\partial g_j=0$。

</div>

<div data-mb-exercise="ch165-ex02">

**练习 165.2。** 设 $D\subset\mathbb C^2$ 拟凸，三个全纯函数无公共零点。对 $a=1$，写出 $u_0,u_1,u_2$ 所在双次数，解释如何从 $u_2$ 开始用两次 $\bar\partial$ 求解得到全纯解。

</div>

<div data-mb-exercise="ch165-ex03">

**练习 165.3。** 在拟凸域上，$f_1,\ldots,f_m$ 无公共零点且 $a=(a_1,\ldots,a_m)$ 为全纯关系 $\sum_jf_ja_j=0$。使用已知的一组全纯 Bezout 系数 $g_j$，显式写出这个关系对应的 Koszul 二次边界。

</div>

<div data-mb-exercise="ch165-ex04">

**练习 165.4。** 在 $\mathbb B^n\setminus\{0\}$ 上（$n\ge2$）对 $f_j=z_j$ 写出全域光滑 Bezout 解，并证明不存在全域全纯 Bezout 解。

</div>

<div data-mb-exercise="ch165-ex05">

**练习 165.5。** 在圆盘上取 $f_1(z)=1-z,\ f_2(z)=(1-z)^2$。证明全纯 Bezout 解存在，但不能同时选择两个有界全纯系数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十五章)
