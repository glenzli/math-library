# 第五十九章　限制到射影超曲面以后，高阶的拼接还剩什么

一份全局截面可以延拓，不代表高阶的重叠图数据也会自动延拓成一个闭链。逐交集延拓没有问题，但延拓后的差可能只是在超曲面上为零。除以定义方程以后，这个差恰是一阶更高的环境闭链。一条光滑三次曲线已经展示了区别：环境的双重交集上本来没有一阶障碍，限制到曲线以后，却从三重交集借来了一类。

## 59.1　逐交集延拓是一条短正合列

设 $n\ge2$，$X=\{F=0\}\subset\mathbb P^n$ 为非零 $d\ge1$ 次齐次式给出的非空光滑超曲面。令 $\mathcal U$ 为标准覆盖，$\mathcal U_X$ 为其限制到 $X$ 的覆盖，空交集上的截面空间记为零。固定整数 $m$。在每个仿射图的交集 $U_I$ 中，以某个 $Z_i\ne0$ 作分母，得到[第五十八章](58_cech_dolbeault_comparison_on_projective_space.md)中有严格多重次调和穷竭的坐标域。若 $X\cap U_I\ne\varnothing$，它在域中是由 $F/Z_i^d$ 定义的光滑主零集。因此用[第五十六章](56_holomorphic_extension_and_projective_restriction.md)的拟凸域延拓，取好标架后，$X\cap U_I$ 上的任何全纯系数都能全纯延伸到 $U_I$，而限制为零的截面整除定义方程。这同样允许空交集情形：限制映射到零空间，且定义方程无零点，任意截面都可除。于是对每个次数 $q$ 都有短正合列
$$
 0\to C^q(\mathcal U,\mathcal O(m-d))
      \xrightarrow{\ i=\times\mathbf F\ } C^q(\mathcal U,\mathcal O(m))
      \xrightarrow{\ r\ } C^q(\mathcal U_X,\mathcal O(m)|_X)\to0 .
\tag{59.1}
$$
其中 $\mathbf F$ 表示齐次式对应的全纯截面，所有上链均用全纯截面。两条箭头都和交替限制 $\delta$ 交换，因此 (59.1) 是复形的短正合列。注意右端的逐项满射，并没有要求所选的延拓彼此相容。

## 59.2　把延拓的误差除掉，向右接出一格

为简记，将 (59.1) 三个复形分别称为 $A,B,R$。对 $c\in R^q$ 满足 $\delta c=0$，选 $b\in B^q$ 使 $r b=c$。由 $r\delta b=\delta c=0$ 存在唯一的 $a\in A^{q+1}$ 使 $\delta b=i a$，即将闭链误差除以 $\mathbf F$。由 $\delta^2 b=0$ 和 $i$ 单射，$\delta a=0$。于是可定义连接映射
$$
                \partial_{\mathrm{conn}}:H^q(R)\longrightarrow H^{q+1}(A),
                      \qquad [c]\longmapsto [a].
\tag{59.2}
$$
若换 $b$，两次提升差为 $i v$，则 $a$ 只改变 $\delta v$；若 $c$ 加上 $\delta u$，从 $R^{q-1}$ 将 $u$ 提升到 $B^{q-1}$ 后，在 $b$ 上加此提升的 $\delta$ 像不改 $\delta b$。所以该映射良定义。

三种接缝的精确性都能直接验证：

- 若 $[a]=0$，可写 $a=\delta v$，把 $b$ 改成 $b-i v$ 后，它闭合且仍限制为 $c$。反之若 $c$ 来自环境闭链，可直接取它为提升，使连接类为零。
- 对任意闭 $a\in A^{q+1}$，若 $i a=\delta b$，则 $r b$ 是闭链，且其连接类为 $[a]$；反之连接类乘 $\mathbf F$ 后按定义是边界。
- 对闭 $b\in B^q$，若 $r b=\delta u$，提升 $u$ 后，从 $b$ 减去该提升的 $\delta$ 像，所得闭链限制为零，故是 $i a$；由单射 $a$ 闭。反之 $i a$ 的限制为零。在 $q=0$ 时没有负次提升，$r b=0$ 直接同理。

于是 (59.1) 的上同调按
$$
 \cdots\to H^q(A)\xrightarrow{i_*}H^q(B)\xrightarrow{r_*}H^q(R)
    \xrightarrow{\ \partial_{\mathrm{conn}}\ }H^{q+1}(A)
    \xrightarrow{i_*}H^{q+1}(B)\to\cdots
\tag{59.3}
$$
排列为一条长正合列。在这里 $H^q$ 只表示相应固定覆盖的 Čech 上同调。

## 59.3　全负系数的配对就能算完顶次

由 (55.4)，环境的次数 $0<q<n$ 均消失，所以 (59.3) 给
$\check H^q(\mathcal U_X,\mathcal O(m)|_X)=0$ 对 $0<q<n-1$ 成立。次数 $n-1$ 则同构于下面乘法的核：
$$
        V(m-d)\xrightarrow{\ \times F\ } V(m),\qquad
        V(a)=\check H^n(\mathcal U,\mathcal O(a)).
\tag{59.4}
$$
对整数 $j$，令 $P_j$ 为 $j$ 次齐次多项式空间，若 $j<0$ 令 $P_j=0$。第五十五章的全负基和练习 55.5 的系数配对给
$$
                       V(a)\simeq P_{-a-n-1}^{\,*}.
\tag{59.5}
$$
具体来说，将顶次代表元与多项式相乘，抽取 $Z_0^{-1}\cdots Z_n^{-1}$ 的系数。任何边界的单项式至少有一个非负指数，乘多项式后仍不能贡献该系数；全负基与互补指数的多项式基精确配对。

按 (59.5)，(59.4) 对偶于
$$
                     P_{-m-n-1}\xrightarrow{\ \times F\ }P_{d-m-n-1}.
\tag{59.6}
$$
两种乘法配对相合，因为可以在同一乘积 $F A B$ 上抽系数，无论先将 $F$ 乘给代表元还是多项式。此处的多项式乘法单射，所以 (59.4) 满射，且其核是 (59.6) 的余核的对偶。由全局限制 (56.3)，余核恰为 $H^0(X,\mathcal O(d-m-n-1)|_X)$。总结：
$$
 \begin{aligned}
  \check H^{\,n-1}(\mathcal U_X,\mathcal O(m)|_X)
            &\simeq H^0(X,\mathcal O(d-m-n-1)|_X)^{*},\\
  \check H^{\,n}(\mathcal U_X,\mathcal O(m)|_X)&=0.
 \end{aligned}
\tag{59.7}
$$
第二式由 (59.3) 中 (59.4) 的满射和 $H^{n+1}(A)=0$ 得到，更高次没有相应交集上链。结合伴随公式，右边的线丛可写成 $K_X\otimes\mathcal O(-m)|_X$。这是当前覆盖和超曲面的显式配对，不假定已在 $X$ 上核对了第五十八章比较定理的局部求解条件，也不是任意复流形的对偶定理。

## 习题

<div data-mb-exercise="ch59-ex01">

**练习 59.1。** 设 $C=\{F=0\}\subset\mathbb P^2$ 是 Fermat 三次曲线，$F=Z_0^3+Z_1^3+Z_2^3$。从环境二阶代表元 $1/(Z_0Z_1Z_2)$ 出发，构造 $C$ 的一个普通函数 Čech 一阶闭链，使其连接类等于该代表元的非零类。

</div>

<div data-mb-exercise="ch59-ex02">

**练习 59.2。** 对光滑四次曲面 $X\subset\mathbb P^3$，计算 $\check H^q(\mathcal U_X,\mathcal O_X)$ 在所有 $q\ge0$ 的维数，并指出与全纯最高次形式相配对的是哪一阶。

</div>

<div data-mb-exercise="ch59-ex03">

**练习 59.3。** 对光滑次数 $d\ge3$ 的平面曲线，分别取 $m=d-3$ 和 $m=d-2$，计算 $\check H^1(\mathcal U_C,\mathcal O(m)|_C)$。在第一个情形中写出配对的另一侧。

</div>

<div data-mb-exercise="ch59-ex04">

**练习 59.4。** 令 $C$ 是 $F=Z_0^2+Z_1^2+Z_2^2$ 定义的二次曲线，取 $m=-3$。用全负单项式基写出 $V(-5)\xrightarrow{\times F}V(-3)$ 的矩阵（列次序可自选），求其核维数，并与射影直线的 $\mathcal O(-6)$ 计算比较。

</div>

<div data-mb-exercise="ch59-ex05">

**练习 59.5。** 对光滑平面曲线 $C$ 及任意整数 $m$，用环境的 Čech 维数和长正合列求 $\chi(m)=\sum_q(-1)^q\dim\check H^q(\mathcal U_C,\mathcal O(m)|_C)$。将答案写成 $d,m$ 和解析亏格 $g_{\mathrm{an}}$ 的公式。

</div>

[本章习题解答](SOLUTIONS.md#第五十九章)
