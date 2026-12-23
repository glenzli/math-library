# 第十一章　Verma 模张量积的滤过与 Casimir 碰撞

第三章把两个有限维降链的张量积拆成不可约直和。若只把其中一条换成[第十章](10_rank_one_verma_modules_and_singular_vectors.md)的无限降链，仍能找出每个候选最高权，但有时其中一条链只能在商里独立出现。本章直接构造这些商，并在两维因子上算出第一次分裂失败。

## 11.1　按有限维因子的降链分层

取 $V_m$ 为第二章的有限维不可约模（$m\ge0$），用其降链基 $u_i=f^iu_0$（$0\le i\le m$）。取 $M(\lambda)$ 的基 $v_j=f^jv_0$（$j\ge0$）。在 $T=M(\lambda)\otimes V_m$ 上用大写 $E,F,H$ 表示对角作用，例如 $F=f\otimes1+1\otimes f$。令
$$
z_i=v_0\otimes u_i,\qquad \tau_i=\lambda+m-2i .
$$
初始向量有 $H z_i=\tau_i z_i$，但 $E z_i=i(m-i+1)z_{i-1}$，在 $i=0$ 时取 $E z_0=0$。因此 $z_i$ 往往还不是最高向量；只有把它上面的一层去掉，才被 $E$ 杀死。

**定理 11.1（Verma 滤过）。** 置 $W_{-1}=0$，并对 $0\le r\le m$ 定义
$$
W_r=\operatorname{span}_{\mathbb C}\{F^j z_i:0\le i\le r,\ j\ge0\}.
$$
这些子空间构成子模链 $0=W_{-1}\subset W_0\subset\cdots\subset W_m=T$，且
$$
W_r/W_{r-1}\simeq M(\tau_r).
\tag{11.1}
$$
这种每一层商都是 Verma 模的子模链称为 **Verma 滤过**。

**证明。** $F$ 保持 $W_r$，$H$ 在 $F^jz_i$ 上乘 $\tau_i-2j$。算 $E$ 时不将 $z_i$ 当作最高向量：由三条括号归纳，
$$
[E,F^j]=jF^{j-1}(H-j+1)\qquad(j\ge1).
\tag{11.2}
$$
事实上 $\sum_{k=0}^{j-1}F^k H F^{j-1-k}$ 等于右边，因为 $H F^b=F^b(H-2b)$，而 $\sum_{b=0}^{j-1}2b=j(j-1)$。因此 $EF^jz_i$ 是 $F^{j}Ez_i$ 与 $j(\tau_i-j+1)F^{j-1}z_i$ 之和，两个都在 $W_r$ 中；$j=0$ 时直接用 $Ez_i$。

再核对没有线性关系把某条链截短。固定总降阶 $d\ge0$，权 $\lambda+m-2d$ 的张量积基是
$$
v_{d-i}\otimes u_i,\qquad 0\le i\le\min(m,d).
$$
两个因子的降算子可交换，故二项展开给
$$
F^{d-i}z_i
=\sum_{k=0}^{\min(d-i,m-i)}
 \binom{d-i}{k}v_{d-i-k}\otimes u_{i+k}.
\tag{11.3}
$$
按 $i$ 递增排列，右侧只涉及指标不小于 $i$ 的张量向量，且同指标系数为 $1$。这是一个可逆的三角换基。对每个 $d$ 如此，所有 $F^j z_i$ 便组成 $T$ 的基，特别是 $W_m=T$，并且商 $W_r/W_{r-1}$ 的基恰为 $F^j\bar z_r$（$j\ge0$）。其中 $E\bar z_r=0$；这些基向量满足 (10.1)，故商为所称的 Verma 模。

例如 $m=2,d=2$ 时，三个新基向量是
$$
\begin{aligned}
F^2z_0&=v_2\otimes u_0+2v_1\otimes u_1+v_0\otimes u_2,\\
Fz_1&=v_1\otimes u_1+v_0\otimes u_2,\qquad z_2=v_0\otimes u_2 .
\end{aligned}
$$
三条链的起点分别出现在 $d=0,1,2$；同一权重数可以是三，却不意味着有三个同权最高向量。

## 11.2　何时能把每一层单独拿出来

记 $\Omega_T=H^2+2H+4FE$，$c_i=\tau_i(\tau_i+2)$。第十章说明 $\Omega_T$ 在商 $W_i/W_{i-1}$ 上乘 $c_i$，所以 $\Omega_T-c_i$ 把 $W_i$ 送入 $W_{i-1}$。这些因子可交换，因此 $\prod_{i=0}^m(\Omega_T-c_i)=0$，即使某些 $c_i$ 重复，这个多项式仍然消去整个张量积。

**命题 11.2（无碰撞时分裂）。** 若 $c_0,\ldots,c_m$ 两两不同，则
$$
M(\lambda)\otimes V_m\simeq\bigoplus_{i=0}^m M(\lambda+m-2i).
\tag{11.4}
$$
第 $i$ 个分支正是 $\Omega_T$ 的 $c_i$ 特征子模。对 $m\ge1$，两两不同的条件等价于
$$
\lambda\notin\{-m,-m+1,\ldots,m-2\}.
\tag{11.5}
$$

**证明。** 令 $P_i$ 为把 Lagrange 多项式 $\prod_{j\ne i}(X-c_j)/(c_i-c_j)$ 代入 $\Omega_T$ 得到的算子。它们与模作用交换。这些多项式在所有 $c_j$ 上的取值说明 $P_i^2=P_i$、$P_iP_j=0$（$i\ne j$）且 $\sum_i P_i=I$：每个等式两侧对应的多项式之差都被 $\prod_j(X-c_j)$ 整除，代入 $\Omega_T$ 后为零。所以 $T$ 是像空间的直和。又有 $(\Omega_T-c_i)P_i=0$，且 $P_i$ 在任意 $c_i$ 特征向量上为恒等，因此像就是相应的特征子模。

设非零 $v\in\operatorname{im}P_i$，令 $r$ 为 $v$ 所在的最小滤过层。其非零商像在 $W_r/W_{r-1}$ 上必须同时具有标量 $c_i$ 和 $c_r$，故 $r=i$。这说明投影像包含于 $W_i$ 且与 $W_{i-1}$ 交零。$P_i$ 在第 $i$ 层商上是恒等，所以投影像满射到该商。这给出 (11.4)，无需假设这些无限维分支不可约。

对 $i<j$，$\tau_i\ne\tau_j$，于是
$$
c_i=c_j\iff \tau_i+\tau_j+2=0\iff i+j=\lambda+m+1 .
$$
当 $i,j$ 在 $0,\ldots,m$ 变化且 $i<j$ 时，和恰取得 $1,\ldots,2m-1$：和不超过 $m$ 时用 $i=0$，否则用 $j=m$。故得 (11.5)。若 $m=0$，滤过只有一层，对任意 $\lambda$ 已是 $M(\lambda)$。

**例 11.3（能拆开，但分支未必单纯）。** $\lambda=2,m=1$ 时，$z_0$ 的权是 $3$，$z_1$ 的权是 $1$；$Ez_1=z_0$ 而 $EF z_0=3z_0$，所以 $z_1-\tfrac13Fz_0$ 是权 $1$ 的最高向量。它不仅在商中存在，而且其降链与 $z_0$ 的降链有可逆的三角换基。这给出 $M(3)\oplus M(1)$；第十章说明两个分支都可约。因而 (11.4) 的直和分解不是完全可约性。

## 11.3　两个标量都为零，但算子不为零

取 $\lambda=-1,m=1$。滤过给出
$$
0\longrightarrow M(0)\longrightarrow T
 \longrightarrow M(-2)\longrightarrow0.
\tag{11.6}
$$
两层的 Casimir 都是零，而 $\Omega_T^2=0$。若 (11.6) 分裂，两个直和项上 $\Omega_T$ 都为零，因而它在整个 $T$ 上也应为零。实际上 $Hz_1=-2z_1$、$Ez_1=z_0$，所以
$$
\Omega_T z_1=4Fz_0=4(v_1\otimes u_0+v_0\otimes u_1)\ne0 .
\tag{11.7}
$$
这个式子直接排除了分裂，也表明碰撞后只记录 Casimir 的标量会漏掉它的幂零部分。换一种说法，$EFz_0=H z_0=0$，故 $z_1+aFz_0$ 无论怎么调都被 $E$ 送到 $z_0$，不能把商的最高向量抬成 $T$ 的最高向量。

一般有限维因子与 Verma 模张量积有 Verma 滤过，可与 [Pavel Etingof，MIT 18.757 第 20 讲，推论 20.5](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec20.pdf) 对照。这里的秩一滤过、分裂与上述反例来自显式张量基，没有用到一般的 $\mathcal O$ 范畴结构。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 令 $m=2,\lambda=-\tfrac12$。列出三条 Verma 分支及各自的 Casimir 标量；写出投影到中间分支的算子，并给出总降阶 $d=0,1,2,3$ 处的权重数。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 取 $m=1$ 及任意 $\lambda\ne-1$。在权 $\lambda-1$ 上直接找一个最高向量，要求其在 $W_1/W_0$ 中为 $\bar z_1$。不用 Casimir，证明它和 $z_0$ 的两条降链给出整个张量积的直和。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 取 $m=2$。列出发生碰撞的 $\lambda$ 及成对的滤过指标。对 $\lambda=-1$，写出投影到唯一不碰撞的分支的多项式，并识别该分支。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 对 (11.6) 的 $T$，证明每个模自同态都可唯一写为 $aI+b\Omega_T$（$a,b\in\mathbb C$），并证明 $T$ 不可分解为两个非零子模的直和。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 取 $\lambda=-2,m=2$。证明前两层的短正合列不分裂；算出第三层的 Casimir 标量，并给出一个把这一层分离出来的投影。写出完整张量积作为 $W_1$ 与另一个 Verma 模的直和。

</div>
