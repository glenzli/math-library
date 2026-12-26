# 第五百五十四章　总变分的割对偶范数：有界散度与最坏融合强度

前面我们从两个方向研究了图上的总变分。一个方向是将标号常数平移后的一范数与总变分比较，得到精确的等周常数；另一个方向是给定一组零总和偏差，寻找恰好可以承载它的最小边容量尺度，从而确定全融合阈值。二者其实是同一个割结构的原始与对偶表现。本章直接由共面积公式证明：零和线性泛函相对于总变分的对偶范数，等于某个子集上的偏差总量与边界权之比的最大值。进一步，我们在逐点偏差有界的情况下寻找最坏可能的融合强度，证明它恰是等周常数的倒数。这样便把一张图的几何分割难度与它抵消大范围不均衡偏差的能力定量连接起来。

## 554.1 常数模掉后的范数

仍设有限连通图 $G$ 至少有两个顶点，边权 $c_e>0$。定义
$$
 \operatorname{TV}(f)=\sum_{\{i,j\}\in E}c_{ij}|f_i-f_j|.
$$
它非负、绝对齐次，并由三角不等式满足次可加性；由于图连通且边权为正，它为零当且仅当 $f$ 为常数。因此 $\operatorname{TV}$ 在商空间 $\mathbb R^V/\operatorname{span}\{\mathbf1\}$ 上是一个范数，表示两个仅差常数的函数看成同一个对象。

零总和向量 $b\in\mathbb R^V$（$\sum_i b_i=0$）恰保证线性函数 $\langle b,f\rangle$ 不因 $f$ 加常数而改变，于是定义它相对于总变分的对偶范数
$$
 \|b\|_{\operatorname{TV}^\ast}
   =\sup_{\operatorname{TV}(f)>0}
       \frac{|\langle b,f\rangle|}{\operatorname{TV}(f)}.
 \tag{554.1}
$$
以下证明上确界有限且由具体指示向量取得。显然 $b=0$ 时该值为零；非零零和向量的情况才有非平凡含义。

## 554.2 对偶范数的精确割公式

**定理 554.1（总变分的割对偶）**　对于零总和向量 $b$，
$$
 \|b\|_{\operatorname{TV}^\ast}
 =\max_{\varnothing\ne S\subsetneq V}
       \frac{|b(S)|}{c(\delta S)}.
 \tag{554.2}
$$

**证明**　记右端为 $\beta$，因连通性及正边权，所有分母正且最大值存在。任取非常数 $f$，将其平移成为 $g=f-\min_i f_i\ge0$。总变分与线性泛函均不改变，因此
$$
 \begin{aligned}
 |\langle b,f\rangle|
 &=|\langle b,g\rangle|
 =\left|\int_0^\infty b(\{i:g_i>t\})\,dt\right|\\
 &\le \int_0^\infty |b(\{i:g_i>t\})|\,dt
 \le \beta\int_0^\infty c(\delta\{i:g_i>t\})\,dt
 =\beta\operatorname{TV}(f).
 \end{aligned}
$$
积分恒等式用有限和逐项展开，最后一步为上一章共面积。空集、全集的 $b(S)$ 与边界权均为零，所以中途的不等式也包含这些情形。故左侧上确界不超过 $\beta$。反之取达到最大值的集合 $S$，令 $f=\mathbf1_S$，则 $\langle b,f\rangle=b(S)$ 且 $\operatorname{TV}(f)=c(\delta S)$，比值正好为 $\beta$。因此两边相等并达到。证毕。

由式（554.2），该范数也满足绝对齐次和三角不等式，因为各集合上的 $|b(S)|$ 都满足这些性质，取最大值继续保持。若 $\beta=0$，从单点集合的比值立刻得到每项 $b_i=0$，故在零和子空间上确实是范数。

另一方面，定理 552.1 已经说明存在边流 $p$ 满足 $D^{\mathsf T}p=b$、$|p_e|\le\lambda c_e$ 当且仅当 $\lambda\ge\beta$。因此这同一个量还具有精确的流表述
$$
 \|b\|_{\operatorname{TV}^\ast}
 =\min_{p:D^{\mathsf T}p=b}\max_{e\in E}\frac{|p_e|}{c_e}.
 \tag{554.3}
$$
最小流存在，因为容量判据在 $\lambda=\beta$ 时已经保证可行。式（554.3）也解释了该对偶范数衡量的是抵消顶点偏差所需的最小最大边负载，而不是总流量的最小化。

## 554.3 逐点有界偏差的最坏情形

给定顶点质量 $m_i>0$，考虑零总和的有界偏差集合
$$
 \mathcal U=\{b\in\mathbb R^V:\sum_i b_i=0,\ |b_i|\le m_i\}.
$$
继续记 $m(S)=\sum_{i\in S}m_i$，并使用第 553 章等周常数
$$
 h=\min_{\varnothing\ne S\subsetneq V}
    \frac{c(\delta S)}{\min(m(S),m(V\setminus S))}.
$$

**定理 554.2（最坏对偶范数与等周倒数）**　对于上述有界偏差集合，
$$
 \max_{b\in\mathcal U}\|b\|_{\operatorname{TV}^\ast}=\frac1h.
 \tag{554.4}
$$

**证明**　对任意集合 $S$，逐点界给 $|b(S)|\le m(S)$；而零总和给 $|b(S)|=|b(V\setminus S)|\le m(V\setminus S)$。所以由式（554.2）
$$
 \|b\|_{\operatorname{TV}^\ast}
 \le\max_{\varnothing\ne S\subsetneq V}
      \frac{\min(m(S),m(V\setminus S))}{c(\delta S)}
 =\frac1h.
$$
为证明达到上界，取实现等周最小值的 $S$，若必要就将它换成补集，使 $m(S)\le m(V\setminus S)$。令
$$
 b_i=
 \begin{cases}
 m_i,&i\in S,\\
 -\gamma m_i,&i\notin S,
 \end{cases}
 \qquad
 \gamma=\frac{m(S)}{m(V\setminus S)}\le1.
$$
偏差总和 $m(S)-\gamma m(V\setminus S)=0$，且各分量绝对值不超过对应质量，故 $b\in\mathcal U$。其截集偏差 $b(S)=m(S)$，因此由式（554.2）
$$
 \|b\|_{\operatorname{TV}^\ast}\ge
  \frac{m(S)}{c(\delta S)}=\frac1h.
$$
故上界可达。证毕。

这一定理可以直接解释第 552 章：若选取观测向量 $y$ 满足 $|y_i-\bar y|\le m_i$，全融合阈值为 $\|y-\bar y\mathbf1\|_{\operatorname{TV}^\ast}$，所以 $\lambda\ge1/h$ 对这整类观测均保证常数最优，而且不可能统一减小该阈值。达到最坏情形的观测可取本身零均值的 $b$。反之若仅有 $|y_i|\le m_i$ 但不要求中心化后的界，则不能直接套用定理 554.2，因为减去平均值可能破坏逐点界。

## 554.4 与加权一范数的精确对偶

对任意实向量 $f$，定义到常数集合的一范数距离
$$
 L(f)=\min_{a}\sum_i m_i|f_i-a|.
$$

**定理 554.3（中位数距离的线性泛函表示）**　对任意 $f$，
$$
 L(f)=\max_{b\in\mathcal U}\langle b,f\rangle.
 \tag{554.5}
$$

**证明**　对任何 $b\in\mathcal U$、常数 $a$，零和性与逐点界给
$$
 \langle b,f\rangle=\sum_i b_i(f_i-a)\le\sum_i m_i|f_i-a|,
$$
故取右侧最小得最大线性泛函值不超过 $L(f)$。为达到等号，取加权中位数 $a$，令 $b_i=m_i$ 对 $f_i>a$ 的点，$b_i=-m_i$ 对 $f_i<a$ 的点。记两组质量分别为 $M_+,M_-$、等于中位数的点组质量为 $M_0=M-M_+-M_-$。中位数性质保证 $M_+,M_-\le M/2$，从而 $|M_+-M_-|\le M_0$（例如 $M_+\ge M_-$ 时等价于 $2M_+\le M$）。若 $M_0>0$，在 $f_i=a$ 的点上令
$$
 b_i=\frac{M_- - M_+}{M_0}\,m_i.
$$
若 $M_0=0$，则 $M_+=M_-=M/2$，原赋值已经零和，不需调整。这样总和为零，绝对值界成立。对所有 $f_i\ne a$，$b_i(f_i-a)=m_i|f_i-a|$；对 $f_i=a$ 的点，两侧均零。因此 $\langle b,f\rangle=L(f)$，取等。证毕。

结合式（554.1）、式（554.4）及式（554.5），对任意非常数 $f$ 有
$$
 L(f)=\max_{b\in\mathcal U}\langle b,f\rangle
 \le \frac{\operatorname{TV}(f)}{h},
$$
且等周割的指示函数使等号达到。这从线性泛函的角度再次恢复上一章的精确一范数变分常数。

## 554.5 习题

<div data-mb-exercise="ch554-ex01">

三点路径单位边权，偏差向量 $b=(2,-1,-1)$。计算其总变分对偶范数，并给出达到上确界的指示向量。

</div>

<div data-mb-exercise="ch554-ex02">

五顶点完全图，边权及点质量均为 1，求逐点绝对偏差不超过 1 且总偏差为零时的最坏全融合阈值。

</div>

<div data-mb-exercise="ch554-ex03">

三个点的质量为 $(2,1,1)$，标号为 $(1,3,5)$。找加权中位数 $a$，构造达到式（554.5）等号的零和有界向量。

</div>

<div data-mb-exercise="ch554-ex04">

两个顶点之间的单条边权为 $c>0$，质量分别为 $m_1,m_2>0$。求 $h$，并构造一个达到最坏对偶范数的偏差向量。

</div>

<div data-mb-exercise="ch554-ex05">

若零和向量 $b,b'$ 满足 $\|b\|_{\operatorname{TV}^\ast}=2$、$\|b'\|_{\operatorname{TV}^\ast}=3$，证明存在边流承载 $2b-b'$ 的散度并满足逐边容量 $7c_e$；并说明这一界为何不一定达到。

</div>
