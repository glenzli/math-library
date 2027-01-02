# 第九十二章　双样本 Wasserstein-1 距离的方向极限与矩收敛

第91章研究经验分布与固定目标之间距离的方向极限。在双样本问题中，两侧分布函数都有采样误差，中心化 Wasserstein 距离的极限由两个独立 Gaussian 桥的线性组合决定。本章推导有效样本量尺度、同总体情形的桥简化及两样本中心化距离的前两阶矩收敛。

## 92.1 有效样本量及独立经验过程

设 $(X_i)$ 独立同分布于 $\mu$，$(Y_j)$ 独立同分布于 $\nu$，并假设两个序列相互独立。总体分布函数为 $F,G$，经验分布函数分别为 $F_n,G_m$。两总体都有有限一阶矩，且

$$
J(F)+J(G)<\infty,\quad
n,m\to\infty,\quad\frac{n}{n+m}\to\lambda\in(0,1).
$$

定义有效样本尺度 $a_{n,m}=\sqrt{nm/(n+m)}$、$t_{n,m}=1/a_{n,m}$，记 $D=F-G$，以及

$$
U_{n,m}(x)=\sqrt{\frac{m}{n+m}}\sqrt n(F_n(x)-F(x))
-\sqrt{\frac{n}{n+m}}\sqrt m(G_m(x)-G(x)).
$$

一维运输公式给中心化距离

$$
Z_{n,m}=a_{n,m}(W_1(\mu_n,\nu_m)-W_1(\mu,\nu))
=\int_\mathbb R\psi_{t_{n,m}}(D(x),U_{n,m}(x))dx,
$$

其中 $\psi_t$ 同第91章定义。由于抽样独立，有限维中心极限定理分别应用于两经验过程并结合特征函数乘积分离，得到有限维联合极限。令 $B_1,B_2$ 为独立标准 Brownian 桥，则 $U_{n,m}$ 的有限维极限是

$$
U_\lambda(x)=\sqrt{1-\lambda}B_1(F(x))-\sqrt\lambda B_2(G(x)).
$$

其点态方差

$$
v_\lambda(x)=(1-\lambda)F(x)(1-F(x))+\lambda G(x)(1-G(x)).
$$

这里两个抽样序列独立是关键假设：否则协方差一般包含交叉项，不能直接使用上面独立桥组合。

## 92.2 整体方向极限

独立性给 $\|U_{n,m}(x)\|_2^2=\frac{m}{n+m}F(x)(1-F(x))+\frac{n}{n+m}G(x)(1-G(x))$。于是其 $L^2$ 范数由 $\sqrt{F(1-F)}+\sqrt{G(1-G)}$ 控制；极限桥也满足同一主控。四阶矩由第90章单样本四阶界及 Minkowski 不等式统一控制（系数不超过一，故 $\|U_{n,m}(x)\|_4\le 2\cdot4^{1/4}$）。

因此第91.2节的方向误差证明可原样应用：对固定 $x$ 不相等时，用四阶矩控制 $|U_{n,m}(x)|$ 跨越阈值 $|D(x)|/t_{n,m}$ 的概率和二阶尾；相等时方向误差恰零；再由 $J(F)+J(G)<\infty$ 支配积分，得到

$$
\left\|Z_{n,m}-\int_\mathbb R\psi_0(D(x),U_{n,m}(x))dx\right\|_2\to0.
$$

对固定有限区间，独立性及各经验过程的增量方差界给

$$
\|U_{n,m}(x)-U_{n,m}(x_j)\|_2^2
\le \frac{m}{n+m}(F(x_{j+1})-F(x_j))
+\frac{n}{n+m}(G(x_{j+1})-G(x_j))
$$

当 $x_j\le x<x_{j+1}$。右侧是非负分布增量的凸组合，所有区间求和不超过1；极限 Gaussian 桥同样满足对应的增量界。故第89、91章的阶梯近似误差仍至多 $\sqrt{(b-a)\delta}$。固定网格作方向积分，连续函数映射有限维 Gaussian 向量得分布收敛，然后通过加细网格和统一 $L^2$ 尾部控制推广至全实轴。

综上，

$$
\boxed{
Z_{n,m}\ \Longrightarrow\
Z_\lambda=\int_{\{D\ne0\}}\operatorname{sgn}(D(x))U_\lambda(x)dx
+\int_{\{D=0\}}|U_\lambda(x)|dx .
}
$$

这一推导并不假设 $F,G$ 连续或在不同处有一致正距离。

## 92.3 同总体简化及不同总体正态情形

若 $\mu=\nu$，则 $F=G$，且 $\sqrt{1-\lambda}B_1-\sqrt\lambda B_2$ 是标准 Brownian 桥：它有连续路径、零均值 Gaussian，协方差为两系数平方和乘标准桥协方差，而两系数平方和为一。因此

$$
a_{n,m} W_1(\mu_n,\nu_m)\ \Longrightarrow\ \int_\mathbb R |B(F(x))|dx .
$$

极限分布在同总体情形不依赖比例 $\lambda$，样本量比例仍进入前面的有效尺度。若 $n=m$，尺度为 $\sqrt{n/2}$ 而非 $\sqrt n$，不可漏掉因子。

若 $\int_{\{D=0\}}\sqrt{v_\lambda(x)}dx=0$，则第二项几乎处处为零，剩余线性项是中心 Gaussian。记 $h(x)=\operatorname{sgn}(D(x))\mathbf1_{\{D\ne0\}}$，其方差为

$$
\begin{aligned}
&\int_{\mathbb R^2}h(x)h(y)
\big[(1-\lambda)(F(\min(x,y))-F(x)F(y))\\
&\hspace{9em}+\lambda(G(\min(x,y))-G(x)G(y))\big]\,dx\,dy .
\end{aligned}
$$

独立性解释了两方差的加权相加。协方差绝对可积由第92.2节的尾主控及 Cauchy–Schwarz 保证。若相等集合上的波动不为零，则须保留绝对值项；极限不应默认是中心正态。

## 92.4 一阶和二阶矩收敛

第92.2节的主控给 $|Z_{n,m}|\le\int|U_{n,m}|$，故其 $L^2$ 范数一致有界，能够从分布收敛得到期望收敛。由 Tonelli 及中心 Gaussian 绝对值期望，

$$
\mathbb EZ_{n,m}\longrightarrow
\sqrt{\frac2\pi}\int_{\{F=G\}}\sqrt{v_\lambda(x)}dx.
$$

要处理二阶矩，仍须像第90章一样先截断。令 $Z_{n,m}[a,b]$ 是把有限样本中心化距离积分限制于 $[a,b]$ 的统计量（而不是各测度先截断后重新归一化）。由于 $|\psi_t(D,U_{n,m})|\le|U_{n,m}|$，统一四阶矩上界和 Minkowski 给

$$
\|Z_{n,m}[a,b]\|_4\le 2\cdot4^{1/4}(b-a).
$$

局部统计量分布收敛，且平方均匀可积，故局部二阶矩收敛。再用全空间与截断空间统计量差的统一 $L^2$ 尾界，以及同样的 Gaussian 极限尾界，比较 $L^2$ 范数并放大区间，即得

$$
\mathbb E Z_{n,m}^2\longrightarrow \mathbb EZ_\lambda^2,\qquad
\operatorname{Var}(Z_{n,m})\longrightarrow\operatorname{Var}(Z_\lambda).
$$

同总体时，特别有

$$
a_{n,m}\mathbb E W_1(\mu_n,\nu_m)\longrightarrow
\sqrt{\frac2\pi} J(F).
$$

这些结论是在既定比例和有限尾积分假设下证明的。对于尾积分发散、样本间不独立或样本比例趋向端点的情形，不能将全部结论不加证明地套用。

## 习题

<div data-mb-exercise="ch92-ex01">

严格计算 $U_{n,m}$ 的协方差以及其有限维极限协方差，说明有效尺度系数中为什么 $F$ 的权重是 $1-\lambda$ 而 $G$ 的权重是 $\lambda$。

</div>
<div data-mb-exercise="ch92-ex02">

证明同总体时两个独立桥的线性组合仍是标准 Brownian 桥，并写出 $n=m$ 时 $\sqrt n W_1(\mu_n,\nu_n)$ 的极限（与有效尺度形式比较）。

</div>
<div data-mb-exercise="ch92-ex03">

设两个总体均支撑于 $\{0,2\}$，在零点的概率分别为 $p,q$。求中心化距离的极限，分别讨论 $p=q$ 与 $p\ne q$，给出尺度。

</div>
<div data-mb-exercise="ch92-ex04">

设两总体均为 $[0,1]$ 均匀分布且 $n=m$，计算 $\sqrt n\,\mathbb EW_1(\mu_n,\nu_n)$ 的精确极限常数。

</div>
<div data-mb-exercise="ch92-ex05">

证明局部中心化统计量的平方均匀可积，并利用尾部 $L^2$ 控制推出全空间二阶矩收敛。说明仅知道全空间二阶矩一致有界为何不够。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
