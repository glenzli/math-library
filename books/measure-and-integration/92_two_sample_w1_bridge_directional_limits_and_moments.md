# 第九十二章　双样本 Wasserstein-1 距离的方向极限与矩收敛

本章将经验 Wasserstein-1 距离的方向极限推广至两个总体分别独立抽样的比较问题。中心化距离的极限由两个独立布朗桥复合过程的加权差决定。首先建立双样本的有效样本量尺度与联合过程极限，再讨论同总体情形的化简，并证明中心化距离的期望、二阶矩及方差收敛。

## 92.1 双样本的有效样本量与有限维过程极限

设 $(X_i)$ 独立同分布于 $\mu$，$(Y_j)$ 独立同分布于 $\nu$，并假设两个序列相互独立。总体分布函数为 $F,G$，经验分布函数分别为 $F_n,G_m$。两个总体测度均具有有限一阶矩，且

$$
J(F)+J(G)<\infty,\quad
n,m\to\infty,\quad\frac{n}{n+m}\to\lambda\in(0,1).
$$

定义有效样本量的平方根尺度 $a_{n,m}=\sqrt{nm/(n+m)}$、$t_{n,m}=1/a_{n,m}$，记 $D=F-G$，以及

$$
U_{n,m}(x)=\sqrt{\frac{m}{n+m}}\sqrt n(F_n(x)-F(x))
-\sqrt{\frac{n}{n+m}}\sqrt m(G_m(x)-G(x)).
$$

由一维运输距离的分布函数公式可得中心化距离

$$
Z_{n,m}=a_{n,m}(W_1(\mu_n,\nu_m)-W_1(\mu,\nu))
=\int_\mathbb R\psi_{t_{n,m}}(D(x),U_{n,m}(x))dx,
$$

其中 $\psi_t$ 同第91章定义。由于抽样独立，有限维中心极限定理分别应用于两个经验过程，再利用独立性将联合特征函数分解为乘积，得到有限维联合极限。令 $B_1,B_2$ 为独立标准布朗桥，则 $U_{n,m}$ 的有限维极限是

$$
U_\lambda(x)=\sqrt{1-\lambda}B_1(F(x))-\sqrt\lambda B_2(G(x)).
$$

该极限过程的点态方差为

$$
v_\lambda(x)=(1-\lambda)F(x)(1-F(x))+\lambda G(x)(1-G(x)).
$$

两个样本序列的独立性不可省略：否则协方差一般包含交叉项，不能直接使用上面独立桥组合。

## 92.2 双样本方向展开与全空间积分极限

原样本量均趋于无穷，故 $a_{n,m}\to\infty$，$t_{n,m}\to0$；由独立性可得 $\|U_{n,m}(x)\|_2^2=\frac{m}{n+m}F(x)(1-F(x))+\frac{n}{n+m}G(x)(1-G(x))$。于是其 $L^2$ 范数由 $\sqrt{F(1-F)}+\sqrt{G(1-G)}$ 控制；极限桥也满足相同的上界。四阶矩的一致上界由第90章单样本四阶界及 Minkowski 不等式得到（系数不超过一，故 $\|U_{n,m}(x)\|_4\le 2\cdot4^{1/4}$）。

因此第91.2节的方向误差估计仍适用：对固定 $x$，当两个分布函数值不相等时，用四阶矩和第91.1节的不等式控制 $|U_{n,m}(x)|$ 跨越阈值 $|D(x)|/t_{n,m}$ 时的二阶尾部矩；相等时方向误差恰零；再利用 $J(F)+J(G)<\infty$ 对积分应用支配收敛，得到

$$
\left\|Z_{n,m}-\int_\mathbb R\psi_0(D(x),U_{n,m}(x))dx\right\|_2\to0.
$$

对固定有限区间，独立性及各经验过程的增量方差界给

$$
\|U_{n,m}(x)-U_{n,m}(x_j)\|_2^2
\le \frac{m}{n+m}(F(x_{j+1})-F(x_j))
+\frac{n}{n+m}(G(x_{j+1})-G(x_j))
$$

当 $x_j\le x<x_{j+1}$。网格覆盖固定区间。右侧是非负分布增量的凸组合，所有区间求和不超过1；极限高斯桥同样满足相应增量二阶矩界。故第89、91章所用阶梯积分的均方误差仍至多 $\sqrt{(b-a)\delta}$。固定网格的方向积分为有限维经验过程向量的连续函数；有限维高斯极限及连续映射定理给出这些积分的分布收敛，然后令网格宽度趋零并结合统一 $L^2$ 尾部控制推广至全实轴。

综上，

$$
\boxed{
Z_{n,m}\ \Longrightarrow\
Z_\lambda=\int_{\{D\ne0\}}\operatorname{sgn}(D(x))U_\lambda(x)dx
+\int_{\{D=0\}}|U_\lambda(x)|dx .
}
$$

这一推导并不假设 $F,G$ 连续或在不相等区域的绝对差存在一致正下界。

## 92.3 同总体的桥化简与高斯极限的充分条件

若 $\mu=\nu$，则 $F=G$，且 $\sqrt{1-\lambda}B_1-\sqrt\lambda B_2$ 是标准布朗桥：它是具有连续样本路径的中心高斯过程，协方差为两系数平方和乘标准桥协方差，而两系数平方和为一。因此

$$
a_{n,m} W_1(\mu_n,\nu_m)\ \Longrightarrow\ \int_\mathbb R |B(F(x))|dx .
$$

极限分布在同总体情形不依赖比例 $\lambda$，样本量比例仍进入有效样本量尺度。若 $n=m$，尺度为 $\sqrt{n/2}$ 而非 $\sqrt n$，二者相差常数因子。

若 $\int_{\{D=0\}}\sqrt{v_\lambda(x)}dx=0$，则第二项的期望为零，因其非负而几乎必然为零；剩余线性积分由网格线性组合在 $L^2$ 中逼近，故为中心高斯随机变量。记 $h(x)=\operatorname{sgn}(D(x))\mathbf1_{\{D\ne0\}}$，其方差为

$$
\begin{aligned}
&\int_{\mathbb R^2}h(x)h(y)
\big[(1-\lambda)(F(\min(x,y))-F(x)F(y))\\
&\hspace{9em}+\lambda(G(\min(x,y))-G(x)G(y))\big]\,dx\,dy .
\end{aligned}
$$

由独立性得到两个协方差核的加权和。二重积分的被积函数绝对可积由第92.2节的可积上界及 Cauchy–Schwarz 保证。若相等集合上的波动不为零，则须保留绝对值项；不能据此得到中心正态极限。

## 92.4 一阶和二阶矩收敛

第92.2节的可积上界给出 $|Z_{n,m}|\le\int|U_{n,m}|$，故其 $L^2$ 范数一致有界，因而由分布收敛及均匀可积性得到期望收敛。由 Tonelli 及中心高斯随机变量绝对值的期望公式，

$$
\mathbb EZ_{n,m}\longrightarrow
\sqrt{\frac2\pi}\int_{\{F=G\}}\sqrt{v_\lambda(x)}dx.
$$

二阶矩收敛的证明同样先考察有限区间上的统计量。令 $Z_{n,m}[a,b]$ 是将有限样本中心化距离的积分区域限制于 $[a,b]$ 的统计量（而不是各测度先截断后重新归一化）。由于 $|\psi_t(D,U_{n,m})|\le|U_{n,m}|$，由一致的四阶矩上界及 Minkowski 不等式可得

$$
\|Z_{n,m}[a,b]\|_4\le 2\cdot4^{1/4}(b-a).
$$

局部统计量由前述方向近似依分布收敛，且上述四阶矩一致界保证其平方构成均匀可积族，故局部二阶矩收敛。再用全空间与截断空间统计量差的统一 $L^2$ 尾界，以及高斯极限的相同尾界，比较 $L^2$ 范数并逐步扩大积分区间，即得

$$
\mathbb E Z_{n,m}^2\longrightarrow \mathbb EZ_\lambda^2,\qquad
\operatorname{Var}(Z_{n,m})\longrightarrow\operatorname{Var}(Z_\lambda).
$$

同总体时，特别有

$$
a_{n,m}\mathbb E W_1(\mu_n,\nu_m)\longrightarrow
\sqrt{\frac2\pi} J(F).
$$

这些结论是在既定比例和有限尾积分假设下证明的。对于尾积分发散、样本间不独立或样本比例趋向端点的情形，须另行验证相应结论的成立条件。

## 92.5 习题

<div data-mb-exercise="ch92-ex01">

计算 $U_{n,m}$ 的协方差以及其有限维极限协方差，说明有效尺度下 $F$ 的权重是 $1-\lambda$ 而 $G$ 的权重是 $\lambda$。

</div>
<div data-mb-exercise="ch92-ex02">

证明同总体时两个独立桥的线性组合仍是标准布朗桥，并写出 $n=m$ 时 $\sqrt n W_1(\mu_n,\nu_n)$ 的极限（与有效尺度形式比较）。

</div>
<div data-mb-exercise="ch92-ex03">

设两个总体均支撑于 $\{0,2\}$，在零点的概率分别为 $p,q$。求中心化距离的极限，分别讨论 $p=q$ 与 $p\ne q$，给出尺度。

</div>
<div data-mb-exercise="ch92-ex04">

设两总体均为 $[0,1]$ 均匀分布且 $n=m$，计算 $\sqrt n\,\mathbb EW_1(\mu_n,\nu_n)$ 的精确极限常数。

</div>
<div data-mb-exercise="ch92-ex05">

证明局部中心化统计量的平方均匀可积，并利用尾部 $L^2$ 控制推出全空间二阶矩收敛。说明仅知道全空间二阶矩一致有界为何不足以推出二阶矩收敛。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
