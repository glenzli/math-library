# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 因为两个输入独立，由式 (1.4)，
$$
\mu=1+4\mathbb E[X]\mathbb E[Z]
=1+4\cdot\frac14\cdot\frac13=\frac43.
$$
由式 (1.1) 和式 (1.2)，固定一个输入时，用另一个输入的边缘概率取平均，得到
$$
m_X(x)=1+\frac43x,\qquad m_Z(z)=1+z.
$$
按定义 1.1 减去总均值，并从响应中扣除总均值和主效应，得到
$$
A(x)=\frac43\left(x-\frac14\right),\quad
B(z)=z-\frac13,\quad
R(x,z)=4\left(x-\frac14\right)\left(z-\frac13\right).
$$

因为 $X^2=X$、$Z^2=Z$，所以
$$
\operatorname{Var}(X)=\frac14-\frac1{16}=\frac3{16},
\qquad
\operatorname{Var}(Z)=\frac13-\frac19=\frac29.
$$
三个分量由命题 1.2 知均值为零。计算 $R$ 的平方期望时，对两个中心化平方用式 (1.4) 分开求期望，得到
$$
V_X=\frac{16}{9}\cdot\frac3{16}=\frac13,\quad
V_Z=\frac29,\quad
V_{XZ}=16\cdot\frac3{16}\cdot\frac29=\frac23.
$$
由命题 1.3，总方差为 $V=1/3+2/9+2/3=11/9$。按定义 1.4，
$$
(S_X,S_Z,S_{XZ})=\left(\frac3{11},\frac2{11},\frac6{11}\right).
$$
虽然响应写成常数加一个乘积，但两个主效应都不为零。固定一个输入后，另一个输入的均值并不是零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 由独立性和式 (1.2)，$m_X(x)=x\mathbb E[Z]=0$，$m_Z(z)=z\mathbb E[X]=0$。由式 (1.4)，$\mu=\mathbb E[X]\mathbb E[Z]=0$。按定义 1.1，$A(x)=0$、$B(z)=0$、$R(x,z)=xz$。由于 $R(X,Z)$ 的均值为零且平方恒为 $1$，$V_X=V_Z=0$，$V_{XZ}=1$。命题 1.3 给出 $V=1$，所以三个指标依次是 $0,0,1$。

固定 $Z=1$，响应就是 $X$，把 $X$ 从 $-1$ 改到 $1$ 会使响应增加 $2$。固定 $Z=-1$ 时，同样的改动使响应减少 $2$。这两种变化在条件平均中正好抵消，因而主效应为零，并不表示在每种背景下改变 $X$ 都没有影响。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 对每个 $z\in\mathcal Z$，都有
$$
\mathbb P(X=x_0,Z=z)=\mathbb P(Z=z)
=\mathbb P(X=x_0)\mathbb P(Z=z).
$$
支持集上没有别的 $x$ 值需要检查，所以式 (1.1) 成立。

记 $\mu=\sum_zq_z f(x_0,z)$。由式 (1.2)，$m_X(x_0)=\mu$，$m_Z(z)=f(x_0,z)$。代入定义 1.1 得
$$
A(x_0)=0,\qquad B(z)=f(x_0,z)-\mu,\qquad R(x_0,z)=0.
$$
因此 $V_X=V_{XZ}=0$，由命题 1.3 得 $V_Z=V$。若 $f(x_0,\cdot)$ 为常值，则 $V=0$，三个归一化指标都无定义。若它不为常值，由于 $\mathcal Z$ 上每个值有正概率，命题 1.3 保证 $V>0$，此时 $(S_X,S_Z,S_{XZ})=(0,1,0)$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 先证第 1 条与第 2 条等价。由命题 1.2，$R(X,Z)$ 的均值为零；再用式 (1.1)，有
$$
V_{XZ}=\sum_{x,z}p_xq_zR(x,z)^2.
$$
如果 $V_{XZ}=0$，由于所有 $p_xq_z$ 都为正，每一格的 $R(x,z)$ 都等于零。由定义 1.1，取 $c=\mu,\ u=A,\ v=B$ 就得到第 2 条。

反过来，若 $f(x,z)=c+u(x)+v(z)$，记 $\bar u=\sum_xp_xu(x)$、$\bar v=\sum_zq_zv(z)$。总均值是 $c+\bar u+\bar v$。由式 (1.1) 和式 (1.2)，行平均是 $c+u(x)+\bar v$，列平均是 $c+\bar u+v(z)$。因此 $A(x)=u(x)-\bar u$、$B(z)=v(z)-\bar v$。这两项加上总均值已等于 $f(x,z)$，所以 $R(x,z)=0$，从而 $V_{XZ}=0$。

再证第 2 条与第 3 条等价。在第 3 条的四项差中代入 $c+u(x)+v(z)$，常数项和每一个只依赖单个输入的项都正负成对抵消。反过来，若第 3 条成立，任取 $x_0\in\mathcal X$、$z_0\in\mathcal Z$ 作为参照值。令 $x'=x_0,\ z'=z_0$，则对每个格子都有
$$
f(x,z)=f(x,z_0)+f(x_0,z)-f(x_0,z_0).
$$
取 $c=f(x_0,z_0)$、$u(x)=f(x,z_0)-c$、$v(z)=f(x_0,z)-c$，便得到第 2 条。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 由定义 1.1，误差可写成
$$
Y-c-u(X)-v(Z)
=(\mu-c)+(A-u)(X)+(B-v)(Z)+R(X,Z).
$$
命题 1.2 和题设的零均值约束保证，右边除常数外的三项均值为零，所以常数与它们相乘后的期望都为零。由于输入独立，式 (1.4) 说明 $(A-u)(X)$ 与 $(B-v)(Z)$ 的乘积期望为零。再把 $h=A-u$、$k=B-v$ 代入式 (1.5)，其余两个混合乘积的期望也为零。因此平方后取期望得到
$$
\begin{aligned}
\mathbb E\bigl[(Y-c-u(X)-v(Z))^2\bigr]
={}&V_{XZ}+(\mu-c)^2\\
&+\sum_xp_x\bigl(A(x)-u(x)\bigr)^2
+\sum_zq_z\bigl(B(z)-v(z)\bigr)^2 .
\end{aligned}
$$
这里用到了命题 1.2 给出的 $\mathbb E[R(X,Z)]=0$，所以剩余项的平方期望就是 $V_{XZ}$。

取 $(c,u,v)=(\mu,A,B)$ 符合零均值约束，并使后面三个非负项全为零，故最小值为 $V_{XZ}$。反过来，若取到这个最小值，则 $(\mu-c)^2=0$，而且两个加权平方和都为零。由于支持集上的每个权重都为正，只能有 $u(x)=A(x)$ 对所有 $x$ 成立、$v(z)=B(z)$ 对所有 $z$ 成立。这就证明了最优近似在所给约束下是唯一的。

</div>
