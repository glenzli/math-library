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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 令 $p_i=\mathbb E[X_i]$、$U_i=X_i-p_i$。展开
$$
Y=\prod_{i=1}^3(p_i+U_i)
=\sum_{A\subseteq\{1,2,3\}}\left(\prod_{i\notin A}p_i\right)\left(\prod_{i\in A}U_i\right).
$$
每项恰好依赖 $A$ 且沿每个 $i\in A$ 平均为零，故按定理 2.2 的唯一性，三阶交互为 $U_1U_2U_3$。也可直接核对式 (2.2)：$M_B f=(\prod_{i\in B}X_i)(\prod_{i\notin B}p_i)$，以交替符号相加得到 $\prod_i(X_i-p_i)$。低阶项中至少有一个坐标不出现，和三阶项相乘后，沿那个坐标的平均为零，因此不混入。

由独立性，
$$
V_{\{1,2,3\}}=\prod_{i=1}^3p_i(1-p_i)
=\frac29\cdot\frac14\cdot\frac3{16}=\frac1{96}.
$$
输出是发生率 $(1/3)(1/2)(1/4)=1/24$ 的 Bernoulli 变量，所以 $V=(1/24)(23/24)=23/576$。三阶交互份额为 $6/23$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由定义，$T_i-S_i=\sum_{A\ni i,\,|A|\ge2}V_A/V\ge0$。把所有 $T_i$ 加起来，每个非空集合 $A$ 的方差恰重复 $|A|$ 次：
$$
\sum_{i=1}^d T_i=\sum_{A\ne\emptyset}|A|\,\frac{V_A}{V}.
$$
右边是 $1,\ldots,d$ 的加权平均，权重非负且按式 (2.3) 加成 $1$。它等于 $1$ 当且仅当所有 $|A|\ge2$ 的方差为零；它等于 $d$ 当且仅当所有真非空子集的方差为零，也就是全部波动只在依赖全部坐标的交互上。$d=1$ 时两种条件都自动满足，两端重合。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 按式 (2.2)，$M_{-i}f$ 由所有不含 $i$ 的项组成。所以 $f-M_{-i}f=\sum_{A\ni i}f_A$，正交性给出
$$
\|f-M_{-i}f\|_2^2=\sum_{A\ni i}V_A=VT_i.
$$
$V>0$ 时 $T_i=0$ 等价于这个平方范数为零，也就等价于两函数在乘积测度下几乎处处相等。

例如 $X_1,X_2$ 独立均匀于 $[-1,1]$，取 $f(x_1,x_2)=x_2+\mathbf 1_{\{x_1=0\}}$。由于直线 $\{X_1=0\}$ 概率为零，$f(X)=X_2$ 几乎必然成立，$V=1/3>0$，$M_{-1}f=x_2$，故 $T_1=0$。但 $f(0,0)=1$，$f(1/2,0)=0$，这两个点只在第一个坐标不同。这说明结论可以判定给定分布下的方差影响，不是一个逐点恒等式。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 对只保留 $X_2$ 的情况，$X_1$、$X_3$ 都平均为零，因此 $M_{\{2\}}f=0$，$W(\{2\})=0$。保留前两坐标时，$M_{\{1,2\}}f=X_1(1+X_2)$，均值为零，平方期望为 $\mathbb E[X_1^2]\mathbb E[(1+X_2)^2]=2$，故 $W(\{1,2\})=2$。

只重抽 $X_1$ 时，保留项 $X_2X_3$ 抵消，平方差为 $(X_1-X'_1)^2(1+X_2)^2$。第一个因子与第二个独立，且两者期望都为 $2$，故平方差期望为 $4$。原模型三项分别属于三个不同的非空集合且方差各为 $1$，于是 $V=3$、$T_1=4/(2\cdot3)=2/3$。这正好等于原模型中含坐标 $1$ 的两项方差之和除以 $3$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记 $\mathcal A_k$ 为题设允许的函数空间。若某个加数只依赖 $x_B$ 且 $|B|\le k$，式 (2.1) 的投影只要对应 $A\not\subseteq B$，便有一个 $i\in A\setminus B$ 的 $D_i$ 把它消掉。这个加数的 ANOVA 展开因此只有 $A\subseteq B$ 的项。逐项相加得：任意 $g\in\mathcal A_k$ 只含 $|A|\le k$ 的 ANOVA 项。反过来，任意这样的分量之和都符合题设条件，因为每个分量本来只依赖 $x_A$。

令 $f_{\le k}=\sum_{|A|\le k}f_A$。对 $g\in\mathcal A_k$，差 $f_{\le k}-g$ 只有低阶项，而 $f-f_{\le k}$ 只有高阶项，由定理 2.2 两者正交。于是
$$
\|f-g\|_2^2=\sum_{|A|>k}V_A+\|f_{\le k}-g\|_2^2.
$$
最小值在且只在 $g=f_{\le k}$ 几乎处处时达到。$k=0$ 时只允许常数，最优值是总均值；$k=d$ 时可取原响应，误差为零。证明唯一的是近似函数，不是把低阶分量重新组装成各个加数的写法。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** $\frac{d^3}{dx^3}(x^2-1)^3=120x^3-72x$，除以 $2^3\cdot3!=48$ 得 $P_3=(5x^3-3x)/2$。因此
$$
x^3=\tfrac35 P_1(x)+\tfrac25 P_3(x)
=\frac3{5\sqrt3}\ell_1(x)+\frac2{5\sqrt7}\ell_3(x).
$$
没有常数项，由正交性得方差 $3/25+4/175=1/7$。直接核算，$X^3$ 均值为零，由 $\frac12\int_{-1}^1 x^6\,dx=1/7$ 得同一结果。单项式 $x^3$ 却在一次方向上有非零分量，说明不能把原始单项式的次数当作正交展开的次数。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $x^2-1/3=2\ell_2(x)/(3\sqrt5)$，所以
$$
f(X,Z)=\frac1{\sqrt3}\Psi_{(1,0)}(X,Z)
+\frac4{45}\Psi_{(2,2)}(X,Z).
$$
交互项的方差为 $16/2025$、总方差为 $1/3+16/2025=691/2025$，交互份额是 $16/691$。总次数截断到 $2$ 会去掉 $(2,2)$ 项，丢失全部 $16/2025$ 的交互方差。按输入数截断到两个输入时，两项都保留，因为它们的支撑大小分别为一和二，故没有方差损失。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 由内积定义，
$$
c_0=\tfrac12\int_0^1dx=\tfrac12,\quad
c_1=\tfrac{\sqrt3}{2}\int_0^1x\,dx=\tfrac{\sqrt3}{4},\quad
c_2=\tfrac{\sqrt5}{4}\int_0^1(3x^2-1)\,dx=0.
$$
原函数的平方范数是 $1/2$，投影的平方范数为 $1/4+3/16=7/16$，所以正交投影留下的平方误差为 $1/2-7/16=1/16$。函数在零点不连续，但取值有界，所以属于 $L^2(\nu_1)$。定理 3.2 保证 $L^2$ 收敛，不要求响应连续，更不保证在零点附近一致逼近。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 真实方差为 $V^{(N)}+\delta_N$。对应组的被截去方差 $v-v_N$ 在 $0$ 与 $\delta_N$ 之间，所以
$$
\frac{v_N}{V^{(N)}+\delta_N}\le \frac vV
\le \frac{v_N+\delta_N}{V^{(N)}+\delta_N}.
$$
对第一输入的一阶份额，要达到左端，取
$$
f^- = f^{(N)}+\sqrt{\delta_N}\,\Psi_{(0,N+1)};
$$
新增平方范数都在第二输入的单独项。要达到右端，取
$$
f^+ = f^{(N)}+\sqrt{\delta_N}\,\Psi_{(N+1,0)};
$$
新增方差全进第一输入的一阶项。两个新增项都在截断空间的正交补、平均为零，故原截断、均值、缺口都符合题设。这也说明，仅知道总缺口时，一般不能从中恢复每组丢失方差的精确数值。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 把差 $f-\widehat f$ 分成两块：写在 $\Lambda$ 内的是 $\sum_{\alpha\in\Lambda}(c_\alpha-\widehat c_\alpha)\Psi_\alpha$，遗漏在外面的是 $\sum_{\alpha\notin\Lambda}c_\alpha\Psi_\alpha$。两块的指标不相交，故正交；用式 (3.2) 对两块各自求范数平方，得题设两项之和。第一块是系数误差，第二块是没纳入展开的成分。

例如令 $d=1$、$f(x)=x$、$\Lambda=\{0,1\}$。真实的非零系数为 $c_1=1/\sqrt3$，取 $\widehat c_0=0,\widehat c_1=2/\sqrt3$，得到 $\widehat f(x)=2x$。两者方差分别为 $1/3$ 和 $4/3$；没有截断误差，超出的方差完全来自拟合系数取大了。精确截断不会多算总方差，但把这一点用于任意拟合就不成立。

</div>
