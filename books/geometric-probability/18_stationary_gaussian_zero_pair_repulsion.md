# 第十八章　两个零点隔得很近时，为什么成对密度是线性的

两个很近的函数值像同一个随机数，因此它们同时接近零的密度反而会变大。只看这个密度，会误以为高斯曲线容易在很短时间内反复穿过零。真正的二点公式还乘上两个穿越速度的绝对乘积：要沿一小段连续曲线从零回到零，两端速度也被一同压低。我们先算出这两个效应各自的尺度，再看它们怎样净出一条线性的近邻密度。最后用一个有随机高度的正弦波，从其两个根的位置独立核对整条密度以及计数方差。

## 18.1 条件下两种速度仍用同一张协方差表

设 $F$ 是满足第十七章假设的中心平稳高斯三角多项式，$\mathbb T$ 上每处方差归一为一，协方差 $r(u)=\mathbb E[F(0)F(u)]$。它是实偶函数，记 $\lambda=-r''(0)>0$。对 $u\notin\mathbb Z$，$\lvert r(u)\rvert<1$，二点零密度因平稳性只依赖 $u$，写为 $R_2(u)$。以下上标撇号都是对相位差 $u$ 求导。

**命题 18.1（平稳条件速度协方差）。** 条件于 $F(0)=F(u)=0$，两个导数的边际方差均为 $v(u)$，交叉协方差为 $w(u)$，其中
$$
v(u)=\lambda-\frac{r'(u)^2}{1-r(u)^2},
\qquad
w(u)=-r''(u)-\frac{r(u)r'(u)^2}{1-r(u)^2}.
$$
若 $v(u)>0$，设 $\eta=w(u)/v(u)$，则
$$
R_2(u)=\frac{v(u)}{\pi^2\sqrt{1-r(u)^2}}
\left(\sqrt{1-\eta^2}+\eta\arcsin\eta\right).
$$
若 $v(u)=0$，则 $R_2(u)=0$。

**证明。** 值向量的协方差是 $\begin{pmatrix}1&r\\r&1\end{pmatrix}$，导数向量的协方差是 $\begin{pmatrix}\lambda&-r''\\-r''&\lambda\end{pmatrix}$；导数对值的交叉块是 $\begin{pmatrix}0&-r'\\r'&0\end{pmatrix}$。符号来自分别对 $\operatorname{Cov}(F(t),F(s))=r(s-t)$ 的两变量求导。按高斯回归减去交叉块乘值协方差的逆再乘其转置，得到所述 $v,w$。值向量在 $(0,0)$ 的密度为 $(2\pi\sqrt{1-r^2})^{-1}$。

再算两个方差为一、相关系数为 $\eta$ 的中心高斯绝对乘积期望。令 $\alpha=\arccos\eta$，把它们写为 $(L\cos\theta,L\cos(\theta-\alpha))$，其中 $(L,\theta)$ 为二维标准高斯的极坐标，$\theta$ 均匀且和 $L$ 独立，$\mathbb E L^2=2$。因此期望是
$$
\frac1\pi\int_0^{2\pi}|\cos\theta\cos(\theta-\alpha)|\,d\theta.
$$
将相位移 $\alpha/2$ 后，被积函数去绝对值是 $(\cos(2\theta)+\cos\alpha)/2$。它一周期积分为 $\pi\cos\alpha$，两个负区间各长 $\alpha$，在这两个区间的积分合为 $\alpha\cos\alpha-\sin\alpha$。故绝对值积分为 $2\sin\alpha+(\pi-2\alpha)\cos\alpha$，代回给 $(2/\pi)(\sqrt{1-\eta^2}+\eta\arcsin\eta)$。乘上边际方差 $v$ 与值密度，即得公式；$\eta=\pm1$ 按连续性成立。若 $v=0$，两个条件导数都恒为零。

## 18.2 密度发散，却被速度的平方抵消

**定理 18.2（局部线性排斥）。** 若 $\kappa=r^{(4)}(0)>\lambda^2$，则
$$
R_2(u)=\frac{\kappa-\lambda^2}{8\pi\sqrt\lambda}\,|u|+o(|u|)
\qquad (u\to0,\ u\ne0).
$$
这是一条零点对密度的局部结论，不等价于说任意不交区间的零点个数都负相关。

**证明。** 有限阶三角多项式的协方差光滑而偶，故
$$
r(u)=1-\tfrac12\lambda u^2+\tfrac1{24}\kappa u^4+O(u^6).
$$
对其求导得到 $r'=-\lambda u+(\kappa/6)u^3+O(u^5)$、$r''=-\lambda+(\kappa/2)u^2+O(u^4)$。于是
$$
1-r^2=\lambda u^2-(\lambda^2/4+\kappa/12)u^4+O(u^6),\qquad
\frac{(r')^2}{1-r^2}
=\lambda+\tfrac14(\lambda^2-\kappa)u^2+O(u^4).
$$
代入上节，得
$$
v(u)=\tfrac14(\kappa-\lambda^2)u^2+O(u^4),\qquad
w(u)=-\tfrac14(\kappa-\lambda^2)u^2+O(u^4).
$$
因此 $v>0$ 对充分小的非零 $u$ 成立，$\eta\to-1$。上节公式中的括号趋于 $\pi/2$，而 $\sqrt{1-r^2}\sim\sqrt\lambda|u|$，得到所述常数。

若把 $F$ 展成独立的驻波组，每个非零频率的正余弦方差相等，归一后 $r(u)$ 是 $\cos(2\pi j u)$ 的非负加权和（含 $j=0$）。这时 $\lambda$ 与 $\kappa$ 分别是随机量 $(2\pi j)^2$ 的一阶、二阶矩，所以 $\kappa-\lambda^2$ 描述频率平方的离散程度。仅有一个频率时该量为零，而且第十七章已经指出纯谐波的零点对可以集中在固定间距上；不能把线性排斥公式推广到该退化情形。

## 18.3 一条正弦波加随机高度，整条密度可从根算出

**例题 18.3（不借条件速度，直接写零点对）。** 对 $a,b>0$，令
$$
F(t)=a Z_0+b Z_1\cos(2\pi t)+b Z_2\sin(2\pi t),
$$
其中 $Z_0,Z_1,Z_2$ 独立标准正态。求有序零点对在距离 $u=s-t$ 模一处的密度 $R_2(u)$。

**解。** 将 $(Z_1,Z_2)$ 写为振幅 $L$ 和均匀相位 $\Theta$，即 $Z_1=L\cos\Theta,Z_2=L\sin\Theta$。相位与 $L,Z_0$ 独立，$L$ 的密度为 $\ell e^{-\ell^2/2}$。定义 $C=-a Z_0/(b L)$，有两个零点当且仅当 $|C|<1$（边界等号的概率为零）。两个根的相位是 $\Theta\pm\arccos C$，即圆上先后两个有序对的位移为 $u=\arccos C/\pi$ 与 $1-u$。相位均匀使每对的第一坐标在给定 $C$ 时仍均匀。于是只需对有序位移分布作换元。

给定 $L=\ell$，$C$ 的条件密度为 $(b\ell/(a\sqrt{2\pi}))\exp[-\tfrac12(b\ell c/a)^2]$；再用 $L$ 的密度积分，得
$$
f_C(c)=\frac{b}{2a}\left(1+(bc/a)^2\right)^{-3/2}.
$$
这里一维积分可用 $\int_0^\infty \ell^2 e^{-q\ell^2/2}d\ell=\sqrt{\pi/2}\,q^{-3/2}$（$q>0$）核对。两种有序位移因 $C$ 对称贡献相同，各自 Jacobian 为 $\pi\sin(\pi u)$。所以 $0<u<1$ 上，
$$
R_2(u)=\frac{\pi b}{a}\,
\frac{\sin(\pi u)}
{\bigl(1+(b/a)^2\cos^2(\pi u)\bigr)^{3/2}}.
$$
积分 $\int_0^1 R_2(u)du=2\mathbb P(|C|<1)=2b/\sqrt{a^2+b^2}$。最后一项也可直接从 $L$ 的尾概率得到：$\mathbb P(L>|aZ_0|/b)=\mathbb E e^{-(aZ_0/b)^2/2}=b/\sqrt{a^2+b^2}$。因为零点数只能为零或二，阶乘矩和均值恰好相同，这与积分一致；近零时上述密度在 $u$ 处的线性系数也吻合定理 18.2。沿半周期的值 $\pi b/a$ 则可用上一章练习 17.4 的两点条件导数计算核对。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 对例 18.3 的 $a=b$，算归一化的 $r(u)$、$\lambda,\kappa$ 和预测的线性系数，再用例题显式密度的极限核对。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对例 18.3 取 $a=\sqrt3,b=1$。求零点计数的均值、方差和二阶阶乘矩，并说明具有相同均值的 Poisson 计数在哪些矩上恰巧相同，在哪个事件上概率仍明显不同。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 若某个 $u$ 满足 $r(u)=r'(u)=r''(u)=0$，证明 $R_2(u)$ 正好等于一阶密度的平方。对 $r(u)=\cos^4(\pi u)$，核对在 $u=1/2$ 的数值。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 在定理 18.2 的假设下，令 $M_h$ 为圆周距离小于 $h$ 的有序不同零点对个数，其中 $0<h<1/2$。给出 $\mathbb E M_h$ 的首项，并利用每个无序对对应两次有序计数，界定至少出现一对的概率。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 在例 18.3 中让 $a/b\downarrow0$。证明二点的有序位移密度作为有限测度弱趋于 $2\delta_{1/2}$。解释这与没有随机高度时的退化二点值怎样吻合。

</div>
