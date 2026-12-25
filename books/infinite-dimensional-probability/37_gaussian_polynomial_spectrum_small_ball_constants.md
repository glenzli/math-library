# 第三十七章　协方差谱按幂次衰减，整个高斯向量靠近原点的代价有多大

无限维高斯随机元可以写成一列独立的正态坐标，只是每个坐标的尺度都由协方差算子决定。一个容易被忽略的问题是：即使这些尺度的总平方和很小，要求随机元落入半径极小的球内，仍然可能付出非常大的概率代价。第21章已经用布朗谱的显式乘积处理了这个问题。本章不再依赖某个特定的双曲函数恒等式，而从协方差的高阶特征值渐近式出发，直接读出小球概率的对数指数和首项常数。这个方法也解释了有限个低频振型为何不能决定小球概率的首要指数。

## 37.1 范数平方的 Laplace 指数与倾斜后的坐标

取实可分 Hilbert 空间 $H$、正交规范序列 $(e_j)_{j\ge1}$ 和可和的严格正序列 $(\lambda_j)_{j\ge1}$，令
$$
G=\sum_{j\ge1}\sqrt{\lambda_j}Z_j e_j,\qquad
X=\|G\|_H^2=\sum_{j\ge1}\lambda_j Z_j^2,
$$
其中 $Z_j$ 为独立标准正态变量。$\mathbb E X=\sum_j\lambda_j<\infty$，故平方和几乎必然有限，正交级数几乎必然收敛，协方差在各 $e_j$ 上的特征值为 $\lambda_j$。如果有零特征值，可省去对应坐标。本章讨论有无穷多个正特征值的情形。

**命题 37.1（负倾斜下的坐标律）。** 对 $t>0$ 写
$$
\psi(t)=-\log\mathbb E e^{-tX}
       =\frac12\sum_{j\ge1}\log(1+2t\lambda_j).
$$
定义概率律 $d\mathbb P_t=e^{-tX+\psi(t)}d\mathbb P$。在此律下，$G$ 的坐标仍独立，且方差由 $\lambda_j$ 变成 $\lambda_j/(1+2t\lambda_j)$。于是
$$
\mu_t:=\mathbb E_t X=\sum_j\frac{\lambda_j}{1+2t\lambda_j},\qquad
v_t:=\operatorname{Var}_t X=2\sum_j\frac{\lambda_j^2}{(1+2t\lambda_j)^2}.
$$
特别有 $t^2v_t\le t\mu_t$，且 $\psi'(t)=\mu_t$。

**证明。** 对有限正态乘积完成平方，即得变换中的每一个因子 $(1+2t\lambda_j)^{-1/2}$。有界收敛和 $\log(1+2t\lambda_j)\le2t\lambda_j$ 允许取无穷乘积极限。给定有限个坐标事件，在倾斜密度中其余独立坐标的积分恰好与归一化常数的对应因子抵消，故有限维边际是所述独立的正态乘积，确定全部坐标的联合律。直接使用正态平方的一阶和二阶矩得到均值和方差；方差级数收敛，因为 $\sum_j\lambda_j^2<\infty$。最后设 $a_j=2t\lambda_j/(1+2t\lambda_j)\in(0,1)$，则 $t\mu_t=\tfrac12\sum_j a_j$，$t^2v_t=\tfrac12\sum_j a_j^2$，从而得到不等式。逐项求导由 $\sum_j\lambda_j<\infty$ 保证。

## 37.2 幂律特征值给出的积分常数

**引理 37.2。** 假设
$$
\lambda_j\sim c j^{-b},\qquad c>0,\quad b>1,
$$
令 $\alpha=1/b$ 并记
$$
A=\frac{\pi(2c)^{1/b}}{2\sin(\pi/b)}.
$$
当 $t\to\infty$ 时，
$$
\psi(t)\sim A t^\alpha,\qquad
\mu_t\sim A\alpha\,t^{\alpha-1},\qquad
v_t/\mu_t^2\to0.
$$

**证明。** 先计算精确幂律 $\lambda_j=cj^{-b}$：令 $J=(2ct)^{1/b}$，有
$$
\frac{2\psi(t)}J=\frac1J\sum_{j\ge1}\log(1+(j/J)^{-b}),\qquad
\frac{2t\mu_t}J=\frac1J\sum_{j\ge1}\frac1{1+(j/J)^b}.
$$
两个函数在正半轴上非负、单调递减且可积（第一个在零处是对数奇点，两个在无穷处均为 $O(x^{-b})$）。对任一个这样的函数 $f$，右端点 Riemann 和落在 $\int_{1/J}^\infty f(x)\,dx$ 与 $\int_0^\infty f(x)\,dx$ 之间，故均趋于对应积分。分部积分给
$$
\int_0^\infty\log(1+x^{-b})\,dx
=b\int_0^\infty\frac{dx}{1+x^b}.
$$
边界项 $x\log(1+x^{-b})$ 在两端均趋零，因为 $b>1$。用 $z=x^b$ 换元与 Beta 积分、Euler 反射公式得到
$$
\int_0^\infty\frac{dx}{1+x^b}
=\frac1b\int_0^\infty\frac{z^{1/b-1}}{1+z}\,dz
=\frac{\pi}{b\sin(\pi/b)}.
$$
这给出前两个等价关系，并且常数正好满足第二式是第一式形式上求导后的常数。这里第二式已经直接计算，而不是对渐近等价式随意微分。

对于 $\lambda_j/(cj^{-b})\to1$ 的一般情形，固定 $\eta\in(0,1)$，充分靠后的特征值夹在 $(1-\eta)cj^{-b}$ 与 $(1+\eta)cj^{-b}$ 之间。$\log(1+2t\lambda)$ 和 $2t\lambda/(1+2t\lambda)$ 均随 $\lambda$ 增长；有限个前导特征值分别仅贡献 $O(\log t)$ 与 $O(1)$。使用两套幂律的计算并令 $\eta\downarrow0$，得到同样的两个等价关系。最后 $v_t/\mu_t^2\le1/(t\mu_t)\to0$。证毕。

## 37.3 小球指数及其常数

**定理 37.3（幂律谱的对数小球渐近式）。** 在引理37.2的条件下，
$$
-\log\mathbb P(\|G\|_H\le\varepsilon)
\sim D\,\varepsilon^{-2/(b-1)}\qquad(\varepsilon\downarrow0),
$$
其中
$$
D=(1-\alpha)A(A\alpha)^{\alpha/(1-\alpha)}
=(b-1)(A/b)^{b/(b-1)}.
$$
这是对数概率的等价式，不主张概率本身与没有修正因子的指数函数等价。

**证明。** 先用平方半径 $x=\varepsilon^2$。对每个 $t>0$，
$$
\mathbb P(X\le x)\le\exp(tx-\psi(t)).
$$
取 $t_*=(A\alpha/x)^{1/(1-\alpha)}$，此时 $t_*x=A\alpha t_*^\alpha$，引理37.2给
$$
\liminf_{x\downarrow0}x^{\alpha/(1-\alpha)}
     [-\log\mathbb P(X\le x)]\ge D.
$$

为给出反向界，固定 $\delta\in(0,1/2)$，选
$$
t_\delta=\left(\frac{A\alpha}{(1-\delta)x}\right)^{1/(1-\alpha)}.
$$
此时 $\mu_{t_\delta}/x\to1-\delta$，同时 $v_{t_\delta}/x^2\to0$；故 Chebyshev 不等式给 $\mathbb P_{t_\delta}((1-2\delta)x\le X\le x)\to1$。恢复原律的密度下界，得到
$$
\mathbb P(X\le x)\ge
  \exp\big[t_\delta(1-2\delta)x-\psi(t_\delta)\big]\,
  \mathbb P_{t_\delta}((1-2\delta)x\le X\le x).
$$
取负对数后乘 $x^{\alpha/(1-\alpha)}$。最后概率趋一，对该尺度无贡献；令 $C_\delta=(A\alpha/(1-\delta))^{1/(1-\alpha)}$，右边给出的上极限是 $A C_\delta^\alpha-(1-2\delta)C_\delta$。令 $\delta\downarrow0$，其趋于 $D$。两界合并得到平方半径的公式，再换回 $\varepsilon$ 即得结论。证毕。

例如布朗运动与布朗桥的特征值均满足 $\lambda_j\sim\pi^{-2}j^{-2}$，故 $b=2$、$A=1/\sqrt2$、$D=1/8$；这解释了第21章中两种路径共享小能量首要对数常数的原因。对于一般 Hilbert 高斯变量，只要有限个非零特征值被改变而谱尾不动，就保持本定理的 $b,c,D$，但更细的概率渐近项仍可能改变。若协方差谱下降得比任何幂都快，则指数标尺也可能变成对数的幂，下一章将证明这一现象。

## 习题

<div data-mb-exercise="ch37-ex01">

在命题37.1中，把 $\lambda_j$ 取成 $2^{-j}$。计算 $\mathbb E X$、$\operatorname{Var}(X)$ 和 $\psi'(0+)$，并证明在任意 $t>0$ 下 $\operatorname{Var}_t(X)\le\mu_t/t$。

</div>

<div data-mb-exercise="ch37-ex02">

若 $\lambda_j=j^{-2}$，求小球对数渐近常数 $D$。若所有特征值乘以四，再求新的常数并用 $G$ 的整体缩放复核。

</div>

<div data-mb-exercise="ch37-ex03">

若 $\lambda_j\sim c j^{-4}$，求小球对数指数和常数（允许使用 $A$）。用 $\varepsilon$ 和平方半径 $x$ 分别写出公式。

</div>

<div data-mb-exercise="ch37-ex04">

证明改变有限多个正特征值时，Laplace 指数的差在 $t\to\infty$ 时趋于被改变特征值比值的对数和的一半。说明这是比 $O(\log t)$ 更强的结论，但无需由此计算精确小球概率之比。

</div>

<div data-mb-exercise="ch37-ex05">

设 $\lambda_j\sim cj^{-b}$，从命题37.1和引理37.2给出 $v_t/\mu_t^2=O(t^{-1/b})$。若选择倾斜参数使 $\mu_t$ 与 $x$ 同阶，写出相对方差界关于 $x$ 的数量级。

</div>
