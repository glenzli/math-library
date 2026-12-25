# 第三十三章　二维晶格生成树的对数权重为什么出现 Catalan 常数

上一章将有限周期方格的加权生成树数写成 Fourier 本征值乘积，并严格得到每点对数权重积分。现在我们求这个积分的明确表达式：等权时出现 Catalan 常数，异向边权则产生一个简单的一维反正切积分。更有意思的是对边权作导数能得到随机生成树中水平边的计数，而且有限图的变量生成函数从谱乘积直接给出一个 Bernoulli 和的分布，从而可以证明中心极限而不是仅仅计算平均值。

## 33.1 先完成一个角度积分

设 $a,b>0$，延用 (32.7) 的 $h(a,b)$。先用以下对数积分恒等式。对实 $A>B>0$，
$$
 \frac1{2\pi}\int_{-\pi}^\pi \log(A-B\cos y)\,dy
 =\log\left(\frac{A+\sqrt{A^2-B^2}}2\right).
 \tag{33.1}
$$
证明是令 $d=(A+\sqrt{A^2-B^2})/2$、$r=B/(2d)\in(0,1)$，则 $A-B\cos y=d|1-r e^{iy}|^2$。由复对数的幂级数（$r<1$ 一致绝对收敛），$\log|1-r e^{iy}|=-\sum_{j\ge1}r^j\cos(jy)/j$，角平均为零，即得。下面对 $x\ne0$ 应用，上式不必在端点 $A=B$ 处另作除法；遗漏零测度点不影响积分。

由 (32.7)，对固定 $x$，$p(x,y)=A-B\cos y$，$A=2b+2a(1-\cos x)$、$B=2b$。令 $t=\sqrt{a/b}>0$，用双曲函数关系 $\operatorname{arcosh}(1+2z^2)=2\,\operatorname{arsinh}(z)$ 对 $z\ge0$ 成立。故 (33.1) 的右侧为
$$
 \log b+\operatorname{arcosh}(1+(a/b)(1-\cos x))
 =\log b+2\,\operatorname{arsinh}(t|\sin(x/2)|).
$$
积分关于 $x$ 偶对称，再作 $u=x/2$ 换元，获得
$$
 h(a,b)=\log b+\frac4\pi I(t),\qquad
 I(t)=\int_0^{\pi/2}\operatorname{arsinh}(t\sin u)\,du .
 \tag{33.2}
$$

**定理 33.1（异向权的反正切积分）。** 有
$$
 h(a,b)=\log b+\frac4\pi\int_0^{\sqrt{a/b}}\frac{\arctan z}{z}\,dz.
 \tag{33.3}
$$
特别，等权 $a=b=1$ 时 $h(1,1)=4\mathcal G/\pi$，其中
$\mathcal G=\sum_{j=0}^\infty(-1)^j/(2j+1)^2$ 是 Catalan 常数。

**证明。** 对 (33.2) 的 $I(t)$ 求导，常数邻域内被积函数的导数由 $\sin u$ 支配，故
$$
 I'(t)=\int_0^{\pi/2}\frac{\sin u}{\sqrt{1+t^2\sin^2u}}du
       =\int_0^1\frac{dv}{\sqrt{1+t^2-t^2v^2}}
       =\frac{\arctan t}{t}.
$$
最后用 $v=\cos u$ 换元并积分，$\arcsin(t/\sqrt{1+t^2})=\arctan t$ 对 $t>0$ 成立。由于 $I(0)=0$ 且导数在零处趋一，积分得 (33.3)。在 $t=1$ 时，$\int_0^1\arctan z\,dz/z=\mathcal G$：先对任意 $R<1$ 用幂级数得 $\sum (-1)^j R^{2j+1}/(2j+1)^2$，再 $R\uparrow1$，由绝对可和支配及积分连续性得结果。证毕。

该公式虽然形式上选择了 $b$ 作基准，原问题关于水平和竖直交换仍对称。可以用 (33.3) 核对：当 $t>0$ 时
$I(t)-I(1/t)=(\pi/2)\log t$，因为两边关于 $t$ 的导数相同（利用 $\arctan t+\arctan(1/t)=\pi/2$），且在 $t=1$ 取同一值。代入 $t=\sqrt{a/b}$ 即得 $h(a,b)=h(b,a)$。

## 33.2 权重导数也是边计数的期望与方差

在有限的 $N\times N$ 周期方格中，每棵生成树共有 $N^2-1$ 条边。记 $M_N(T)$ 为树 $T$ 的水平边数，对各树指定概率
$$
 \mathbb P(T)=\tau_N(a,b)^{-1} a^{M_N(T)} b^{N^2-1-M_N(T)} .
$$
因此对任意 $z\ge0$（多项式意义下也可延拓到复数），
$$
 \mathbb E z^{M_N}=\frac{\tau_N(za,b)}{\tau_N(a,b)} .
 \tag{33.4}
$$

将 (32.5) 代入，写
$A_j=2(1-\cos(2\pi j/N))$、$B_k=2(1-\cos(2\pi k/N))$。则
$$
 \mathbb E z^{M_N}
 =\prod_{(j,k)\ne(0,0)}
       \left(1-p_{jk}+p_{jk}z\right),\qquad
 p_{jk}=\frac{aA_j}{aA_j+bB_k}.
 \tag{33.5}
$$
因此

**命题 33.2（边数的独立 Bernoulli 表示）。** $M_N$ 与 $N^2-1$ 个相互独立的 Bernoulli 随机变量之和同分布，其成功参数为上述 $p_{jk}\in[0,1]$。特别地
$$
 \mathbb E M_N=\sum p_{jk},\qquad
 \operatorname{Var}(M_N)=\sum p_{jk}(1-p_{jk}).
 \tag{33.6}
$$

**证明。** (33.5) 是有限和的概率生成函数，它恰好也是独立 Bernoulli 随机变量之和的概率生成函数；多项式系数给各个整数点的概率，故分布相同。期望和方差由后者的独立性求得。若 $j=0$ 或 $k=0$，相应参数为零或一，给确定的计数成分，也在同一个公式内。证毕。

这只是总水平边数的分布表示，**不是**说给定随机生成树的实际边指示量相互独立。树约束在各个实际边之间引入关联；谱的乘积结构只允许对总量建立这种表示。

## 33.3 平均边比例与中心极限

**定理 33.3（异向生成树边数极限）。** 固定 $a,b>0$，$t=\sqrt{a/b}$，则
$$
 \lim_{N\to\infty}\frac{\mathbb E M_N}{N^2}
       =\frac2\pi\arctan t,\qquad
 \lim_{N\to\infty}\frac{\operatorname{Var} M_N}{N^2}
       =\frac{t}{\pi(1+t^2)}.
 \tag{33.7}
$$
并且
$$
 \frac{M_N-\mathbb E M_N}{N}
 \ \Longrightarrow\ \mathcal N\!\left(0,\frac{t}{\pi(1+t^2)}\right).
 \tag{33.8}
$$

**证明。** 令 $A(x)=2(1-\cos x),B(y)=2(1-\cos y)$。在角域除原点外，
$p(x,y)=aA(x)/(aA(x)+bB(y))$，它有界且连续（原点定义任意值）；$p(1-p)$ 同样有界，至多 $1/4$。它们均 Riemann 可积，因为仅有一个可能的不连续点。故 (33.6) 下的归一化和趋于其角平均。前者恰是 $\partial_{\log a}h(a,b)$、后者是 $\partial^2_{\log a}h(a,b)$。这一微分积分交换可以用支配求导严格证明：对原点外，$\partial_{\log a}\log(aA+bB)=p$、二阶导数为 $p(1-p)$，在任何参数邻域都分别由 $1$ 和 $1/4$ 支配；积分在参数点已有限（上一章）。由 (33.3)，$\partial_{\log a}t=t/2$，故两次求导依次给
$$
 \frac2\pi\arctan t,\qquad
 \frac2\pi \frac{t}{2(1+t^2)}.
$$
得到 (33.7)。注意此处是直接计算 Riemann 和和积分导数相同的函数，而不是未经论证将每点对数权重的极限与导数交换。

令 $S_N^2=\sum p_{jk}(1-p_{jk})$，由 (33.7) 第二式 $S_N^2/N^2$ 趋于严格正的常数。每个中心化 Bernoulli 项绝对值至多一。对任意 $\varepsilon>0$，当 $N$ 足够大时都小于 $\varepsilon S_N$，故独立三角阵列满足 Lindeberg 条件，可应用 Lindeberg–Feller 中心极限定理得到除以 $S_N$ 的标准正态极限。由 $S_N/N$ 的极限再用 Slutsky，得 (33.8)。证毕。

当 $a=b$ 时，交换对称性意味着有限尺寸就精确有 $\mathbb EM_N=(N^2-1)/2$；但边数方差并不等于 $(N^2-1)/4$，因为谱中 Bernoulli 的参数并非全为 $1/2$。由 (33.7)，方差除以 $N^2$ 的极限为 $1/(2\pi)$。当水平权逐渐增大，极限水平边比例趋近一；这仍是固定正参数再取热力学极限的陈述，若 $a/b$ 随 $N$ 一起变动，需要另外验证均值及方差尺度。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 从 (33.3) 求 $h(\gamma,\gamma)$（$\gamma>0$），验证与第32.4题的缩放关系相容。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 直接求 $N=3,a=b=1$ 的参数 $p_{jk}$ 的各种值与重数，从 Bernoulli 和表示得到水平边数的确切概率分布、均值和方差。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 取 $a/b=3$，求水平边比例与方差每点的极限。在交换 $a,b$ 后两者分别如何改变？

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 对固定 $N\ge3$ 的加权树，证明 $\partial_{\log a}\log\tau_N=\mathbb E M_N$、$\partial_{\log a}^2\log\tau_N=\operatorname{Var}M_N$；再用 (33.5) 的谱乘积独立核对。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 若 $a=b$，证明随机树水平边比例 $M_N/(N^2-1)$ 依概率趋于 $1/2$。利用 (33.8) 给出它的中心化、乘 $N$ 之后的分布极限。

</div>
