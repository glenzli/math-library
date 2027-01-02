# 第一百七十一章 Lattès 轨道的中偏差原理与小斜率大偏差率

上章构造了中心化 Lipschitz 观测的解析对数矩生成率 $\Lambda$，并确定其在零处的二阶导数 $\sigma^2$。中心极限定理的波动尺度为 $\sqrt N$。本章研究介于 $\sqrt N$ 与 $N$ 之间的中偏差尺度，以及小而固定的轨道平均偏差。利用指数矩、倾斜测度下的均值及方差估计，分别证明偏差概率的上界与下界。

## 171.1 中偏差尺度的对数矩生成函数

保持上一章模型，随机初点 $Z\sim\mu$，$f$ 为实 Lipschitz 且 $\mu(f)=0$，$S_N=\sum_{j=0}^{N-1}f(T^jZ)$。先假设 $\sigma^2=\Lambda''(0)>0$。取任意确定正数序列 $a_N$，满足

$$
a_N\to\infty,\qquad a_N/\sqrt N\to0 .
$$

定义中偏差变量 $Y_N=S_N/(\sqrt N\,a_N)$，速度 $v_N=a_N^2$。对任意固定实 $\theta$，令 $t_N=\theta a_N/\sqrt N$，于是

$$
\frac1{v_N}\log\mathbb E e^{v_N\theta Y_N}
=\frac{\log M_N(t_N)}{a_N^2}.
$$

由上章小参数一致展开

$$
\log M_N(t_N)=N\left(\tfrac12\sigma^2t_N^2+O(|t_N|^3)\right)
+B(t_N)+O(\vartheta^N).
$$

除以 $a_N^2$ 后，三次余项为 $O(a_N/\sqrt N)$；由于 $B(t_N)$ 有界且 $a_N^2$ 趋于无穷，相应归一化项趋于零。故

$$
\boxed{\lim_{N\to\infty}\frac1{v_N}
\log\mathbb E e^{v_N\theta Y_N}
=\tfrac12\sigma^2\theta^2,\quad\theta\in\mathbb R.}
$$

此式对任意固定 $\theta$ 成立，因为实际参数 $t_N$ 趋于零，并不需要任意实 $t$ 下的谱隙结论。候选速率函数为二次函数的 Legendre 变换：

$$
I_{\rm mod}(x)=\sup_{\theta\in\mathbb R}[\theta x-\tfrac12\sigma^2\theta^2]
=\frac{x^2}{2\sigma^2}.
$$

下面分别证明闭集上界与开集下界，从而建立一维大偏差原理。

## 171.2 中偏差上界：局部指数估计与指数紧性

对任意 $x\in\mathbb R$、$\epsilon>0$、实 $\theta$，若 $|Y_N-x|\le\epsilon$，则 $\theta Y_N\ge\theta x-|\theta|\epsilon$。指数 Markov 估计及第1节给

$$
\limsup_N v_N^{-1}\log\mathbb P(|Y_N-x|\le\epsilon)
\le -\theta x+|\theta|\epsilon+\tfrac12\sigma^2\theta^2 .
$$

选择 $\theta=x/\sigma^2$，上界即 $-I_{\rm mod}(x)+|x|\epsilon/\sigma^2$。给定任意非空紧集 $K$ 和 $\delta>0$，对每个 $x\in K$ 选择小半径使这个额外项不超过 $\delta$（$x=0$ 时任意）。用这些开邻域覆盖 $K$，取有限子覆盖；其概率总和的归一化对数上界是有限多个上界的最大值，因为 $\log m/v_N\to0$ 对有限 $m$ 成立。故

$$
\limsup_N v_N^{-1}\log\mathbb P(Y_N\in K)
\le-\inf_{x\in K} I_{\rm mod}(x)+\delta .
$$

令 $\delta\downarrow0$，即得紧集上界。对任意 $R>0$，分别取 $\theta=\pm1$ 对两侧应用指数 Markov 不等式，得

$$
\limsup_N v_N^{-1}\log\mathbb P(|Y_N|>R)
\le -R+\sigma^2/2.
$$

上述尾部估计给出指数紧性：当 $R\to\infty$ 时，其上界趋于负无穷。对任意闭集 $F$，将其分为紧集 $F\cap[-R,R]$ 与外部尾集，分别应用紧集上界及尾部估计，再令 $R\to\infty$，得

$$
\boxed{\limsup_N v_N^{-1}\log\mathbb P(Y_N\in F)
\le-\inf_{x\in F}I_{\rm mod}(x).}
$$

若 $F$ 为空集，则约定概率为零、对数为 $-\infty$、空集下确界为 $+\infty$，结论成立。非空闭集的速率下确界有限，因为速率在每个实点均有限。

对任一给定有限实数 $M$，选 $R$ 使 $-R+\sigma^2/2<-M$，即满足指数紧性的定义。闭集上界中的紧集和尾部概率的和，在归一化对数下由两项上界的最大值控制；若截断的紧集为空，第一项按 $-\infty$ 处理。

## 171.3 中偏差下界：移动参数倾斜

给定 $x\in\mathbb R$，选 $\theta=x/\sigma^2$、$t_N=\theta a_N/\sqrt N$。定义移动倾斜概率

$$
d\mu_{N,t_N}=\frac{e^{t_NS_N}}{M_N(t_N)}d\mu.
$$

按上章均值方差公式（小实参数一致），

$$
\begin{aligned}
\mathbb E_{N,t_N}Y_N
&=\frac{N\Lambda'(t_N)+O(1)}{\sqrt N a_N}
=\sigma^2\theta+O(a_N/\sqrt N)+O(1/(\sqrt N a_N))
\to x,\\
\operatorname{Var}_{N,t_N}(Y_N)
&=\frac{N\Lambda''(t_N)+O(1)}{N a_N^2}
=O(a_N^{-2})\longrightarrow0.
\end{aligned}
$$

由 Chebyshev 不等式，对任意固定 $\epsilon>0$，$\mu_{N,t_N}\{|Y_N-x|<\epsilon\}\to1$。利用 Radon–Nikodym 导数恢复原概率，因 $t_NS_N=v_N\theta Y_N$，对事件 $A_\epsilon=\{|Y_N-x|<\epsilon\}$ 有

$$
\begin{aligned}
\mathbb P(A_\epsilon)
&=M_N(t_N)\mathbb E_{N,t_N}
[1_{A_\epsilon}e^{-v_N\theta Y_N}]\\
&\ge M_N(t_N)e^{-v_N(\theta x+|\theta|\epsilon)}\mu_{N,t_N}(A_\epsilon).
\end{aligned}
$$

取对数除以 $v_N$，利用第1节及最后概率趋一，得到

$$
\liminf_N v_N^{-1}\log\mathbb P(A_\epsilon)
\ge-I_{\rm mod}(x)-|\theta|\epsilon.
$$

若 $G$ 是非空开集，任取 $x\in G$ 可令任意充分小的 $A_\epsilon$ 包含于 $\{Y_N\in G\}$。让 $\epsilon\downarrow0$ 后对 $x\in G$ 取上确界，得到

$$
\boxed{\liminf_N v_N^{-1}\log\mathbb P(Y_N\in G)
\ge-\inf_{x\in G}I_{\rm mod}(x).}
$$

空开集的右边为 $-\infty$，不等式也成立。综合第2节，这是速度 $a_N^2$、良好速率函数 $I_{\rm mod}(x)=x^2/(2\sigma^2)$ 的大偏差原理（其下水平集为紧区间）。特别对于 $x>0$，闭半线 $[x,\infty)$ 的上界与开半线 $(x,\infty)$ 的下界相同，故

$$
\lim_N a_N^{-2}\log\mathbb P(S_N\ge x\sqrt N a_N)
=-\frac{x^2}{2\sigma^2},
$$

负侧可同样证明。上述等式给出精确的对数渐近率，而非仅给出集中不等式中的上界。

## 171.4 零方差情形的退化中偏差极限

若 $\sigma^2=0$，第169章给点态 $f=g\circ T-g$，其中 $g$ 有界。于是 $|S_N|\le2\|g\|_\infty$，所以 $Y_N$ 一致趋于零。此时适当的速率函数为

$$
I_{\rm mod}(x)=\begin{cases}0,&x=0,\\+\infty,&x\ne0.\end{cases}
$$

直接验证：闭集若不含零，则在零附近有正距离，足够大 $N$ 时概率为零；若含零，则对数上界至多零。开集若含零，则足够大 $N$ 时概率为一，给下界零；若不含零，则要求的下界为 $-\infty$ 自动成立。因此任一上述 $a_N$ 下也有退化大偏差原理。这里不能把 $1/\sigma^2$ 的公式当成普通有限数值使用。

因此周期轨道和条件所判别的不仅是 Gaussian 极限的退化，还包括所有上述中偏差尺度的退化。

## 171.5 固定但小的轨道平均偏差

现在重新设 $\sigma^2>0$，取上章的实小区间 $(-t_0,t_0)$，缩小使 $\Lambda''(t)>0$，且指数矩及其一、二阶导数的统一估计成立。$\Lambda'$ 严格递增，将该区间映成某开区间 $J$，含零。对 $x\in J$，令 $t(x)$ 为唯一满足 $\Lambda'(t(x))=x$ 的参数，定义局部速率

$$
I_{\rm loc}(x)=t(x)x-\Lambda(t(x)).
$$

其为实解析函数，$I_{\rm loc}(0)=0$，求导得

$$
I_{\rm loc}'(x)=t(x),\qquad
I_{\rm loc}''(x)=\frac1{\Lambda''(t(x))}>0,\qquad
I_{\rm loc}(x)=\frac{x^2}{2\sigma^2}+O(|x|^3)\ (x\to0).
$$

设轨道平均 $A_N=S_N/N$。对固定 $x\in J$、$\epsilon>0$，用 $t=t(x)$ 及指数 Markov，

$$
\limsup_N N^{-1}\log\mathbb P(|A_N-x|\le\epsilon)
\le-I_{\rm loc}(x)+|t|\epsilon.
$$

反向在有限轨道的 $t$ 倾斜概率下，上章均值方差给 $A_N\to x$ 在均方意义成立。恢复原概率，
$\mathbb P(|A_N-x|<\epsilon)\ge M_N(t)e^{-N(tx+|t|\epsilon)}\mu_{N,t}(|A_N-x|<\epsilon)$。
因此

$$
\liminf_N N^{-1}\log\mathbb P(|A_N-x|<\epsilon)
\ge-I_{\rm loc}(x)-|t|\epsilon .
$$

令 $\epsilon\downarrow0$，可得局部对数偏差率：对逐渐缩小的开、闭邻域，其归一化对数概率的上、下极限均趋于 $-I_{\rm loc}(x)$。此结论限于局部速率函数 $I_{\rm loc}$ 所定义的斜率区间，并不涉及所有轨道平均的可能取值。

确切地说，对任意固定内部点 $x\in J$，

$$
\lim_{\epsilon\downarrow0}\liminf_{N\to\infty}N^{-1}\log\mathbb P(|A_N-x|<\epsilon)
=\lim_{\epsilon\downarrow0}\limsup_{N\to\infty}N^{-1}\log\mathbb P(|A_N-x|\le\epsilon)=-I_{\rm loc}(x).
$$

交换开闭邻域而仍取内层的相应上、下极限，结果相同，由事件包含关系及夹逼直接得到。这些是依次取极限的结论，并不声明任意随 $N$ 缩小的邻域均满足同样的渐近式。

## 171.6 小正、负偏差的精确单侧对数极限

若 $x>0$ 且 $x\in J$，则 $t(x)>0$，直接用事件 $A_N\ge x$ 的指数 Markov，

$$
\limsup_N N^{-1}\log\mathbb P(A_N\ge x)\le
\Lambda(t(x))-t(x)x=-I_{\rm loc}(x).
$$

为证下界，选 $x'>x$ 且仍在开区间 $J$ 内。对足够小 $\epsilon>0$，事件 $|A_N-x'|<\epsilon$ 包含于 $A_N\ge x$。由第5节的局部下界，

$$
\liminf_N N^{-1}\log\mathbb P(A_N\ge x)
\ge-I_{\rm loc}(x')-|t(x')|\epsilon.
$$

先令 $\epsilon\downarrow0$，再令 $x'\downarrow x$，解析速率的连续性给下界 $-I_{\rm loc}(x)$。负侧取 $t(x)<0$，使用 $x'<x$ 的近邻同理。因此

$$
\boxed{
\begin{array}{ll}
\displaystyle\lim_N N^{-1}\log\mathbb P(A_N\ge x)=-I_{\rm loc}(x),
&x>0,\ x\in J,\\[2mm]
\displaystyle\lim_N N^{-1}\log\mathbb P(A_N\le x)=-I_{\rm loc}(x),
&x<0,\ x\in J.
\end{array}}
$$

局部偏差速率的二次首项由中心极限定理的渐近方差确定。对 $J$ 外的偏差，全范围的大偏差原理需要额外的谱分析及端点论证；局部谱隙本身不能推出相应结论。

## 习题

<div data-mb-exercise="ch171-ex01">

证明任意 $a_N\to\infty$、$a_N/\sqrt N\to0$ 的中偏差对数矩极限及其二次 Legendre 速率。

</div>

<div data-mb-exercise="ch171-ex02">

用局部指数估计、紧集有限覆盖和指数紧性完整证明中偏差闭集上界。

</div>

<div data-mb-exercise="ch171-ex03">

构造移动参数倾斜概率，证明其均值方差集中并恢复原概率得到中偏差开集下界；再处理零方差退化情形。

</div>

<div data-mb-exercise="ch171-ex04">

证明局部固定偏差的解析率函数、二次首项及局部开闭邻域的对数概率极限。

</div>

<div data-mb-exercise="ch171-ex05">

证明斜率区间中正、负固定偏差的精确单侧对数概率极限，并说明为什么不能由局部解析性推导全部偏差范围的大偏差原理。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十一章)
