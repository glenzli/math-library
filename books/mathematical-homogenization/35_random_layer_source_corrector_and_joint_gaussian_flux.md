# 第三十五章　有体源时，同一个随机热阻怎样同时改变温度与端点通量

无体源的随机层给一个普通的 Brownian bridge。一般已知的连续体源使通量随位置变化，各层的随机热阻也不再有同样的温度作用权重。本章从一维确定性边值公式推导温度和通量的联合高斯涨落，求出可直接积分的协方差。由此看到无体源时的极限独立是一种特殊情形，并能用方差函数将一般极限分解成独立的桥成分与端点通量成分。

## 35.1 已知体源只改变一个积分权重

沿用上一章的 $b_n,a_n,R_n,G_n,\mu,\sigma$，但现在设 $f\in C([0,1])$ 是确定性的体源，$F(x)=\int_0^x f(y)dy$，端温仍固定为 $u_0,u_1$，$D=u_1-u_0$。求 $-(a_n u_n')'=f$。采用数学通量 $q_n(x)=a_nu_n'(x)$，由第十章公式，
$$
 q_n(x)=j_n-F(x),\quad
 j_n=\frac{D+\int_0^1 F(y)b_n(y)dy}{R_n(1)},\quad
 u_n(x)=u_0+\int_0^x b_n(y)(j_n-F(y))dy.
 \tag{35.1}
$$
均匀化系数为 $1/\mu$，记
$$
 j=\frac D\mu+\int_0^1F(y)dy,\qquad q(x)=j-F(x),\qquad
 u(x)=u_0+\mu\int_0^x q(y)dy.
 \tag{35.2}
$$

这里 $q$ 是确定的 $C^1$ 函数，且 $\mu\int_0^1 q=D$。由第十一章热阻原函数的一致收敛或第十章的弱星收敛结论，有 $j_n\to j$ 与 $u_n\to u$ 几乎必然一致（常数 $j_n$ 即通常收敛）。

对任意确定的 $g\in C^1([0,1])$ 和 $H\in C([0,1])$ 且 $H(0)=0$，定义
$$
 (\mathcal I_g H)(x)=g(x)H(x)-\int_0^x g'(y)H(y)dy .
 \tag{35.3}
$$
它是从统一范数到统一范数的连续线性映射，因为范数不超过
$(\|g\|_\infty+\|g'\|_{L^1})\|H\|_\infty$。当 $H=G_n$ 是绝对连续函数时，分部积分给 $\mathcal I_gG_n=\sqrt n\int_0^x g(b_n-\mu)$。当 $H=W$ 是 Brownian motion 时，由确定性的 $C^1$ 被积函数的 Itô 分部积分，
$\mathcal I_g W(x)=\int_0^x g(y)dW(y)$（Itô 积分）。这个写法无需对 Brownian motion 求普通导数。

## 35.2 联合正确子的精确极限

**定理 35.1（确定体源下的随机正确子）。** 令
$$
 Z(x)=\sigma\int_0^x q(y)dW(y),\qquad
 V=-Z(1)/\mu,\qquad U(x)=Z(x)-xZ(1).
 \tag{35.4}
$$
在 $\mathbb R\times C([0,1])$ 中，
$$
 \left(\sqrt n(j_n-j),\,\sqrt n(u_n-u)\right)
 \ \Longrightarrow\ (V,U).
 \tag{35.5}
$$
通量函数的极限涨落 $\sqrt n(q_n-q)$ 同时趋于常值过程 $V$。

**证明。** 由两端温差约束 $D=\int_0^1 b_n(j_n-F)$ 与 $D=\mu\int_0^1 q$，相减得
$$
 (j_n-j)R_n(1)=-\int_0^1 (b_n(y)-\mu)q(y)dy .
$$
乘 $\sqrt n$，分部积分与 (35.3) 给
$\sqrt n(j_n-j)=-(\mathcal I_qG_n)(1)/R_n(1)$。对于温度，在 (35.1) 与 (35.2) 之间相减，精确得到
$$
 \sqrt n(u_n(x)-u(x))=(\mathcal I_qG_n)(x)
       -\frac{R_n(x)}{R_n(1)}(\mathcal I_qG_n)(1).
 \tag{35.6}
$$
Donsker 定理与连续映射给 $\mathcal I_qG_n\Longrightarrow\sigma\mathcal I_qW=Z$，联合端点取值也随之收敛。由于 $R_n(x)/R_n(1)\to x$ 几乎必然一致且 $R_n(1)\to\mu>0$，对上述两个连续表达式同时用 Slutsky 定理，得到 (35.5)。而 $q_n-q=j_n-j$ 恒为关于 $x$ 的常值函数，因此通量过程的结论随之成立。证毕。

所有随机过程在证明中都使用温度曲线的统一范数；没有由这种收敛推出梯度也一致收敛。层内导热率的高频波动可能使梯度在有限振幅下仍快速振荡。

## 35.3 一般桥的协方差与独立性条件

令 $Q(x)=\int_0^x q(y)^2dy$。由确定性被积函数的 Itô 等距，$Z$ 为连续零均值高斯过程，协方差
$\operatorname{Cov}(Z(x),Z(y))=\sigma^2 Q(\min(x,y))$。将 (35.4) 展开，得到
$$
 \begin{aligned}
 \operatorname{Var}(V)&=\frac{\sigma^2 Q(1)}{\mu^2},\\
 \operatorname{Cov}(U(x),V)&=-\frac{\sigma^2}{\mu}[Q(x)-xQ(1)],\\
 \operatorname{Cov}(U(x),U(y))
   &=\sigma^2[Q(\min(x,y))-yQ(x)-xQ(y)+xyQ(1)] .
 \end{aligned}
 \tag{35.7}
$$

**命题 35.2（独立性与桥分解）。** 假设 $\sigma>0$ 和 $Q(1)>0$。整个温度正确子 $U$ 与通量正确子 $V$ 独立，当且仅当 $q$ 为常值（也即在当前连续体源条件下 $f\equiv0$）。一般情形下，令
$$
 U_0(x)=Z(x)-\frac{Q(x)}{Q(1)}Z(1);
 $$
则
$$
 U(x)=U_0(x)+\left(\frac{Q(x)}{Q(1)}-x\right)Z(1).
 \tag{35.8}
$$
$U_0$ 与 $Z(1)$ 独立，且其分布为 $\sigma\sqrt{Q(1)}$ 倍标准 Brownian bridge 在时间参数 $Q(x)/Q(1)$ 的取值。

**证明。** $U$ 与 $V$ 共同高斯。由 (35.7)，独立要求 $Q(x)=xQ(1)$ 对所有 $x$ 成立，且此条件也是充分的（有限维高斯独立加过程连续性）。由于 $q$ 连续，此等式对 $x$ 求导给 $q(x)^2=Q(1)>0$，故在连通区间上的 $q$ 只能为某个同号常数。反过来常值 $q$ 使该等式成立。由 $q'= -f$ 可知与 $f\equiv0$ 等价。退化情形 $\sigma=0$ 或 $Q(1)=0$ 时两极限随机量都恒为零，单独处理即可。

对 $U_0$，直接由协方差计算 $\operatorname{Cov}(U_0(x),Z(1))=0$，高斯过程意义下独立。它的协方差为
$\sigma^2[Q(\min(x,y))-Q(x)Q(y)/Q(1)]$。因为 $Q$ 非递减，这与所述时间变换 Brownian bridge 的协方差完全一致；零均值高斯过程由协方差决定有限维分布，连续版本决定在 $C([0,1])$ 上的法则。式 (35.8) 是代数恒等式，证明完成。

**例题 35.3（常值体源、相同端温）。** 取 $f=1,D=0$，则 $j=1/2,q(x)=1/2-x$，
$$
 Q(x)=x/4-x^2/2+x^3/3,\qquad Q(1)=1/12 .
$$
故 $\operatorname{Var}(V)=\sigma^2/(12\mu^2)$。在中点有 $Q(1/2)=1/24$, 与 $xQ(1)$ 相等，因而 $U(1/2)$ 和 $V$ 独立；但在 $x=1/4$，$Q(1/4)-Q(1)/4=1/64\ne0$，所以整个温度过程不与通量独立。只看某一个内点的相关性可能遗漏这样的差别。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 在 $f\equiv0$ 时，利用 (35.2)-(35.4) 恢复第三十四章温度与数学通量的联合极限。说明它与表观导热率极限的关系。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 对 $f(x)=1$、$D=0$，计算 $U(1/2)$ 的方差和 $\operatorname{Cov}(U(1/4),V)$。在 $\sigma>0$ 时说明两个相关性结论。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 对 $f(x)=2$ 且 $D=\mu$，求 $j,q(x),Q(x),\operatorname{Var}(V)$；在 $x=1/2$ 求 $U(x)$ 与 $V$ 的协方差。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 假设 $\sigma>0,Q(1)>0$，由 (35.8) 求 $U(x)$ 在给定 $V=v$ 时的条件期望及条件方差（对 $V$ 几乎处处）。刻画这种条件期望恒为零的情形。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 定义总导热能量 $E_n=\int_0^1 b_nq_n^2$、$E=\mu\int_0^1q^2$。证明 $\sqrt n(E_n-E)$ 依分布收敛到
$\sigma\int_0^1 q^2\,dW-2D\,Z(1)/\mu$。说明平方的剩余项为何趋零。

</div>
