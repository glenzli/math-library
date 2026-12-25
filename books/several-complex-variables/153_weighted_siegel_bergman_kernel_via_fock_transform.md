# 第一百五十三章　Siegel 上半域的加权 Bergman 核

上一章对 Hardy 空间使用内移边界切片的范数上确界；若把这些切片的平方范数按高度积分，就得到域内的 Bergman 空间。Siegel 上半域的坐标使这种积分完全可计算。借助 Fourier–Fock 分解，我们可以求出加权 Bergman 空间的频率测度、再生核以及对角值的精确幂律，而不必另行寻找复杂的全纯基。

## 153.1　高度积分与频率权重

沿用 $\mathcal U=\{\operatorname{Im}w>|z|^2\}$，记 $r=\operatorname{Im}w-|z|^2$。给实参数 $\alpha>-1$，定义
$$
                A^2_\alpha(\mathcal U)=
                    \left\{F\in\mathcal O(\mathcal U):
                              \|F\|_\alpha^2
                            =\int_{\mathcal U}|F(z,w)|^2 r^\alpha\,dV(z)dV(w)
                                                    <\infty\right\}.
\tag{153.1}
$$
由于 $w=t+i(|z|^2+r)$ 的变量变换在固定 $z$ 时面积 Jacobian 为 $1$，整体 Euclidean 体积就是 $dV(z)\,dt\,dr$；故
$$
                           \|F\|_\alpha^2=\int_0^\infty
                                               r^\alpha\|F_r\|^2\,dr.
\tag{153.2}
$$
若 $F$ 已由上一章 (152.6) 的正频数据构造，则 (152.8) 及 Tonelli 定理给
$$
\begin{aligned}
 \|F\|_\alpha^2
  &=\frac1{2\pi}\int_0^\infty W_\alpha(\lambda)\|g_\lambda\|_z^2\,d\lambda,\\
 W_\alpha(\lambda)&=\int_0^\infty r^\alpha e^{-2\lambda r}\,dr
                                      =\frac{\Gamma(\alpha+1)}
                                                   {(2\lambda)^{\alpha+1}},
                                            \qquad\lambda>0.
\end{aligned}
\tag{153.3}
$$
其中 $\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt$（$s>0$），等式用实变量替换 $t=2\lambda r$。参数 $\alpha>-1$ 保证原点附近积分收敛，正频率保证无穷远收敛。这一权重与 Hardy 范数中无额外频率权重不同；例如 $\alpha=0$ 时 $W_0(\lambda)=(2\lambda)^{-1}$，对小频率数据的要求反而更强。

## 153.2　完整的加权 Fourier–Fock 描述

对任意可测正频数据族 $g_\lambda=e^{-\lambda|z|^2}h_\lambda$，在每个频率 $h_\lambda$ 属于 Fock 空间 $\mathcal F^2_{2\lambda}$，若满足 (153.3) 的积分有限，仍可定义
$$
                    F(z,w)=\frac1{2\pi}\int_0^\infty e^{i\lambda w}
                                                     h_\lambda(z)\,d\lambda .
\tag{153.4}
$$
虽然未必 $\int\|g_\lambda\|_z^2d\lambda<\infty$，上一章的点态 Fock 界 (152.5) 仍适用。对于 $r\ge r_0>0$，用带权 Cauchy–Schwarz，
$$
\begin{aligned}
 \int_0^\infty \lambda^{m/2}e^{-r_0\lambda}\|g_\lambda\|_z\,d\lambda
 &\le \left(\int_0^\infty W_\alpha\|g_\lambda\|_z^2\,d\lambda\right)^{1/2}\\
 &\quad\cdot\left(\int_0^\infty
                   W_\alpha^{-1}\lambda^m e^{-2r_0\lambda}\,d\lambda\right)^{1/2}.
\end{aligned}
$$
后一积分为常数乘 $\int_0^\infty\lambda^{m+\alpha+1}e^{-2r_0\lambda}d\lambda$，有限。因此 (153.4) 在域内紧集上一致绝对收敛，定义全纯函数。对每个 $r>0$，乘子 $e^{-2r\lambda}/W_\alpha(\lambda)$ 在 $\lambda>0$ 上有界（它是正指数幂 $\lambda^{\alpha+1}$ 乘指数衰减），故切片对应的 Fourier 数据 $e^{-r\lambda}g_\lambda$ 平方可积，(152.8) 的计算仍适用。再次由 Tonelli 得到 (153.3)，所以 $F$ 属于 (153.1)，且等距。

反过来若 $F$ 属于 (153.1)，(153.2) 给几乎所有高度 $r>0$ 处切片 $F_r\in L^2$；在每个紧含于 $(0,\infty)$ 的高度区间上，正权 $r^\alpha$ 有正常下界，故 $F_r$ 还属于该区间与边界坐标乘积上的 $L^2$ 空间。于是上一章 (152.3) 的 Fourier 方程仍成立于联合分布中，并可在每个有界频率区间解 $\partial_r(e^{r\lambda}\widehat F_r)=0$，得到对几乎处处 $(r,z,\lambda)$ 有 $\widehat F_r=e^{-r\lambda}g_\lambda$。这里不要求所有高度的弱连续切片；可先得到与 $r$ 无关的局部 $L^2$ 系数，再把各频率区间拼合取一个可测 $g$。在几乎所有高度处，CR 方程及 $L^2$ 条件由第 149 章推出 $\widehat F_r$ 是正频 Fock 模式，故 $g_\lambda$ 也有此性质。Plancherel 与 Tonelli 给 (153.3)，从而数据满足加权条件。由 (153.4) 重建的全纯函数与原函数在几乎所有切片上 $L^2$ 相等，因此在域内几乎处处相等；两者连续全纯，必处处相等。

这证明 (153.1) 与正频 Fock 数据的加权直接积分空间等距对应。下面使用该等距关系导出核。

## 153.3　再生核的积分表达

令域内两点为 $P=(z,w)$、$Q=(\zeta,\eta)$，在数据空间采用对第一变量线性的内积
$$
 \langle g,k\rangle_\alpha
                 =\frac1{2\pi}\int_0^\infty W_\alpha(\lambda)
                                      \langle g_\lambda,k_\lambda\rangle_z\,d\lambda .
$$
Fock 模式空间在无权 $z$ 测度下的再生核为上一章 (149.8) 的 $P_\lambda$，即 $g_\lambda(z)=\langle g_\lambda,P_\lambda(\cdot,z)\rangle_z$。因此 (153.4) 的点评价
$$
             F(P)=\frac1{2\pi}\int_0^\infty
                             e^{i\lambda w+\lambda|z|^2}g_\lambda(z)\,d\lambda
$$
由数据向量
$$
                   k_{P,\lambda}(\zeta)=W_\alpha(\lambda)^{-1}
                             e^{-i\lambda\bar w+\lambda|z|^2}
                                                 P_\lambda(\zeta,z)
\tag{153.5}
$$
表示。这确实属于加权数据空间：Fock 模式核向量的无权范数平方为 $P_\lambda(z,z)=(2\lambda/\pi)^m$，故其加权积分为常数乘
$$
                              \int_0^\infty\lambda^{m+\alpha+1}
                                               e^{-2r(P)\lambda}\,d\lambda
                                                 <\infty .
$$
将 (153.5) 按 (153.4) 还原为域内函数，得到加权 Bergman 再生核 $K_\alpha(Q,P)$。指数中 Gaussian 因子恰相消，整理得
$$
                K_\alpha(Q,P)=\frac1{2\pi}\int_0^\infty
                   \frac{(2\lambda/\pi)^m}{W_\alpha(\lambda)}
                      \exp\big(i\lambda(\eta-\bar w)
                                                +2\lambda\zeta\cdot\bar z\big)\,d\lambda.
\tag{153.6}
$$
事实上 $F(P)=\langle F,K_\alpha(\cdot,P)\rangle_\alpha$ 由等距变换及上述表示立即成立，不只是一项形式积分。

## 153.4　闭式核与对角幂律

设
$$
                         B(Q,P)=-i(\eta-\bar w)-2\zeta\cdot\bar z .
$$
写 $\operatorname{Im}w=|z|^2+r(P)$、$\operatorname{Im}\eta=|\zeta|^2+r(Q)$ 得
$$
                        \operatorname{Re}B(Q,P)
                              =r(Q)+r(P)+|\zeta-z|^2>0 .
$$
将 (153.3) 中的 $W_\alpha$ 代入 (153.6)，利用复 Laplace 积分
$$
 \int_0^\infty \lambda^{m+\alpha+1}e^{-B\lambda}\,d\lambda
                           =\Gamma(m+\alpha+2) B^{-(m+\alpha+2)}.
$$
对正实 $B$，这是 $\Gamma$ 积分换元；对整个右半平面，双方全纯，取 $\log B$ 的右半平面主分支定义幂，由恒等定理延拓。最终得到
$$
            \boxed{K_\alpha(Q,P)=
                  \frac{2^{m+\alpha}\Gamma(m+\alpha+2)}
                       {\pi^{m+1}\Gamma(\alpha+1)}\
                                   B(Q,P)^{-(m+\alpha+2)}.}
\tag{153.7}
$$
式中未省略体积规范：原变量用 Euclidean 测度与 $r^\alpha$ 权重，且 Fourier 逆变换有 $1/(2\pi)$。

在对角 $P=Q$ 上，$B(P,P)=2 r(P)$，得到特别简单的密度幂律
$$
                    K_\alpha(P,P)=
                         \frac{\Gamma(m+\alpha+2)}
                              {4\pi^{m+1}\Gamma(\alpha+1)}
                                           r(P)^{-(m+\alpha+2)}.
\tag{153.8}
$$
例如无权情形 $m=1,\alpha=0$ 时指数为 $3$、对角值为 $1/(2\pi^2 r^3)$。该幂律也与域的各向异性膨胀相符：$(z,w)\mapsto(sz,s^2w)$（$s>0$）使 $r\mapsto s^2r$，实 Jacobian 为 $s^{2m+4}$，权重再贡献 $s^{2\alpha}$，故再生核对角值须按 $s^{-2m-4-2\alpha}$ 缩放，与 (153.8) 完全一致。

## 习题

<div data-mb-exercise="ch153-ex01">

**练习 153.1。** 从高度坐标变换计算 (153.2)，再通过实换元求 $\alpha=0,1,2$ 时的三个频率权重 $W_\alpha$。

</div>

<div data-mb-exercise="ch153-ex02">

**练习 153.2。** 验证 $\operatorname{Re}B(Q,P)=r(P)+r(Q)+|\zeta-z|^2$，并求 $P=Q$ 的 $B$ 值。

</div>

<div data-mb-exercise="ch153-ex03">

**练习 153.3。** 对复维 $3$（$m=2$）的 Siegel 上半域及权重 $\alpha=1$，求 (153.7) 的常数、核指数及对角值的明确公式。

</div>

<div data-mb-exercise="ch153-ex04">

**练习 153.4。** 独立由膨胀 $(z,w)\mapsto(sz,s^2w)$ 的测度缩放和点评价极值，证明加权 Bergman 核对角值的缩放律。

</div>

<div data-mb-exercise="ch153-ex05">

**练习 153.5。** 在 $m=1,\alpha=0$，取 $g_\lambda(z)=\boldsymbol1_{[1,2]}(\lambda)e^{-\lambda|z|^2}$。计算相应全纯函数的加权 Bergman 范数平方，并与前章相同数据的 Hardy 范数比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十三章)
