# 第三十三章　磁化在零场消失，为什么斜率仍可能算错

一颗独立自旋的零场磁化率是一。现在从 $N$ 颗独立自旋中划出约 $\sqrt N$ 颗，把它们接成一个铁磁星形。这些自旋在全体中的比例趋零，极限磁化曲线不会因此改变；但它们的总磁化会一起涨落，方差能够达到 $N$ 的量级。这个差别在零点表示中，正是少量重量落在一个发散积分核附近。

## 33.1　极限曲线的斜率是一个逆平方矩

沿用[第三十二章](32_lee_yang_angular_mass_and_spontaneous_magnetization.md)的 $\nu_N\rightharpoonup\nu$，记
$$
       W(\theta)=\frac{1}{\sin^2(\theta/2)}
                 =\frac{2}{1-\cos\theta}\quad(\theta>0),
                  \qquad W(0)=+\infty .
$$
(31.4) 的有限体积结论可写成 $\chi_N(0)=\int W\,d\nu_N$，其中 $|\zeta-1|^2=4\sin^2(\theta/2)$，且有限体系在 $\theta=0$ 没有零点。定义极限磁化相对于零磁化参考点的右割线系数为 $\lim_{h\downarrow0}m(h)/h$，允许它为正无穷。若 $m_+>0$，这不是在右极限磁化值上取导数。

**命题 33.1（极限割线及有限斜率）。** 有
$$
     \lim_{h\downarrow0}\frac{m(h)}{h}=\int W\,d\nu \in[1,+\infty].
 \tag{33.1}
$$
若右端有限，则 $m_+=0$，把 $m(0)$ 定为零后，$m$ 在零的右导数存在，且 $\lim_{h\downarrow0}m'(h)=\int W\,d\nu$。

**证明。** 对 $\theta>0$，$K_{2h}(\theta)/h\to W(\theta)$。在 $\theta=0$ 处 $K_{2h}(0)=\coth h$，除以 $h$ 后趋于正无穷。各被积函数非负，故 Fatou 引理给极限下界；若 $\int W\,d\nu=+\infty$，即得 (33.1)。在有限情形，$\nu(\{0\})=0$，而 $0<h\le1$ 时利用 $\sinh(2h)\le 2h\cosh 2$ 和分母 $\cosh(2h)-\cos\theta\ge1-\cos\theta$，可得 $K_{2h}(\theta)/h\le\cosh 2\,W(\theta)$，应用控制收敛。

为核对正场导数，写 $s=2h$，则
$$
   \frac{\partial}{\partial h}K_{2h}(\theta)
       = 2\frac{1-\cosh s\cos\theta}{(\cosh s-\cos\theta)^2}.
$$
分子绝对值不超过 $2[(1-\cos\theta)+(\cosh s-1)]$，故导数绝对值不超过 $2/(\cosh s-\cos\theta)\le W(\theta)$。对 $\theta>0$，正场导数趋于 $W(\theta)$。用导数界对差商应用控制收敛，先交换正场求导与积分，再取 $h\downarrow0$。$\square$

即使没有自发磁化，(33.1) 也可能无穷大。例如 $A(t)\sim ct^\alpha$ 且 $1<\alpha<2$ 时，磁化的首项是 $h^{\alpha-1}$ 的常数倍，趋零却慢于 $h$。临界角阶数是二：$\theta$ 小时 $W(\theta)$ 近似 $4/\theta^2$，每个缩小一半的角环都可能贡献同阶的倒数矩。

## 33.2　弱收敛何时能穿过这个发散核

**定理 33.2（零场磁化率与近零质量的加权控制）。** 记 $I=\int W\,d\nu$。则
$$
             \liminf_{N\to\infty}\chi_N(0)\ \ge\ I.
 \tag{33.2}
$$
若 $I=+\infty$，有限体积磁化率趋于正无穷。若 $I<\infty$，则 $\chi_N(0)\to I$ 当且仅当
$$
      \lim_{\delta\downarrow0}\limsup_{N\to\infty}
             \int_{[0,\delta]}W(\theta)\,d\nu_N(\theta)=0.
 \tag{33.3}
$$
这个条件控制的是按逆平方核加权的质量，不能用无权的小弧质量趋零代替。

**证明。** 对 $L\ge1$，定义 $W_L=\min(W,L)$，在包括零的整个角区间上连续有界。因此 $\int W_L\,d\nu_N\to\int W_L\,d\nu$。先下极限、再让 $L\to\infty$，由单调收敛得到 (33.2)。若 (33.3) 成立，任给 $\delta>0$ 可取 $L=W(\delta)$，使 $W-W_L$ 只在 $[0,\delta]$ 内为正。因此
$$
  \limsup_N\int W\,d\nu_N
       \le I+\limsup_N\int_{[0,\delta]}W\,d\nu_N ,
$$
继而令 $\delta\downarrow0$，由 (33.2) 即得收敛。反之，若 $\int W\,d\nu_N\to I<\infty$，则
$\lim_N\int(W-W_L)\,d\nu_N=I-\int W_L\,d\nu$。当 $W(\delta)\ge2L$ 时，$[0,\delta]$ 上 $W\le2(W-W_L)$，因而该小区间内的加权质量的上极限至多 $2(I-\int W_L\,d\nu)$。让 $L\to\infty$ 就得到 (33.3)。$\square$

**可检验的充分条件。** 若有 $\varepsilon>0$、$C>0$、$\delta_0\in(0,\pi]$，使得对所有充分大的 $N$ 和 $0<t\le\delta_0$ 都有 $A_N(t)\le C t^{2+\varepsilon}$，则 (33.3) 成立且 $I<\infty$。事实上 $W(\theta)\le\pi^2/\theta^2$，而逐点写出
$$
     \theta^{-2}=\delta^{-2}+\int_\theta^\delta 2t^{-3}\,dt
                 \qquad (0<\theta\le\delta)
$$
再在 $[0,\delta]$ 对 $\nu_N$ 积分、交换非负积分，得到
$$
 \int_{[0,\delta]} W\,d\nu_N
   \le \pi^2\left(\frac{A_N(\delta)}{\delta^2}
           +2\int_0^\delta\frac{A_N(t)}{t^3}\,dt\right)
   \le \pi^2 C(1+2/\varepsilon)\delta^\varepsilon .
 \tag{33.4}
$$
该估计和远离零时的 $W$ 有界性同时给出 $\chi_N(0)$ 的统一有界性；由 (33.2) 得 $I<\infty$。统一缺口也是 (33.3) 的充分条件，但此处没有要求任何有限图的零点完全避开固定圆弧。

## 33.3　一颗星形簇，使斜率相差一个常数

设 $m_N^\ast$ 表示星形簇的顶点数，$1\le m_N^\ast\le N$（这里的星号用于区分簇大小与磁化函数 $m_N(h)$）。簇内每条边有同一个固定无量纲铁磁耦合 $J>0$，其余 $N-m_N^\ast$ 个点孤立。配分多项式分解出因子 $(1+z)^{N-m_N^\ast}$。若 $m_N^\ast/N\to0$，则其余零点对应的总质量至多 $m_N^\ast/N$，所以 $\nu_N\rightharpoonup\delta_\pi$：两个测度在任意有界连续函数上的积分之差绝对值至多 $2(m_N^\ast/N)$ 倍函数上确界范数。由 (32.1) 得 $m(h)=\tanh h$，故 $I=W(\pi)=1$。

直接用实概率来算有限斜率。零场下，星形中心 $\sigma_0$ 等可能取 $\pm1$，给定 $\sigma_0$ 后，各叶自旋独立且 $\mathbb E(\sigma_i\mid\sigma_0)=t\sigma_0$，其中 $t=\tanh J$。星形簇的总磁化 $S$ 因而满足
$$
 \begin{aligned}
 \mathbb E(S\mid\sigma_0)&=[1+(m_N^\ast-1)t]\sigma_0,\\
 \operatorname{Var}(S\mid\sigma_0)&=(m_N^\ast-1)(1-t^2).
 \end{aligned}
$$
对这两个条件量应用总方差公式，加上孤立点的方差，得到
$$
 \begin{aligned}
   \chi_N(0)
    &=\frac{N-m_N^\ast+[1+(m_N^\ast-1)t]^2
                       +(m_N^\ast-1)(1-t^2)}{N}\\
    &=1+\frac{2(m_N^\ast-1)t+(m_N^\ast-1)(m_N^\ast-2)t^2}{N}.
 \end{aligned}
 \tag{33.5}
$$
取 $m_N^\ast=\lfloor\sqrt N\rfloor$，极限为 $1+t^2$，而极限磁化在零的导数仍为一。这给出无发散耦合的真实有限图例子。差别不出在实正场的局部收敛，而在 (33.3) 失效。由于不在 $-1$ 的零点比例至多趋零的 $m_N^\ast/N$，离 $\theta=0$ 一定距离之外的部分不能产生这个额外常数；超过独立自旋的波动必须由接近零场的零点承担。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1（定角度核和正场导数）。** 将 (33.1) 中的 $\nu$ 替换成任意定角度 $\theta_0\in(0,\pi]$ 的原子。核积分的零场斜率是多少？用 $\theta_0=\pi$ 验证它与独立自旋一致；说明 $\theta_0\downarrow0$ 的阶数。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2（二次阈值）。** 对角概率测度取 $A(t)=(t/\pi)^\alpha$，$0\le t\le\pi$，$\alpha>0$。判定 $\int W\,d\nu$ 何时有限；在 $\alpha=2$ 时估计截断积分 $\int_{[\delta,\pi]}W\,d\nu$ 发散的阶数。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3（一个稀薄原子的三个斜率极限）。** 设 $\nu_N=(1-\epsilon_N)\delta_\pi+\epsilon_N\delta_{\theta_N}$，$\epsilon_N\downarrow0$、$0<\theta_N\downarrow0$。在 $\epsilon_N/\theta_N^2$ 分别趋于 $0$、$L\in(0,\infty)$、$+\infty$ 时，求 $\int W\,d\nu_N$ 的极限。不要求这些测度来自铁磁图。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4（星形大小何时达到临界）。** 在 33.3 节的模型取 $m_N^\ast=\lfloor N^\gamma\rfloor$，$0<\gamma<1$。求有限磁化率极限三种情形，并与极限磁化曲线斜率比较。另对簇单独归一化，证明总有一个星形簇零点的角距离至多 $C_J/\sqrt{m_N^\ast}$（可用 $\arcsin x\le\pi x/2$ 和最大值不小于平均值）。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5（用对数补上临界次方）。** 将 (33.4) 的小弧假设改成
$$
           A_N(t)\le\frac{Ct^2}{[1+\log(\delta_0/t)]^{1+\eta}},
        \qquad 0<t\le\delta_0,\quad \eta>0 ,
$$
对所有充分大的 $N$ 一起成立。证明 (33.3)，并指出这个积分估计在 $\eta=0$ 时为什么不够。

</div>
