# 第十三章　高斯相关的两层天球，角谱在多大阶数变弱

三维功率谱投到球面时，上一章出现了球 Bessel 核。要检验这些归一化和尺度是否合理，最好找一个既能在实空间直接算、又能对许多角阶同时估计的例子。本章用高斯型空间协方差给出这样的检验：薄壳很大时，主要的角阶不是固定的几个，而是随壳半径和空间相关长度之比一起增长。

## 13.1 同半径与异半径都能精确计算

假定空间协方差为 $\mathbb E[\delta(x)\overline{\delta(y)}]=\sigma^2 e^{-|x-y|^2/(2L_c^2)}$，其中 $\sigma>0$、$L_c>0$，后者是相关长度。它与非负的高斯功率谱相容，不需要假设随机场的更高阶联合分布。取半径 $r,s$ 的薄壳，令
$$
\kappa=\frac{rs}{L_c^2}.
$$
因 $\lvert r n-s n'\rvert^2=r^2+s^2-2rs(n\cdot n')$，两壳的角协方差恰是
$$
G_{r,s}(u)=\sigma^2 e^{-(r^2+s^2)/(2L_c^2)}e^{\kappa u},\qquad u=n\cdot n'.
$$
所以 (12.5) 给
$$
C_\ell(r,s)=4\pi\sigma^2 e^{-(r^2+s^2)/(2L_c^2)}\,i_\ell(\kappa),
\qquad
i_\ell(\kappa)=\frac12\int_{-1}^1 e^{\kappa u}P_\ell(u)\,du .
\tag{13.1}
$$
这里 $i_\ell$ 是修正的球 Bessel 函数，不要与上一章的虚数因子 $i^\ell$ 混读。

**命题 13.1（正性与小壳展开）。** 对 $\kappa>0$，$i_\ell(\kappa)>0$。固定 $\ell$ 令 $\kappa\downarrow0$，则
$$
i_\ell(\kappa)
=\frac{\kappa^\ell}{(2\ell+1)!!}\bigl(1+O_\ell(\kappa^2)\bigr),
\tag{13.2}
$$
其中 $(2\ell+1)!!=1\cdot3\cdots(2\ell+1)$。

**证明。** 使用 Rodrigues 公式 $P_\ell(u)=(2^\ell\ell!)^{-1}(d/du)^\ell(u^2-1)^\ell$。分部积分 $\ell$ 次，端点项消失是因为前 $\ell-1$ 阶导在 $\pm1$ 为零；移导的符号与 $(u^2-1)^\ell$ 的符号相消，得到
$$
i_\ell(\kappa)=\frac{\kappa^\ell}{2^{\ell+1}\ell!}
 \int_{-1}^1 e^{\kappa u}(1-u^2)^\ell\,du.
\tag{13.3}
$$
被积式严格正，给正性。为求小 $\kappa$ 主项，将指数展开为 $1+\kappa u+O(\kappa^2)$，奇项为零。设 $I_\ell=\int_{-1}^1(1-u^2)^\ell du$，从 $u(1-u^2)^\ell$ 的导数积分为零，得 $I_\ell=2\ell I_{\ell-1}/(2\ell+1)$，而 $I_0=2$，所以 $I_\ell=2^{\ell+1}\ell!/(2\ell+1)!!$。代回 (13.3) 得 (13.2)。

因此壳乘积很小时，高阶角信息衰减得快；这不是把三维场的高频删掉，而是壳上的角变化幅度小。即便两壳不同，该高斯模型仍给正互谱；上一章说明一般的三维谱不保证这一点。

## 13.2 大壳的可见角阶为什么约为 $r/L_c$

**定理 13.2（大壳的统一多极展开）。** 任取固定 $M>0$。当 $\kappa\to\infty$ 且 $0\le\ell\le M\sqrt{\kappa}$ 时，一致地有
$$
2\kappa e^{-\kappa}i_\ell(\kappa)
=\exp\!\left(-\frac{\ell(\ell+1)}{2\kappa}\right)
  \left(1+O_M(\kappa^{-1/2})\right).
\tag{13.4}
$$
特别若 $\ell/\sqrt\kappa\to t$，左端趋于 $e^{-t^2/2}$。

**证明。** 在 (13.3) 令 $v=\kappa(1-u)$，则 $1-u^2=(2v/\kappa)(1-v/(2\kappa))$，故
$$
2\kappa e^{-\kappa}i_\ell(\kappa)
=\frac1{\ell!}\int_0^{2\kappa}e^{-v}v^\ell
    \left(1-\frac{v}{2\kappa}\right)^\ell\,dv.
$$
这相当于对密度 $e^{-v}v^\ell/\ell!$ 的随机量 $V$ 取平均，若 $V>2\kappa$ 则被积权重取零。由阶乘积分，$\mathbb E V^2=(\ell+1)(\ell+2)$。在 $V\le\kappa$，写 $z=V/(2\kappa)\le1/2$；利用 $0\le-\log(1-z)-z\le z^2$ 得
$$
\big|(1-z)^\ell-e^{-\ell z}\big|\le\ell z^2 .
$$
（例如用 $|e^{-x}-e^{-(x+b)}|\le b$ 对非负 $x,b$。）期望误差至多 $\ell\,\mathbb E V^2/(4\kappa^2)$。对 $V>\kappa$，两权重都在 $[0,1]$，误差总贡献不超过 $\mathbb P(V>\kappa)\le\mathbb E V^2/\kappa^2$。当 $\ell\le M\sqrt\kappa$，合计为 $O_M(\kappa^{-1/2})$。

替代权重可精确积分：
$$
\mathbb E e^{-\ell V/(2\kappa)}
=\left(1+\frac{\ell}{2\kappa}\right)^{-(\ell+1)}.
$$
对其对数展开给 $-\ell(\ell+1)/(2\kappa)+O_M(\kappa^{-1/2})$。且在所设角阶区间，主项指数有一个仅依赖 $M$ 的正下界，故可将先前的加性误差写成 (13.4) 的相对误差。若 $\ell=0$，在有限积分区间内零次幂为一，区间外按零计；上述尾估计仍适用。

将 (13.4) 放回 (13.1)，对于大 $\kappa$ 且角阶处于同一范围，可看出两个分开的衰减因子：
$$
C_\ell(r,s)=\frac{2\pi\sigma^2}{\kappa}
 e^{-(r-s)^2/(2L_c^2)}
 e^{-\ell(\ell+1)/(2\kappa)}
 \left(1+O_M(\kappa^{-1/2})\right).
\tag{13.5}
$$
第一个比较两个壳沿半径错开多少，第二个比较角阶有多大。对同一大壳 $r=s$，$\sqrt\kappa=r/L_c$；这就是角尺度的交叉位置。若只把每个固定的 $\ell$ 送入 $\kappa\to\infty$ 的极限，指数因子都趋于一，便看不出随半径移动的角阶范围。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 直接从积分求 $i_0(\kappa)$ 和两个壳的单极谱 $C_0(r,s)$，说明 $\kappa=0$ 时应如何取值。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 当 $\kappa$ 小，求 $C_1/C_0$、$C_2/C_0$ 的首项。若两壳中的一个正好在原点，谱形应是什么？

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 设 $r/L_c\to\infty$，两壳相隔固定的 $s-r=d L_c$，$d$ 为固定实数，且 $\ell\le M r/L_c$。用 (13.5) 求归一化互谱 $C_\ell(r,s)/\sqrt{C_\ell(r,r)C_\ell(s,s)}$ 的极限。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 对同一壳 $r=s$，让 $\ell=\lfloor t\,r/L_c\rfloor$，$t\ge0$ 固定。求 $C_\ell/C_0$ 在 $r/L_c\to\infty$ 时的极限。哪一个 $t$ 给极限比值一半？

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 由零阶积分微分，给出 $i_1(\kappa)/i_0(\kappa)$ 的闭式，并验证 $\kappa$ 很大时它等于 $1-1/\kappa+O(e^{-2\kappa})$。

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
