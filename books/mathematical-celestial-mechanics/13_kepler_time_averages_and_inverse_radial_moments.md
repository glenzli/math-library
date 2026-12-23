# 第十三章　在 Kepler 椭圆上平均，为什么不能均匀取偏近点角

从近心点绕回近心点，半径既经过小值，也经过大值。若在椭圆参数上等间隔取样，看起来很自然，却会错估轨道在各个位置停留的时间。本章先把这个权重写在积分里，再精确求几个在中心势摄动中常出现的平均。半径的平均、半径平方倒数的平均都受偏心率影响，但半径倒数的平均恰好不受影响，原因就在同一个时间权重。

## 13.1 均匀的是平近点角

沿用第十一章的引力参数 $\kappa$、半长轴 $a$、偏心率 $0\le e<1$，置 $s=\sqrt{1-e^2}$。偏近点角为 $\chi$，平近点角 $\ell=\chi-e\sin\chi$，半径 $\rho=a W(\chi)$，其中 $W(\chi)=1-e\cos\chi>0$。无摄动运动中 $\dot\ell=n=\sqrt{\kappa/a^3}$，周期为 $2\pi/n$。因此对任意在轨道半径范围上连续的函数 $F$，周期时间平均为
$$
\langle F(\rho)\rangle_t
 =\frac1{2\pi}\int_0^{2\pi}F(aW(\chi))W(\chi)\,d\chi .
\tag{13.1}
$$
这里将 $dt=d\ell/n$、$d\ell=W(\chi)d\chi$ 先后代入所得。圆轨道时两种角一致地转动，权重为一；非圆时不能把 $W$ 省掉。

例如选择 $F(\rho)=\rho$，要平均的是 $aW^2$，故
$$
\langle\rho\rangle_t=a(1+e^2/2).
$$
余弦的一次平均为零、平方平均为 $1/2$。若只是均匀取 $\chi$ 后直接平均 $\rho$，结果反倒恒为 $a$，可见这不是时间平均。

## 13.2 一个分母积分产生多个逆幂矩

**积分恒等式。** 若 $A>|B|$，则
$$
I_1(A,B)=\frac1{2\pi}\int_0^{2\pi}\frac{d\chi}{A-B\cos\chi}
 =\frac1{\sqrt{A^2-B^2}},
\qquad
I_2(A,B)=\frac1{2\pi}\int_0^{2\pi}\frac{d\chi}{(A-B\cos\chi)^2}
 =\frac{A}{(A^2-B^2)^{3/2}} .
$$

**证明。** 由于积分函数周期，把积分区间换成 $(-\pi,\pi)$，作半角代换 $u=\tan(\chi/2)$。它把 $d\chi/(A-B\cos\chi)$ 变为 $2\,du/[(A-B)+(A+B)u^2]$。分母的两个系数都正；缩放 $u$ 后用 $\int_{\mathbb R}(1+u^2)^{-1}\,du=\pi$ 得第一式。固定 $B$ 并在 $A>|B|$ 内对 $A$ 求导，积分中的分母在任一小邻域都一致远离零，故可移入求导；$I_2=-\partial_A I_1$ 即给第二式。

**逆幂时间平均。** 对 $0\le e<1$ 有
$$
\langle\rho^{-1}\rangle_t=\frac1a,\qquad
\langle\rho^{-2}\rangle_t=\frac1{a^2s},\qquad
\langle\rho^{-3}\rangle_t=\frac1{a^3s^3}.
\tag{13.2}
$$

**证明。** 在 (13.1) 中代入 $F(\rho)=\rho^{-m}$，时间权重恰将 $W^{-m}$ 变成 $W^{1-m}$。当 $m=1$ 时剩常数；当 $m=2,3$ 时，分别取 $I_1(1,e),I_2(1,e)$ 再乘 $a^{-m}$，得到三式。

若固定 $a$ 而让偏心率接近一，前一个逆幂平均依旧为 $1/a$，后两个却发散。近心点处停留很短，能抵消一个 $1/\rho$，并不能抵消所有逆幂的增长。

## 13.3 用作用量写出平均

在第十一章中 $a=\Lambda^2/\kappa$，$s=h/\Lambda$。所以 (13.2) 成为
$$
\langle\rho^{-1}\rangle_t=\frac{\kappa}{\Lambda^2},\qquad
\langle\rho^{-2}\rangle_t=\frac{\kappa^2}{\Lambda^3h},\qquad
\langle\rho^{-3}\rangle_t=\frac{\kappa^3}{\Lambda^3h^3}.
$$
这些式子把「固定半长轴而改变偏心」写作「固定 $\Lambda$ 而改变 $h$」。下一章会用这种偏导数计算近心方向的一阶变化，不能改成固定偏心率的偏导。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 对 $a=4,e=3/5$，求 $\langle\rho\rangle_t$ 与 $\langle1/\rho\rangle_t$。若误将 $\chi$ 均匀平均，后一个数会是多少？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 将 $I_2(A,B)$ 再对 $A$ 求导，推出 $\langle\rho^{-4}\rangle_t$。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 求偏近点角的 $\langle\cos\chi\rangle_t$ 与 $\langle\sin\chi\rangle_t$，再据此核对 $\langle\rho\rangle_t$。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 不用一般的位力定理，只用能量式与 (13.2)，求单位质量动能与势能的时间平均。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 固定 $\Lambda$，求 $\langle\rho^{-2}\rangle_t$、$\langle\rho^{-3}\rangle_t$ 对 $h$ 的偏导数。若固定的改为 $e$ 与 $\kappa$，能否还读成同一偏导？

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
