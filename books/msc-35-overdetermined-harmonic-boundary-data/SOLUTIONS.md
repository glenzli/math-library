# 习题解答

## 第一章　外圈的两份数据何时相容

<div data-mb-solution="sol-annulus-01-mean-mode" data-mb-for="annulus-01-mean-mode">

**1.1** 两份数据都只有零模态，所以按式 (1.3)，$U(s)=c-sd$，即 $u(r)=c+d\log r$。在 $r=1$ 的值是 $c$，径向导数 $d/r$ 在该处是 $d$。当 $d\ne0$ 时，$\log r$ 在 $r\downarrow0$ 时无界，因而无连续延伸。当 $d=0$ 时，常值函数在圆心连续并且调和。

</div>

<div data-mb-solution="sol-annulus-01-one-sine-mode" data-mb-for="annulus-01-one-sine-mode">

**1.2** 取角向因子 $\sin(n\theta)$，径向因子为

$$
u(r,\theta)=\frac{r^n-r^{-n}}{2n}\sin(n\theta).
$$

因为 $r^n=e^{-ns}$、$r^{-n}=e^{ns}$，系数正好为 $1/(2n)$ 与 $-1/(2n)$，给出两个实径向谐模式。在 $r=1$ 两项相消，径向导数是 $\tfrac12(r^{n-1}+r^{-n-1})\sin(n\theta)$，在 $r=1$ 取 $\sin(n\theta)$。

</div>

<div data-mb-solution="sol-annulus-01-two-normal-signs" data-mb-for="annulus-01-two-normal-signs">

**1.3** 以 $\cos(n\theta)$ 作共同角因子，令径向因子为 $A r^n+B r^{-n}$。外圈的位移给 $A+B=1$，通量给 $n(A-B)=\pm n$。第一组取加号时 $A=1,B=0$，内圈半径 $a=e^{-L}$ 处的振幅为 $a^n$。第二组取减号时 $A=0,B=1$，振幅为 $a^{-n}$。同样的外圈位移，因通量符号相反，分别只留下衰减模态与增长模态。

</div>

<div data-mb-solution="sol-annulus-01-analytic-depth-threshold" data-mb-for="annulus-01-analytic-depth-threshold">

**1.4** 对 $n>0$，有 $g_n=e^{-bn}/2$，所以 $B_n=-e^{-bn}/(4n)$，负频率相同。乘内圈权之后有

$$
e^{nL}B_n=-\frac{e^{n(L-b)}}{4n}.
$$

若 $0<L<b$，这组系数指数衰减，从而快速衰减。若 $L>b$，系数无界。当 $L=b$，只剩 $-1/(4n)$，乘 $(1+n)^2$ 之后无界，所以也不满足快速衰减。精确存在范围是 $0<L<b$。

</div>

<div data-mb-solution="sol-annulus-01-disk-compatibility" data-mb-for="annulus-01-disk-compatibility">

**1.5** 若解在圆心附近有界，每个半径上的 Fourier 系数都由同一个有界常数控制。当 $r\downarrow0$，零模态 $f_0+g_0\log r$ 因此要求 $g_0=0$，每个非零模态 $A_m r^{|m|}+B_m r^{-|m|}$ 要求 $B_m=0$。这正等价于所述条件。

反过来，条件成立时取

$$
u(r,\theta)=f_0+\sum_{m\ne0} f_m r^{|m|}e^{im\theta}.
$$

对正频率，$r^m e^{im\theta}=(x_1+ix_2)^m$，负频率对应共轭单项式。这些都是全平面调和多项式，在闭圆盘上每个固定阶的偏导范数至多按 $|m|$ 的固定幂增长。由于 $f_m$ 快速衰减，各阶导数级数在闭圆盘上一致收敛，给出光滑调和解。其外圈值为 $f$，且径向导数的系数为零频上的零和非零频上的 $|m|f_m=g_m$，所以满足两组数据。

</div>

## 第二章　内圈先验、条件稳定与频率截断

<div data-mb-solution="sol-annulus-02-one-mode-equality" data-mb-for="annulus-02-one-mode-equality">

**2.1** 归一化圆周测度下，$e^{2i\theta}$ 的范数为一。各截面的范数是 $e^{2(s-L)}$，在 $0,L/2,L$ 处依次为 $1/9,1/3,1$。式 (2.1) 在 $s=L/2$ 给出 $\|V(L/2)\|_2\le (1/9)^{1/2}\cdot1^{1/2}=1/3$，正好等于实际值。

</div>

<div data-mb-solution="sol-annulus-02-cutoff-integer-choice" data-mb-for="annulus-02-cutoff-integer-choice">

**2.2** 因 $L^{-1}\log(M/\delta)=5/2$，所以 $N=2$。在 $s=L/3$，保留频率的测量误差项为

$$
e^{2L/3}e^{-5L/2}=e^{-11L/6},
$$

丢弃真频率的误差项为 $e^{-(2+1)(L-L/3)}=e^{-2L}$。两者相加就是所求上界。

</div>

<div data-mb-solution="sol-annulus-02-data-noise-preconditioning" data-mb-for="annulus-02-data-noise-preconditioning">

**2.3** 写 $d_f=\widetilde f-f$、$d_g=\widetilde g-g$。非零频率的增长系数差为 $\tfrac12((d_f)_m-(\mathcal R d_g)_m)$。故 Parseval 和三角不等式给

$$
\|\widetilde B-B\|_{\ell^2}
\le\tfrac12\left(\|d_f-(d_f)_0\|_2
                     +\|\mathcal R d_g\|_2\right).
$$

这是保留 $\mathcal R$ 的版本。去均值是正交投影，$\mathcal R$ 的乘子在非零频率满足 $1/|m|\le1$，在零频率为零。因此这两个算子都不增大 $L^2$ 范数，放大右端到 $\tfrac12(\|d_f\|_2+\|d_g\|_2)$ 即可。

</div>

<div data-mb-solution="sol-annulus-02-inner-endpoint-instability" data-mb-for="annulus-02-inner-endpoint-instability">

**2.4** 对 $U_n(s,\theta)=e^{n(s-L)}e^{in\theta}$，内圈截面的范数恒为 $1$。外圈的 $f$ 与 $g$ 的范数分别为 $e^{-nL}$ 和 $n e^{-nL}$，都趋于零，式 (2.2) 的数据量 $E=2e^{-nL}$ 也趋于零。式 (2.2) 只在 $0<s<L$ 给出正的外圈误差指数。对每个这样固定的 $s$，本例的 $\|U_n(s)\|_2=e^{-n(L-s)}$ 确实趋于零。

</div>

<div data-mb-solution="sol-annulus-02-separate-error-extremizers" data-mb-for="annulus-02-separate-error-extremizers">

**2.5** 首先令真实系数全零，令测量系数仅 $\widetilde B_N=\delta$ 非零。外圈误差恰为 $\delta$，保留频率后截面的误差范数为 $\delta e^{Ns}$，即第一项。再令唯一非零真系数为 $B_{N+1}=M e^{-(N+1)L}$，测量完全准确。内圈的增长范数恰为 $M$，而该频率被截断，结果为零。真实截面范数为 $M e^{-(N+1)(L-s)}$，即第二项。

</div>
