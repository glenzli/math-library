# 第一章　二次项怎样积累出另一个频率

把具有同一频率的场振幅按传播距离分段记下。每一小段都可能给二倍频添上一小份振幅。若这些小份的相位始终一致，累积幅度就会沿距离增长；若相位快速改变，前后不同位置的贡献可能互相抵消。先把两种相位写进同一个积分，再问把基频振幅冻结时，会产生多大的近似误差。

## 1.1 选择两个频率和一个失配量

设传播坐标为 $z$，载频以 $\omega>0$ 和 $2\omega$ 标识，载波数为 $k_1,k_2$。记两种波的复包络为 $a(z),b(z)$。若实场含 $a e^{i(k_1z-\omega t)}$ 与 $b e^{i(k_2z-2\omega t)}$ 及其共轭，场的平方包含 $a^2e^{i(2k_1z-2\omega t)}$ 和 $2\overline a b e^{i((k_2-k_1)z-\omega t)}$。前者在二倍频方向提供源，后者能反馈到基频。其相对于两个载波的失配指数分别为 $e^{i\delta z}$、$e^{-i\delta z}$，其中 $\delta=2k_1-k_2$。

从这里开始，采用由这两个项驱动、其余频率忽略的无损模型。选择包络归一化与实耦合 $\kappa>0$，令
$$
a'=-i\kappa\,\overline a b\,e^{-i\delta z},\qquad
b'=-\frac{i\kappa}{2}a^2 e^{i\delta z},
$$
其中撇号表示对 $z$ 求导。以下的转换率按照这个模型中保存的总量计量。二倍频项的权重来自模型所选的归一化。

**命题 1.1（两模守恒量）。** 任意解满足 $|a(z)|^2+2|b(z)|^2=N$，其中 $N$ 由初值决定。给定任意初值，解在全部有限传播距离上存在。

**证明。** 记 $X=\overline a^{\,2} b e^{-i\delta z}$。由 $(|a|^2)'=2\operatorname{Re}(\overline a a')$ 得 $(|a|^2)'=2\kappa\operatorname{Im}X$。同样 $(2|b|^2)'=2\kappa\operatorname{Im}(\overline X)=-2\kappa\operatorname{Im}X$，相加为零。右侧在四个实变量上光滑并对任何有限 $z$ 局部 Lipschitz，给出唯一局部解。守恒量将两振幅限制在固定的有限球内；在每个有限的 $z$ 区间，右侧有统一有界。这使有限端点处的解有极限，可以从该极限继续局部求解，故没有有限距离爆破。$\square$

## 1.2 冻结基频时的相干积分

从 $a(0)=a_0$、$b(0)=0$ 出发，定义固定基频的近似，只在二倍频方程中把 $a(z)$ 换为 $a_0$，得到
$$
b_{\rm fix}(z)=-\frac{i\kappa}{2}a_0^2 \int_0^z e^{i\delta s}\,\mathrm ds.
$$
对 $\delta\ne0$，积分为 $(e^{i\delta z}-1)/(i\delta)$；对 $\delta=0$，积分为 $z$。合为
$$
|b_{\rm fix}(z)|^2=
\frac{\kappa^2|a_0|^4 z^2}{4}\operatorname{sinc}^2(\delta z/2),\qquad
\operatorname{sinc}(u)=\frac{\sin u}{u},\quad\operatorname{sinc}(0)=1.
$$
在相位匹配 $\delta=0$ 下，振幅的模在固定基频模型中沿距离线性增长。失配不为零时，积分在 $\delta z$ 是非零整倍 $2\pi$ 的位置恰好抵消。

## 1.3 近似在短距离有可计算的误差

**命题 1.2（固定基频的短距离误差）。** 记 $A=|a_0|$。对完整两模模型的上述初值与任意 $z\ge0$，
$$
|a(z)-a_0|\le\frac{\kappa^2 A^3z^2}{4},\qquad
|b(z)-b_{\rm fix}(z)|\le\frac{\kappa^3 A^4z^3}{12}.
$$

**证明。** 守恒量为 $A^2$，尤其 $|a(s)|\le A$。从 $b(0)=0$ 积分第二条方程，得 $|b(s)|\le\kappa A^2s/2$。用这一界积分第一条方程，
$$
|a(z)-a_0|\le\kappa A \int_0^z \frac{\kappa A^2s}{2}\,\mathrm ds=\frac{\kappa^2A^3z^2}{4}.
$$
对二倍频方程的积分表达相减，差值的模至多为 $\frac\kappa2\int_0^z|a(s)^2-a_0^2|\,\mathrm ds$。因 $|a(s)+a_0|\le2A$，代入上一界并积分得 $\kappa^3 A^4z^3/12$。$\square$

误差界可以在 $\delta$ 的任意取值下使用，因为失配指数的模恒为 $1$。若传播距离足够长，固定基频的匹配解会让 $2|b_{\rm fix}|^2$ 超过 $A^2$，违反完整模型允许的转换界。下一章将保留基频随距离的变化。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 展开两种复载波及其共轭的平方，写出频率为 $\omega$ 与 $2\omega$ 的两项。为什么它们相对于各自载波的失配指数符号相反？

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 取 $a_0=2$、$\kappa=1/2$、$\delta=0$。求固定基频时的 $b_{\rm fix}(z)$，并求该模型第一次达到 $2|b_{\rm fix}(z)|^2=A^2$ 的非负距离。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 设 $\delta=3$ 且 $a_0\ne0$。求固定基频下二倍频振幅第一次在正距离处变为零的距离，再求其在前一次零点和起点的中点处的模。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 若初值任意且 $N>0$，证明 $2|b(z)|^2/N\in[0,1]$。在这个比例取 $1$ 的点上，两模方程是否还会让基频重新出现？使用初值唯一性说明。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 取 $A=\kappa=1$、$z=1/2$。给出命题 1.2 所保证的两种振幅误差上界，并说明还需不需要指定 $\delta$。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
