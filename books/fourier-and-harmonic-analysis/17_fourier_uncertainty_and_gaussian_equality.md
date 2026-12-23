# 第十七章　位置和频率的平方宽度能同时缩小吗

把一团波形压窄，会把它的频率摊开。上一章用缩放看见了方向相反的幂，但缩放只能比较同一形状的波形。真正的问题是：允许改变所有形状，位置与频率的乘积有无共同下界？什么波形正好碰到下界？一个看上去同样窄的波包，能不能仅因相位不同而变宽？

本章把两个宽度写成平方积分，用一次分部积分固定两个向量内积的虚部。实部则衡量位置与局部相位变化是否一起增减。由此不但得到不确定性下界和全部等号情形，还能精确算出二次相位给频率宽度增加了多少。

## 17.1 两个宽度共享一个不能消掉的虚部

沿用 Fourier 变换中的 $e^{-2\pi i x\xi}$。设 $f\in L^2(\mathbb R)$、$\|f\|_2=1$，且 $xf\in L^2$、$\xi\widehat f\in L^2$。把 $|f|^2dx$ 和 $|\widehat f|^2d\xi$ 看成两边的质量分布。用 $a=\int x|f(x)|^2dx$、$b=\int \xi|\widehat f(\xi)|^2d\xi$ 表示中心，记
$$
\sigma_x^2=\int (x-a)^2|f(x)|^2\,dx,\qquad
\sigma_\xi^2=\int (\xi-b)^2|\widehat f(\xi)|^2\,d\xi .
$$
两中心由 Cauchy–Schwarz 有限。两方差都正，因为平方可积函数不能把全部质量放在单点上。

内积取第一格线性，$\langle u,v\rangle=\int u\overline v$。令 $Xf=xf$、$Df=\mathcal F^{-1}(\xi\widehat f)$、$U=(X-a)f$、$V=(D-b)f$。对光滑紧支撑函数，分部积分给 $Df=f'/(2\pi i)$。对一般 $f$，这仍是在弱导数意义下的等式：对任意 $\phi\in C_c^\infty(\mathbb R)$，以 Plancherel 和 $\widehat{\phi'}=2\pi i\xi\widehat\phi$ 得 $\langle f,\phi'\rangle=-\langle 2\pi i Df,\phi\rangle$。反过来，若 $f$ 有 $L^2$ 弱导数，把测试推广到 Schwartz 函数（乘远端截断后在函数及一阶导数的 $L^2$ 中逼近），同一配对给 $\widehat{f'}=2\pi i\xi\widehat f$ 的分布等式，因此 $\xi\widehat f\in L^2$。

**引理 17.1（交换所留下的虚部）。** 在上述假设下，
$$
\operatorname{Im}\langle U,V\rangle=-\frac1{4\pi}.
$$

**证明。** 先对 $C_c^\infty$ 中的函数计算。中心化只从 $\langle Xf,Df\rangle$ 中减去实数，因为 $\langle Xf,f\rangle$、$\langle Df,f\rangle$ 各为实数。由分部积分，
$$
2\operatorname{Re}\int x f\,\overline{f'}\,dx
=\int x (|f|^2)'\,dx=-\|f\|_2^2.
$$
于是 $\operatorname{Im}\langle Xf,Df\rangle=(2\pi)^{-1}\operatorname{Re}\int xf\,\overline{f'}=-\|f\|_2^2/(4\pi)$。为了推广到原函数，不需要假定逐点边界值。先取光滑截断 $\chi(x/R)$，在 $f$、$xf$、$f'$ 各自的 $L^2$ 中趋近原量：导数产生的额外项 $\chi'(x/R)f/R$ 的范数至多为 $\|\chi'\|_\infty\|f\|_2/R$。再对截断所得紧支撑函数作光滑化，函数和弱导数按 $L^2$ 收敛；因对每个固定 $R$ 的支撑都在同一有界区间内，乘 $x$ 后也按 $L^2$ 收敛。取对角逼近即可在三个范数中同时通过极限，得到所求公式。

## 17.2 不确定性界的全部等号

定义实协方差 $C=\operatorname{Re}\langle U,V\rangle$。它是两个算子的对称二阶量，不是把位置与频率假定成一个已经给定的联合概率分布。由 Plancherel，$\|V\|_2=\sigma_\xi$，同时 $\|U\|_2=\sigma_x$。

**定理 17.2（含协方差的不确定性界）。** 对上述归一化波形，
$$
\sigma_x^2\sigma_\xi^2-C^2\ge\frac1{16\pi^2},\qquad
\sigma_x\sigma_\xi\ge\frac1{4\pi}.
$$
第一式取等当且仅当 $f$ 是下面的二次相位 Gaussian 之一：
$$
f(x)=K\exp\bigl(-\pi t(x-a)^2+i\pi c(x-a)^2+2\pi i b x\bigr),
\quad t>0,\ c\in\mathbb R,\quad |K|=(2t)^{1/4}.
$$
$a,b$ 为任意实数。第二式取等正好对应上式中的 $c=0$。

**证明。** 引理 17.1 和 Cauchy–Schwarz 给
$$
\sigma_x^2\sigma_\xi^2\ge|\langle U,V\rangle|^2=C^2+\frac1{16\pi^2}.
$$
第一式取等当且仅当 $V=\gamma U$，且由于内积第一格线性，
$$
\gamma=\frac{\langle V,U\rangle}{\sigma_x^2}
=\frac{C+i/(4\pi)}{\sigma_x^2}.
$$
于是 $f'=2\pi i[b+\gamma(x-a)]f$ 作为弱等式成立。把 $f$ 乘上 $\exp(-2\pi i b x-i\pi\gamma(x-a)^2)$；这个乘子及其导数在每个紧区间有界，局部弱乘积法则使所得函数的弱导数为零，因而它几乎处处等于同一个常数。后一个结论可由局部光滑化看出：内缩后的任意有限区间上，光滑化的导数为零，向原函数的局部积分收敛把常数性传给原函数，再用重叠区间拼接。令 $t=\operatorname{Im}\gamma>0$、$c=\operatorname{Re}\gamma$ 即得所列形状，规范化给 $|K|=(2t)^{1/4}$。

反之，该形状使位置中心为 $a$，且直接微分有 $(D-b)f=(c+it)(x-a)f$；配对 $f$ 得频率中心确为 $b$。所以第一式取等，实协方差为 $c\sigma_x^2$。第二式要取等还需 $C=0$，亦即 $c=0$。

**例 17.3（同一条钟形包络，两种谱宽）。** 取 $f_c(x)=2^{1/4}\exp(-\pi x^2+i\pi c x^2)$。所有 $c$ 下 $\sigma_x^2=1/(4\pi)$，但 $Df_c=(c+i)xf_c$，故 $\sigma_\xi^2=(1+c^2)/(4\pi)$。二次相位不改变位置密度；它造成的频率方差增量恰为 $c^2/(4\pi)$。含协方差的不等式仍然取等，而不含协方差的乘积界，只有 $c=0$ 才取等。

## 17.3 先消掉线性倾斜，再测剩下多少频宽

**命题 17.4（去二次相位是一次最小二乘）。** 对任意实数 $c$，令
$$
f_c(x)=e^{-i\pi c(x-a)^2}f(x).
$$
其两中心仍是 $a,b$，且仍满足本章的二阶矩条件。设其频率方差为 $\sigma_\xi^2(c)$，则
$$
\sigma_\xi^2(c)=\sigma_\xi^2-2cC+c^2\sigma_x^2.
$$
唯一使之最小的是 $c=C/\sigma_x^2$，最小频率方差为 $\sigma_\xi^2-C^2/\sigma_x^2$，且在该相位下新协方差为零。

**证明。** 位置密度不变。用乘积法则，$(D-b)f_c=e^{-i\pi c(x-a)^2}(V-cU)$。由于 $U,V$ 都平方可积，这给出 $f_c$ 的 $L^2$ 弱导数及频率二阶矩有限。配对 $f_c$ 后积分值为 $\langle V-cU,f\rangle=0$，因而频率中心仍为 $b$。取平方范数即得多项式；实协方差相应变为 $\operatorname{Re}\langle U,V-cU\rangle=C-c\sigma_x^2$。因 $\sigma_x^2>0$，配方给出唯一最小点。

所以含 $C$ 的界并不改变“窄的极限”，而是把可由二次相位人为加上的那部分频宽扣掉。截断波形有时连频率二阶矩都不存在；此时不能借有限的支撑宽度冒充有限的 $\sigma_\xi$。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1（平移、调制、等质量缩放）。** 对 $\lambda>0$、$\alpha,\beta\in\mathbb R$，取 $g(x)=\lambda^{1/2}e^{2\pi i\beta x} f(\lambda(x-\alpha))$。求 $g$ 的两个中心、两个方差及 $C$，指出什么量不变。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2（中心可调、宽度可选）。** 给定位置中心 $a_0$、频率中心 $b_0$ 和两个正标准差 $s,r$，假定 $sr\ge1/(4\pi)$。构造一个在定理 17.2 第一式取等的波形，其中心及标准差正是这些指定值。问有几种可取的二次相位参数。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3（有一个节点的波包）。** 将 $x e^{-\pi x^2}$ 乘常数归一化为 $f$。证明 $\sigma_x^2=\sigma_\xi^2=3/(4\pi)$，$C=0$，并给出它与乘积下界的比值。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4（硬截断的宽度陷阱）。** 对 $f=(2a)^{-1/2}\mathbf 1_{[-a,a]}$，$a>0$，求中心及位置方差，证明频率二阶矩无穷。再判断频率分布的一阶绝对矩是否有限。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5（只许去一个有上限的相位）。** 在命题 17.4 的设置下给定 $L\ge0$，限定 $|c|\le L$。求最优 $c$ 及最小频率方差，并把它与无限制最小方差比较。

</div>
