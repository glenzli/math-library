# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，若在 $r$ 接收，则

$$
L=cT\int_s^r\frac{dt}{t}=cT\log(r/s).
$$

令 $q=\exp(L/(cT))>1$，这个方程对每个 $s>0$ 都有唯一解 $R(s)=qs>s$。由命题 1.4，$1+z=a(qs)/a(s)=q$，故 $z=q-1$。

两个波峰的到达间隔为 $R(s+\delta)-R(s)=q\delta$，所以有限间隔比也等于 $q$。这一例恰好相等，是因为固定 $L$ 后，到达时刻是发射时刻的线性函数；并不是因为有限间隔可以普遍代替瞬时比值。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 由命题 1.2，固定 $s>0$ 后，$r>s$ 所能对应的站距是

$$
L(r)=
\begin{cases}
cT\log(r/s), & p=1,\\[3pt]
\displaystyle cT^p\frac{r^{1-p}-s^{1-p}}{1-p}, & p\ne1.
\end{cases}
$$

这个函数连续且严格递增，$r\downarrow s$ 时趋于零。若 $0<p<1$，$r^{1-p}$ 随 $r\to+\infty$ 趋于无穷；若 $p=1$，对数也趋于无穷。由中间值定理，这两种情形下所有 $L>0$ 都可达到。

若 $p>1$，令 $L_*=cT^p s^{1-p}/(p-1)$，则

$$
L(r)=L_*\left(1-\left(\frac sr\right)^{p-1}\right).
$$

有限的 $r>s$ 给出 $0<L(r)<L_*$，而 $r\to+\infty$ 时 $L(r)\to L_*$。因此可接收的范围恰为 $(0,L_*)$，上界不可取。对这个范围内的 $L$，解得 $r/s=(1-L/L_*)^{-1/(p-1)}$。由命题 1.4，

$$
z=\left(1-\frac{L}{L_*}\right)^{-p/(p-1)}-1,
$$

所以 $L\uparrow L_*$ 时 $z\to+\infty$。这是可接收信号的红移极限，不是在 $L_*$ 处收到了红移无穷大的光。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 发射时刻必须满足 $s<2T$。按命题 1.2，

$$
L(s)=cT\left(\frac{\pi}{4}-\arctan\frac{s-T}{T}\right).
$$

它随 $s$ 严格递减，连续地从 $s\to-\infty$ 时的极限 $3\pi cT/4$ 降到 $s\uparrow2T$ 时的极限 $0$。两端都不可取，因此有限发射时刻存在的范围是 $0<L<3\pi cT/4$。

由命题 1.4，

$$
1+z=\frac{2}{1+((s-T)/T)^2}.
$$

在 $s<2T$ 的条件下，分母小于、等于、大于 $2$，分别对应 $0<s<2T$、$s=0$、$s<0$。因为 $L(0)=\pi cT/2$，且 $L(s)$ 严格递减，所以

$$
\begin{array}{c|c}
\text{站距范围} & \text{红移符号}\\ \hline
0<L<\pi cT/2 & z>0\\
L=\pi cT/2 & z=0\\
\pi cT/2<L<3\pi cT/4 & z<0
\end{array}
$$

接收时刻和当时的膨胀率在这三种情形中都没有变。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 取 $\eta>0$ 使 $[r-\eta,r]\subset I$。当 $s$ 从 $r$ 向 $r-\eta$ 移动时，$c\int_s^r dt/a(t)$ 从零连续且严格地增大到一个正值。故对小于该正值的任意 $L>0$，由中间值定理和命题 1.2，存在唯一发射时刻 $s(L)\in(r-\eta,r)$。这个论证对任意足够小的 $\eta$ 成立，因而 $s(L)\to r$ 当 $L\downarrow0$。

由定义 1.5，$(1/a)'=-H/a$。用微积分基本定理和命题 1.4 得

$$
z(L)=\frac{a(r)}{a(s(L))}-1
=a(r)\left(\frac{1}{a(s(L))}-\frac{1}{a(r)}\right)
=a(r)\int_{s(L)}^r\frac{H(t)}{a(t)}\,dt.
$$

再用命题 1.2 将 $L$ 写成积分，得到

$$
\frac{z(L)}{D_{\mathrm r}(L)}
=\frac1c\,
\frac{\displaystyle\int_{s(L)}^r H(t)\,dt/a(t)}
{\displaystyle\int_{s(L)}^r dt/a(t)}.
$$

分式是以 $1/a(t)>0$ 为权的 $H$ 的平均值。它与 $H(r)$ 的差的绝对值不超过 $\sup_{t\in[s(L),r]}|H(t)-H(r)|$。由于 $H$ 连续且 $s(L)\to r$，这个上界趋于零。因此所求极限为 $H(r)/c$；若 $H(r)=0$，极限就是零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 指数模型中，若发射时刻为 $s<T$，命题 1.2 给出

$$
L=c\int_s^T e^{h(T-t)}\,dt=\frac{c}{h}\bigl(e^{h(T-s)}-1\bigr).
$$

当 $s$ 从 $T$ 向 $-\infty$ 移动时，右端从零连续且严格地增大到无穷，所以任意 $L>0$ 都对应唯一的发射时刻。由例题 1.8 的红移公式，$z_{\mathrm{exp}}=e^{h(T-s)}-1=hL/c$。

对幂律模型，发射时刻须在 $(0,T)$ 内。命题 1.2 给出 $L=cT^p\int_s^T t^{-p}\,dt$。当 $s\downarrow0$ 时，若 $0<p<1$，这个积分式趋于有限上界 $cT/(1-p)$，而任何 $s>0$ 得到的值都严格小于它；若 $p=1$，对数积分发散；若 $p>1$，$s^{1-p}$ 项使积分趋于无穷。由于站距随 $s$ 减小而连续、严格地增大，共同比较的范围在 $0<p<1$ 时是 $(0,cT/(1-p))$，在 $p\ge1$ 时是所有 $L>0$。

在共同范围内，设幂律模型的发射时刻为 $s_{\mathrm p}$。由练习 1.4 的积分式，且 $a_{\mathrm p}(T)=1$，

$$
z_{\mathrm p}
=\int_{s_{\mathrm p}}^T\frac{p/t}{a_{\mathrm p}(t)}\,dt
>\frac pT\int_{s_{\mathrm p}}^T\frac{dt}{a_{\mathrm p}(t)}
=\frac{hL}{c}=z_{\mathrm{exp}}.
$$

不等式严格，是因为 $s_{\mathrm p}<T$，并且在整个 $[s_{\mathrm p},T)$ 上都有 $p/t>p/T$，权重 $1/a_{\mathrm p}(t)$ 也始终为正。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 例题 2.7 中无损光度距离为 $9\ell$，无损通量是 $F_{\mathrm o}=P_{\mathrm e}/[4\pi(9\ell)^2]$。现在实测 $F_{\mathrm{obs}}=F_{\mathrm o}/4$，按定义 2.5 反解得到
$$
D_{\mathrm L,obs}
=\sqrt{P_{\mathrm e}/(4\pi F_{\mathrm{obs}})}
=2\sqrt{P_{\mathrm e}/(4\pi F_{\mathrm o})}
=18\ell.
$$
距离翻倍而非四倍，因为通量与距离平方成反比。题设没有改变光线方向和发射面面积与立体角的关系，按定义 2.3，理想几何上 $D_{\mathrm A}$ 仍为 $\ell$，并未变大。若由于变暗而无法实测角尺度，那是测量能见度问题，不是几何距离变了。定理 2.6 的无损假设在本题不成立，不能用它把新的表观光度距离和几何角直径距离强行等同。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** $H(t)\equiv h$，故对每个 $z\ge0$，命题 2.2 给出
$$
D_{\mathrm C}=\frac{cz}{h},\qquad T_{\mathrm{lb}}=\frac{\log(1+z)}h.
$$
于是由命题 2.4 与定理 2.6，
$$
D_{\mathrm A}=\frac ch\frac{z}{1+z},\qquad
D_{\mathrm L}=\frac ch z(1+z).
$$
直接核对：命题 1.4 给 $e^{-h(s-t_0)}=1+z$，而定义 2.1 的时间积分为
$$
c\int_s^{t_0}e^{-h(t-t_0)}dt
=\frac ch(e^{-h(s-t_0)}-1)=\frac{cz}h.
$$
在 $z=1$ 时，真实通量为 $P_{\mathrm e}/[4\pi D_{\mathrm C}^2(1+1)^2]$，除以错误的 $P_{\mathrm e}/(4\pi D_{\mathrm C}^2)$，得到 $1/4$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 将 $\mathcal H$ 代入命题 2.2：
$$
D_{\mathrm C}(z)=\frac c{H_0}\int_1^{1+z}v^{-m}\,dv
=\frac c{H_0}
\begin{cases}
\big((1+z)^{1-m}-1\big)/(1-m),&m\ne1,\\
\log(1+z),&m=1 .
\end{cases}
$$
当 $m=2$，它化为 $(c/H_0)z/(1+z)$，故 $D_{\mathrm A}=(c/H_0)z/(1+z)^2$。其导数为
$$
D_{\mathrm A}'(z)=\frac c{H_0}\frac{1-z}{(1+z)^3}.
$$
所以在 $0\le z<1$ 上递增，在 $z>1$ 上递减，最大值唯一在 $z=1$ 取到，是 $c/(4H_0)$。$D_{\mathrm C}$ 仍对 $z$ 严格递增；角直径距离的下降来自发射时尺度额外乘了 $1/(1+z)$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 用命题 2.2 比较两种 $D_{\mathrm C}$，差除以 $c$ 为
$$
\int_0^z\left(\frac1{\mathcal H_1(\zeta)}-\frac1{\mathcal H_2(\zeta)}\right)d\zeta.
$$
括号连续非负；两个回望时间的差是对同一括号再乘正权 $1/(1+\zeta)$ 后积分，符号相同。命题 2.4 与定理 2.6 在固定 $z$ 分别把共动距离乘上同一个正数 $1/(1+z)$ 与 $1+z$，所以角直径距离与光度距离也有同样的不等式。

若在 $[0,z]$ 上有一点使 $\mathcal H_1<\mathcal H_2$，连续性保证它在该区间内一段正长度的子区间也严格成立，即使这一点是端点。因此每个差都严格为正。若无这样的一点，两个膨胀率在 $[0,z]$ 上相等，四个差都为零。仅有 $H_0$ 相同，并不保证在积分所经过的整个区间相同。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 若实现了这条角直径距离律，依据命题 2.4，$D_{\mathrm C}(z)=(1+z)L_*ze^{-z}$。对 $z$ 求导并与命题 2.2 比较：
$$
\frac c{\mathcal H(z)}=D_{\mathrm C}'(z)=L_*e^{-z}(1+z-z^2).
$$
由于正有限的 $\mathcal H$ 要求右边严格为正，在非负红移上只能取 $0\le z<z_{\max}=(1+\sqrt5)/2$，且候选值为
$$
\mathcal H_*(z)=\frac{c e^{z}}{L_*(1+z-z^2)}.
$$
当 $z=z_{\max}$，右边导数为零，并不是某个正有限 $\mathcal H$ 能达到的值；继续到 $z>z_{\max}$ 则导数为负。

为证可实现性，把这个正光滑表达式保留在 $(-\eta,z_{\max})$ 上，其中 $\eta>0$ 足够小使 $\eta<1$ 且二次因子仍为正。定义
$$
\tau(z)=t_0-\int_0^z\frac{d\zeta}{(1+\zeta)\mathcal H_*(\zeta)}.
$$
$\tau'<0$，因此 $\tau$ 在其开像上有光滑反函数，记为 $z(t)$。令 $a(t)=(1+z(t))^{-1}$，则 $a(t_0)=1$、$a>0$，且由反函数导数，$a'/a=\mathcal H_*(z(t))>0$。这个 $a$ 可用命题 2.2，所得共动距离的导数恰为 $D_{\mathrm C}'(z)$，且在零红移都等于零，因此积分回到要求的 $D_{\mathrm C}$，再除以 $1+z$ 就回到给定 $D_{\mathrm A}$。这里的构造只要求一个平直的运动学模型，并不要求尺度因子来自第三章指定的成分方程。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 纯尘埃有 $\gamma=3/2$，纯辐射有 $\gamma=2$。在 $1+z=4$ 时，$\mathcal H(z)=H_0(1+z)^\gamma$ 分别给 $8H_0$ 和 $16H_0$。由推论 3.4，
$$
\begin{array}{c|c|c}
 & T_{\mathrm{lb}}(3) & D_{\mathrm C}(3)\\ \hline
\text{尘埃} & (1-4^{-3/2})/[(3/2)H_0]=7/(12H_0)
            & (2c/H_0)(1-4^{-1/2})=c/H_0\\[3pt]
\text{辐射} & (1-4^{-2})/(2H_0)=15/(32H_0)
            & (c/H_0)(1-4^{-1})=3c/(4H_0).
\end{array}
$$
在本书的归一化下，$D_{\mathrm C}$ 正是接收时的实际站距，故同样红移下纯尘埃模型的源站距更大；回望时间也更长。也可用练习 2.4 的比较法核对符号：对每个正红移，纯辐射模型的 $\mathcal H$ 更大，所以积分更小。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $w=-4/3$ 给 $\gamma=-1/2$。由定理 3.3，
$$
a(t)=\left(1-\frac{H_0}{2}(t-t_0)\right)^{-2},\qquad
-\infty<t<t_{\mathrm F}=t_0+\frac{2}{H_0}.
$$
因此未来剩余时间是 $2/H_0$，而 $q=\gamma-1=-3/2$，表示膨胀还在加速。对任一 $z\ge0$，令 $a(s)=1/(1+z)$，开正平方根后得
$$
1-\frac{H_0}{2}(s-t_0)=\sqrt{1+z},\qquad
T_{\mathrm{lb}}(z)=\frac2{H_0}(\sqrt{1+z}-1).
$$
每个有限 $z\ge0$ 都给出一个有限的 $s\le t_0$；取命题 1.2 给出的共动距离便有相应径向观测，在 $z=0$ 取零距离的连续极限。随着 $z\to\infty$，$s\to-\infty$，故回望时间无界。这与未来端点有限不矛盾，两者考查的是同一时间解的相反两端。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 命题 3.2 给
$$
q=\frac{\rho_{\mathrm m}+2\rho_{\mathrm r}}{2(\rho_{\mathrm m}+\rho_{\mathrm r})}
=\frac{\rho_{\mathrm m}}{\rho_{\mathrm m}+\rho_{\mathrm r}}\frac12
 +\frac{\rho_{\mathrm r}}{\rho_{\mathrm m}+\rho_{\mathrm r}}.
$$
所以它是 $1/2$ 与 $1$ 按当时密度加权的平均，两密度相等时 $q=3/4$。给定参数下，命题 3.5 给 $a=\Omega_{\mathrm r}/\Omega_{\mathrm m}=1/4$，故 $z=3$。此时
$$
\mathcal H(3)
=H_0(1/4)^{-2}\sqrt{1/5+(4/5)(1/4)}
=16H_0\sqrt{2/5}.
$$
再代入距离式，得到
$$
D_{\mathrm C}(3)=\frac{3c}{2H_0(1+\sqrt{2/5})},\qquad
D_{\mathrm L}(3)=4D_{\mathrm C}(3)=\frac{6c}{H_0(1+\sqrt{2/5})}.
$$
两密度相等并不等于两个成分对 $q$ 的加权数值相同：辐射的系数是 $1$，尘埃的是 $1/2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 记 $r=\Omega_{\mathrm r}$、$m=\Omega_{\mathrm m}=1-r$，其中 $r,m\in[0,1]$。由命题 3.2 和 3.5，年龄积分为
$$
T_{\mathrm{age}}=\frac1{H_0}\int_0^1\frac{u\,du}{\sqrt{r+mu}}.
$$
因为 $u\le r+mu\le1$（$0<u\le1$），被积函数夹在 $u$ 和 $\sqrt u$ 之间，故积分收敛，积分上下界分别是 $1/2$ 与 $2/3$。当 $0<r<1$，对 $0<u<1$ 两个界都严格；当 $r=1$，取下界；当 $r=0$，取上界。

若 $m>0$，换元 $v=\sqrt{r+mu}$，则 $du=2v\,dv/m$ 且 $u=(v^2-r)/m$，所以
$$
T_{\mathrm{age}}
=\frac{2}{H_0m^2}\int_{\sqrt r}^1(v^2-r)\,dv
=\frac{2(1-3r+2r^{3/2})}{3H_0(1-r)^2}.
$$
这一步在 $r=0$ 时可以先对正下限作换元再令下限趋零，所得相同。分子有因式 $(1-\sqrt r)^2(1+2\sqrt r)$，分母中的 $(1-r)^2=(1-\sqrt r)^2(1+\sqrt r)^2$。约分后
$$
T_{\mathrm{age}}=\frac{2(1+2\sqrt r)}{3H_0(1+\sqrt r)^2}.
$$
它在 $r=0$ 给出 $2/(3H_0)$，并在 $r\uparrow1$ 时趋于 $1/(2H_0)$。完全辐射的情形直接积分也是 $1/(2H_0)$，所以约分后的式子适用于两个纯成分端点，无须在 $r=1$ 处使用原来的零分母。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 尘埃为 $P_{\mathrm m}=0$，真空能量为 $P_\Lambda=-\rho_\Lambda$，故加速度式中 $\sum_j(\rho_j+3P_j)=\rho_{\mathrm m}-2\rho_\Lambda$。由密度规律，这个量除以正的总初始能量密度等于
$$
\Omega_{\mathrm m}a^{-3}-2\Omega_\Lambda.
$$
它随 $a>0$ 严格递减，由 $+\infty$ 趋向 $-2\Omega_\Lambda<0$。因 $a$ 随时间增加而且加速度式有负的系数，早期加速度为负，转折后为正，且只有一次转折。给定的两个分数在 $a(t_0)=1$ 给 $1/3-4/3=-1<0$，所以现在的加速度为正。解零点得
$$
a_{\mathrm{tr}}=\left(\frac{\Omega_{\mathrm m}}{2\Omega_\Lambda}\right)^{1/3}
=4^{-1/3},\qquad z_{\mathrm{tr}}=4^{1/3}-1.
$$
一般正参数下，转折在观察时刻之前恰当且仅当 $a_{\mathrm{tr}}<1$，即 $\Omega_{\mathrm m}<2\Omega_\Lambda$。等号对应现在，反向不等式对应未来转折，未来转折不能作为当前收到的某个过去发射事件。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 尘埃 $w=0$、$\gamma=3/2$，故现在 $R_{\mathrm p}=2c/H_0$，事件视界没有有限半径。辐射 $w=1/3$、$\gamma=2$，故 $R_{\mathrm p}=c/H_0$，事件视界也没有有限半径。两个模型的 Hubble 半径都为 $c/H_0$，因其定义只看当前 $H_0$。在纯辐射这个幂律中，Hubble 半径和粒子视界半径数值相同，但一个由当前退行速率定义，一个由整段过去的光路积分定义。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 沿入射径向零间隔曲线，在到达之前，
$$
\chi(t)=3-\int_1^t s^{-2/3}\,ds=3(2-t^{1/3}).
$$
所以它在 $t=8$ 到达原点，切片半径为 $R(t)=3(2t^{2/3}-t)$，在 $1\le t\le8$ 的导数为 $4t^{-1/3}-3$。开始时 $R'(1)=1>0$，且 $R(1)=3$ 比 $R_H(1)=c/H(1)=3/2$ 大。导数在 $t=(4/3)^3=64/27$ 由正变负，故最大切片半径是 $32/9$，此时按 (4.2) 正好有 $R=R_H$。共动半径却从头到尾在下降，局部的光速也没有变号。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 这里 $\gamma=\tfrac32(1-5/3)=-1$，所以第三章给
$$
a(t)=[1-H_0(t-t_0)]^{-1},\qquad t<t_+=t_0+1/H_0 .
$$
由 $\gamma<1$，现在粒子视界没有有限半径，而事件视界实际半径为 $c/[H_0(1-(-1))]=c/(2H_0)$。也可直接将 $1/a=1-H_0(t-t_0)$ 从 $t_0$ 积到 $t_+$ 验证。它是 $R_H(t_0)=c/H_0$ 的一半。这只给出正尺度时域内的未来可达界；积分终点本身不在模型中，不可把到达它当作可观测事件。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 这里 $1/a(t)=t_*/t$，其在 $t=0$ 附近与在无穷远的积分都按对数发散，所以两种视界都没有有限共动界。给定发射时刻 $s$ 和间距 $\chi$，到达时刻 $t$ 满足
$$
\chi=c t_*\log(t/s),\qquad t=s\exp\!\left(\frac{\chi}{ct_*}\right).
$$
只要 $\chi$ 有限，这个到达时刻就有限；但固定 $s,\chi>0$ 时它严格晚于 $s$，且随 $\chi$ 增大而迅速变晚。没有有限事件视界只说对每个有限间距最终有机会到达，不说在任意给定的较早期限内也能到达。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 在膨胀支上，以 $u$ 作为尺度因子积分，$ds/a(s)=du/[u^2H(u)]$。当 $u\downarrow0$ 时，有 $H(u)\ge H_0\sqrt{\Omega_{\rm m}}\,u^{-3/2}$，故 $1/(u^2H(u))\le u^{-1/2}/(H_0\sqrt{\Omega_{\rm m}})$，保证下端积分收敛。对大 $u$，记 $H_\infty=H_0\sqrt{\Omega_\Lambda}>0$，有 $H(u)\ge H_\infty$，因而上端被 $1/(H_\infty u^2)$ 控制，也收敛。$H(u)$ 随尺度递减至 $H_\infty$，所以对 $u\ge a$，$H_\infty\le H(u)\le H(a)$。由 $\int_a^\infty u^{-2}\,du=1/a$，得
$$
\frac{c}{H(a)}\le
R_{\mathrm e}(a)=ac\int_a^\infty\frac{du}{u^2H(u)}
\le\frac{c}{H_\infty}.
$$
两边趋于同一常数 $c/H_\infty$，给出所求极限。早期与晚期由不同成分控制，故两种视界都有限并不与单成分表相冲突。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 此时 $1+z=t_0/s$，所以 $\mathcal H(z)=H_0(1+z)$。令 $d=c/H_0$，得到 $\chi=d\log(1+z)$、$\sqrt{-K}=1/d$。由负曲率分支及 (5.3)，
$$
\begin{aligned}
D_{\mathrm M}&=d\sinh(\log(1+z))=\tfrac d2[(1+z)-(1+z)^{-1}],\\
D_{\mathrm A}&=\tfrac d2[1-(1+z)^{-2}],\\
D_{\mathrm L}&=\tfrac d2[(1+z)^2-1]=d(z+z^2/2).
\end{aligned}
$$
若误用平直关系 $D_{\mathrm M}=\chi$，光度距离就成了 $d(1+z)\log(1+z)$。对 $z>0$，因 $\sinh x>x$ 当 $x>0$，真实的横向距离及它换算出的光度距离都严格大于这个误值。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 两者有同样的 $\chi(z)$，且由 $\mathcal H(z)=H_0+O(z)$，得 $\chi(z)=(c/H_0)z+O(z^2)$。将 (5.4) 分别用于两个曲率再相减，
$$
D_{\mathrm M,1}(z)-D_{\mathrm M,2}(z)
=-\frac{K_1-K_2}{6}\left(\frac c{H_0}\right)^3 z^3+O(z^4).
$$
若仅 $H_0$ 相同，$\mathcal H_i'(0)$ 可以不同。展开倒数再积分得 $\chi_i=(c/H_0)z-[c\mathcal H_i'(0)/(2H_0^2)]z^2+o(z^2)$。因此 $\chi_1-\chi_2$ 本身就可能有非零的二阶项，未必等到纯曲率的三阶项才有差别。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 在 $\chi=\pi/(4\sqrt K)$ 与 $\chi=3\pi/(4\sqrt K)$，正弦值同为 $1/\sqrt2$，故 $D_{\mathrm M}$ 都等于 $1/\sqrt{2K}$。但 $\mathcal H D_{\mathrm M}'/c=S_K'(\chi)=\cos(\sqrt K\chi)$，在前一点是 $1/\sqrt2$、后一点是 $-1/\sqrt2$。平方量在两点相同；要分清是过最大横截面之前还是之后，需要知道光路上的位置，或者保留有初值和未平方导数的几何方程。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 令 $d=c/H_0$，则 $\mathcal H D'/c=1+z$，且 $D^2=d^2 z^2$。故
$$
K_{\mathrm{dist}}(z)=\frac{1-(1+z)^2}{d^2 z^2}
=-\frac{1}{d^2}\left(1+\frac{2}{z}\right).
$$
在任意 $z>0$，导数为 $2/(d^2 z^2)>0$，所以没有一个正长度的红移区间可使它等于常数。即使两份数据各自看起来平滑并满足近端一阶归一，它们也不能在同一个常曲率运动学模型的任何该类区间上同时成立。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 在拼接点左侧，$S_K$ 的值为 $1/\sqrt K$、导数为零，右侧常数具有同一值和导数，故拼接函数为 $C^1$。左侧满足正弦的平方恒等式；右侧导数为零，且 $K D^2=1$，因此平方式在全段成立，连拼接点也成立。但左侧二阶导数的极限为 $-K/\sqrt K=-\sqrt K$，右侧二阶导数恒为零，函数不是 $C^2$。正曲率的光球截面到半球后应开始收缩，不会卡在最大值。定理 5.2 要求二阶关系，在 $\chi$ 坐标即 $D_{\chi\chi}=-KD$，这在右侧常数段显然不成立；对真正的二阶方程从原点初值出发又有唯一解，故不会得到这个拼接。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 令 $\mathbf e_1$ 为第一个坐标方向的单位向量，取
$$
\phi=-\frac{4\pi G a^2\overline\mu}{k^2}D(t)\cos(kx_1),\qquad
\mathbf u=-\frac{a\dot D}{k}\sin(kx_1)\mathbf e_1.
$$
因为 $\Delta\cos(kx_1)=-k^2\cos(kx_1)$，势满足 Poisson 方程。速度散度为 $-a\dot D\cos(kx_1)$，故 $-a^{-1}\nabla\cdot\mathbf u=\partial_t\delta$。只余动量方程。其左端是 $-a(\ddot D+2H\dot D)\sin(kx_1)\mathbf e_1/k$，由 (6.3) 等于 $-(4\pi G a\overline\mu D/k)\sin(kx_1)\mathbf e_1$；后者正是 $-a^{-1}\nabla\phi$。这两场均没有零模。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 设 $D=A(t/t_\star)^{2/3}+B(t/t_\star)^{-1}$。给定初值分别化为 $A+B=d$ 与 $\tfrac23 A-B=t_\star e$。解得
$$
A=\tfrac35(d+t_\star e),\qquad B=\tfrac15(2d-3t_\star e).
$$
当 $e=0$ 且 $d>0$，初始时刻增长支占 $3/5$、衰减支占 $2/5$。开始时两支的斜率一正一负恰好抵消，这不表示增长支的系数为零。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 对线性动量方程取旋度。$H$ 只依赖时间，势梯度的旋度为零，故 $\partial_t\boldsymbol\zeta+H\boldsymbol\zeta=0$。这等价于 $\partial_t(a\boldsymbol\zeta)=0$，所以在固定共动位置上 $\boldsymbol\zeta(t)=a(t_0)\boldsymbol\zeta(t_0)/a(t)$。在固定时刻 $\nabla_{\mathbf r}=a^{-1}\nabla_{\mathbf x}$，均匀 Hubble 流 $H\mathbf r$ 的物理旋度也为零，于是对总物理速度求旋度得到 $a^{-1}\boldsymbol\zeta$，沿对应共动位置按 $a^{-2}$ 衰减。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 由 Poisson 方程，势系数为 $-4\pi G a^2\overline\mu D/|\mathbf k|^2$。背景质量密度满足 $\overline\mu\propto a^{-3}$，固定波矢后势系数只差一个常数便是 $a^{-1}D$。因此增长支 $D\propto a$ 给常量，衰减支 $D\propto a^{-3/2}$ 给 $a^{-5/2}$。前者并不矛盾：源是实际质量密度差 $\overline\mu D$，而共动 Poisson 方程还把物理坐标的二阶导数换成了共动导数，引入因子 $a^2$，两者结合在这个模态里正好抵消。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 乘上 $a^2$ 便得
$$
\frac{d}{dt}(a^2\dot D)=4\pi G a^2\overline\mu D.
$$
在 $D>0$ 的区间中，右端严格为正，所以若 $a(t_0)^2\dot D(t_0)\ge0$，任何稍晚时刻的 $\dot D$ 都严格为正，只要此前 $D$ 一直为正。假设 $D$ 有第一个零点，零点之前 $D$ 一直增加，因此达到该点前始终不低于 $D(t_0)>0$，由连续性矛盾。故在共同的模型时间区间后段始终严格增加。仅有 $D(t_0)>0$ 不够：纯尘埃的 $D(t)=(t/t_0)^{-1}$ 恒正却严格衰减。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** $dt/dy=(\dot y)^{-1}=\sqrt2\,y/(H_{\mathrm{eq}}\sqrt{1+y})$，在零附近可积。用 $z+1$ 代换积分变量，
$$
t(y)=\frac{\sqrt2}{H_{\mathrm{eq}}}\int_0^y\frac{z}{\sqrt{1+z}}\,dz
=\frac{\sqrt2}{H_{\mathrm{eq}}}
\left(\tfrac23(1+y)^{3/2}-2\sqrt{1+y}+\tfrac43\right).
$$
当 $y\downarrow0$，积分的被积函数与 $z$ 渐近相等，$t(y)\sim (\sqrt2/(2H_{\mathrm{eq}}))y^2$；当 $y\to\infty$，闭式的首项给 $t(y)\sim(2\sqrt2/(3H_{\mathrm{eq}}))y^{3/2}$。取反函数后，因为 $y=a/a_{\mathrm{eq}}$，早期 $a$ 正比于 $t^{1/2}$ 至主阶，晚期为 $t^{2/3}$；这对应辐射和尘埃各自主导背景的情形，而不是在 $y=1$ 突然切换。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 写 $s=\sqrt{1+y}$、$L(y)=\log[(s+1)/(s-1)]$。由 $s'=1/(2s)$，
$$
L'=\frac1{2s}\left(\frac1{s+1}-\frac1{s-1}\right)=-\frac1{ys}.
$$
再求导：
$$
\left(L-\frac{3s}{D_+}\right)'
=-\frac1{ys}-\frac{3}{2sD_+}+\frac{9s}{2D_+^2}
=\frac{-D_+^2-(3y/2)D_++(9y/2)s^2}{ysD_+^2}
=-\frac1{ysD_+^2}.
$$
最后一式用 $D_+=1+3y/2$ 和 $s^2=1+y$ 展开即可。$y\to\infty$ 时，$L\to0$ 且 $s/D_+\to0$。因此该函数就是从 $y$ 到无穷远的相应积分，乘回 $D_+$ 得所求式。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 记 $w(y)=1/(y\sqrt{1+y})$。它严格递减，$D_+$ 正，故 (7.2) 直接给 $D_->0$。再记 $R(y)=\int_y^\infty w(z)D_+(z)^{-2}\,dz$。因 $z>y$ 时 $w(z)<w(y)$，有
$$
R(y)<w(y)\int_y^\infty(1+3z/2)^{-2}\,dz=\frac{2w(y)}{3D_+(y)}.
$$
所以 $D_-'=\tfrac32 R-w(y)/D_+(y)<0$。这一导数不存在从正变负或从负变正的时刻；“衰减支”在此归一化下确实随膨胀一直递减。早期它的对数是 $\log(1/y)$，不能把符号换成 $\log y$ 而仍说这是同一个正基函数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 因 $y=a/a_{\mathrm{eq}}$，对 $\log a$ 微分就是 $y\,d/dy$。故
$$
f(y)=\frac{yD_+'(y)}{D_+(y)}=\frac{3y}{2+3y},\qquad
f(1)=\tfrac35,\qquad f'(y)=\frac{6}{(2+3y)^2}>0.
$$
在 $y\downarrow0$ 与 $y\to\infty$ 分别趋于 $0$ 与 $1$；只有在晚期才渐近到纯尘埃增长率。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 初值要求
$$
\begin{pmatrix}D_+(1)&D_-(1)\\D_+'(1)&D_-'(1)\end{pmatrix}
\binom A B=\binom 1 0.
$$
行列式为 $W(1)=-1/\sqrt2$，所以 $A=D_-'(1)/W(1)$，$B=-D_+'(1)/W(1)=3\sqrt2/2$。由练习 7.2，
$$
D_-'(1)=\tfrac32\log(3+2\sqrt2)-4/\sqrt2,\qquad
A=4-\tfrac{3\sqrt2}{2}\log(3+2\sqrt2).
$$
具体地，$s(1)=\sqrt2$，对 $D_+L-3s$ 求导得 $D_+' L-D_+/(ys)-3/(2s)$，在 $y=1$ 代入即可。$B\ne0$，所以不是纯增长支；初始斜率为零是两个基解的斜率互相抵消。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 当 $\Lambda_*=0$，$H(s)=\sqrt M\,s^{-3/2}$，故
$$
\int_0^a\frac{ds}{s^3H(s)^3}
=M^{-3/2}\int_0^a s^{3/2}\,ds=\frac{2 a^{5/2}}{5M^{3/2}}.
$$
乘式 (8.2) 的因子便得 $D_+=a$，所以 $f=d\log a/d\log a=1$。又 $\dot D_+=aH$、$\dot H=-(3/2)M a^{-3}$，故
$$
H\dot D_+-\dot H D_+
=aH^2+\tfrac32 M a^{-2}=\tfrac52 M a^{-2},
$$
与定理中的 Wronski 行列式相同。这里用的是时间导数；若改成对 $a$ 求导，行列式会多除以 $\dot a$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 加入 $C a^{-4}$ 后，$2H\dot H=(-3M a^{-4}-4C a^{-5})aH$，即
$$
\dot H=-\tfrac32M a^{-3}-2C a^{-4},\qquad
\ddot H=\bigl(\tfrac92M a^{-3}+8C a^{-4}\bigr)H.
$$
由于引力源仍只计尘埃，$4\pi G\overline\mu_{\mathrm m}=\tfrac32M a^{-3}$。三项相加，物质部分 $\tfrac92-3-\tfrac32$ 恰为零，辐射部分却留下 $4C a^{-4}H$，严格正。因此这个 $H$ 不再是扰动方程的一支解，设 $D=HR$ 后也不能消掉全部不含 $R$ 导数的项。辐射仍影响背景的近似模型应像第七章那样重新解。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 因 $\Omega_{\mathrm m}=1/(1+x)$、$x_N=3x$，有
$$
(\Omega_{\mathrm m})_N=-\frac{3x}{(1+x)^2}
=-3\Omega_{\mathrm m}(1-\Omega_{\mathrm m}).
$$
早期 $\Omega_{\mathrm m}=1-x+O(x^2)$、$h=-3/2+(3/2)x+O(x^2)$。将可微的早期展开 $f=1-cx+O(x^2)$ 代入 (8.3)，左侧各项依次为 $-3cx$、$1-2cx$、$1/2+(3/2-c/2)x$，各自未列的高阶项为 $O(x^2)$。右侧为 $3/2-(3/2)x+O(x^2)$，所以比较一次项，
$$
\tfrac32-\tfrac{11}2c=-\tfrac32,\qquad c=\tfrac6{11}.
$$
由 (8.5) 取对数再对 $N$ 求导也给同一系数。这里只是在早期的小 $x$ 展开中比较系数，不把它用于任意真空主导的时刻。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 写 $H_\Lambda=\sqrt{\Lambda_*}$、$I(a)=\int_0^a ds/(s^3H(s)^3)$，并记其有限正极限为 $I_\infty$。在高端，$H(a)=H_\Lambda+O(a^{-3})$，且
$$
I_\infty-I(a)=\frac{1}{2H_\Lambda^3 a^2}+O(a^{-5}).
$$
后式由把被积函数写成 $H_\Lambda^{-3}s^{-3}+O(s^{-6})$ 后逐项积分得到。于是
$$
D_\infty-D_+(a)
=\tfrac52M\bigl[(H_\Lambda-H(a))I_\infty+
                   H(a)(I_\infty-I(a))\bigr]
=\frac{5M}{4\Lambda_*}a^{-2}+O(a^{-3}).
$$
$H$ 自身的改变只在 $a^{-3}$ 阶出现，不是首项。要计算 $f$，直接对式 (8.2) 求 $a$ 导数，不能只凭一个未经导数验证的余项展开：
$$
a\,\frac{dD_+}{da}=\tfrac52M\left[aH'(a)I(a)+\frac1{a^2H(a)^2}\right]
=\frac{5M}{2\Lambda_*}a^{-2}+O(a^{-3}).
$$
由于 $D_+\to D_\infty>0$，所以 $f\to0$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 线性连续性方程给 $\Theta=-\partial_t\delta$。纯增长模态写成 $\delta=D_+(a)C(\mathbf x)$（取固定的实或复模态形状），因此
$$
\Theta/H=-\frac{1}{H}\frac{\dot D_+}{D_+}\delta=-f\delta .
$$
即使某位置恰有 $\delta=0$，这个乘法关系也成立，不必在该点除以 $\delta$。由 $f=d\log D_+/d\log a$，
$$
\frac{D_+(a_2)}{D_+(a_1)}
=\exp\left(\int_{a_1}^{a_2} f(a)\frac{da}{a}\right).
$$
命题 8.2 中 $Y=D_+/a$ 严格下降，即 $f-1=d\log Y/d\log a<0$。所以这条积分严格小于 $\log(a_2/a_1)$，相应增长倍数也严格小于纯尘埃的 $a_2/a_1$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 平移 $\mathbf s$ 只把 $\Theta$ 改为 $\Theta+\mathbf k_0\cdot\mathbf s$，以 $2\pi$ 为模仍均匀，故分布不变。将余弦写成两个指数，
$$
\delta_{\mathbf k_0}=(A/2)e^{i\Theta},\qquad
\delta_{-\mathbf k_0}=(A/2)e^{-i\Theta}.
$$
于是 $P_L(\pm\mathbf k_0)=L^3 A^2/4$，其他波矢的功率为零。高斯窗分别将两项的功率乘 $e^{-R^2|\mathbf k_0|^2}$，式 (9.3) 给方差 $A^2e^{-R^2|\mathbf k_0|^2}/2$。它也等于平滑后的余弦幅度的平方除以二，不依赖于选哪一个空间位置。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 因 $D_+(a),D_-(a)$ 可取实值，展开模平方得到
$$
P_L(\mathbf k,a)=L^3\left[
D_+^2\mathbb E|U_{\mathbf k}|^2+D_-^2\mathbb E|V_{\mathbf k}|^2
+2D_+D_-\operatorname{Re}\mathbb E(U_{\mathbf k}\overline{V_{\mathbf k}})
\right].
$$
交叉项不一定为零，也不一定正。在纯尘埃模型取 $D_+=a,D_-=a^{-3/2}$ 且 $V_{\mathbf k}=-U_{\mathbf k}$，其中 $\mathbb E|U_{\mathbf k}|^2>0$。那么 $a=1$ 时系数和功率均为零；$a>0,a\ne1$ 时，$a-a^{-3/2}\ne0$，功率严格正。用参考时刻 $a=1$ 的零功率乘任意有限的公共倍率，不可能得到后面的正功率，故不能套用式 (9.2)。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 记 $c_0=b^2+R^2>0$，平滑之后的谱是 $A e^{-c_0|\mathbf k|^2}$。各坐标的傅里叶积分分别给 $\int_{\mathbb R}e^{-c_0 k_i^2-ik_i r_i}dk_i=\sqrt{\pi/c_0}\,e^{-r_i^2/(4c_0)}$，故两点相关为
$$
C_R(\mathbf r)=\frac{A}{(4\pi c_0)^{3/2}}e^{-|\mathbf r|^2/(4c_0)} .
$$
令 $\mathbf r=0$ 得方差 $A/(4\pi(b^2+R^2))^{3/2}$。当 $R=b$ 时，$c_0$ 由不另平滑时的 $b^2$ 变为 $2b^2$，方差比是 $2^{-3/2}$；相同的指数宽度增加也能从相关函数的位置变量中读到。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 由式 (9.5)，方差随 $R$ 按 $R^{-(n+3)}$ 缩放。$n=-2$ 时，尺度加倍使方差乘 $1/2$、均方根乘 $1/\sqrt2$；$n=1$ 时则分别乘 $1/16,1/4$。在 $n=-3$ 时，(9.4) 的被积函数在 $k\downarrow0$ 与常数乘 $1/k$ 渐近，这一端的对数发散便无法通过任何有限正 $R$ 的高斯窗去掉，因为窗在 $k=0$ 的值始终是 $1$。要让这个理想模型得到有限方差，应改低波数模型或另设低波数截止，而不是只继续增大平滑尺度。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 两个窗的倍率相乘为
$$
e^{-R_1^2|\mathbf k|^2/2}e^{-R_2^2|\mathbf k|^2/2}
=e^{-(R_1^2+R_2^2)|\mathbf k|^2/2},
$$
所以等效半径为 $\sqrt{R_1^2+R_2^2}$。共同的增长因子在每个模态里只是再乘一个标量，与窗倍率的乘法次序可换。若增长因子改为确定的 $D_{\mathbf k}$，它仍不耦合不同波矢，因此和窗依旧逐项交换。但方差中的每项要另乘 $|D_{\mathbf k}|^2$，通常不能提到求和或积分外；不同的窗口会按不同权重平均这些倍率。交换顺序是逐模态对角性的问题，是否有共同方差倍率则另外取决于各模式的增长是否相同。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 直接积分得 $\widehat w_L(s)=\sin(sL/2)/(sL/2)$，在 $s=0$ 按连续延拓取 $1$，也是窗总质量。基准宽度一的窗是单位长度的指示函数，平方积分为一，所以 $LP_{w_L}(k)\to P(k,0)$，前提是该径向截面有界并在零点连续。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 薄窗极限分母中根号的量为 $\sqrt{\sigma^2/2}$；$L=\sigma$ 时分母相应为 $\sqrt{3\sigma^2/2}$。其余因子相同，故功率之比 $1/\sqrt3$。横向波数的因子 $A(k)$ 不改变此比。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** (10.2) 未用 $\int w=1$，仍成立。因为 $\widehat w(0)=0$，对每个固定 $s$ 有 $|\widehat w(Ls)|^2\to0$；仍以 $\|w\|_1^2P(k,s)$ 作为可积控制，故薄窗极限为零。两个很薄且归一的窗口相减，才出现这个零，而不是任一单窗的功率都趋零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $w(z-d)$ 的变换是 $e^{-isd}\widehat w(s)$，相位模为一，故 (10.2) 的每项完全不变。这个论断不要求固定横向波数的谱截面为偶函数；径向平移只改相位的事实已经足够。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 两谱在 $s=0$ 都是 $A(k)$，故同一窗的厚窗归一化极限均为 $A(k)\|w\|_2^2$。薄窗极限分别是 $A(k)\sqrt\pi/(2\pi)$ 与 $A(k)\sqrt\pi/(4\pi)$，比为 $2:1$（当 $A(k)>0$）。因此在有功率的横向波数，只留厚窗极限分不开二者，把薄窗极限也保存则可区别这两例。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 比值为 $e^{-d^2/(4B)}$，把指数设为 $-1$ 得 $d=2\sqrt{B}=2\sqrt{L^2+\sigma^2/2}$。在 $\sigma$ 固定时，增加 $L$ 会把该位移推大；这里只对比归一化衰减，未说零位移的功率也变大。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 薄窗中 $|\widehat w_L|^2\to1$，在有限谱区间可交换极限和积分。得 $C(d)=(A/\pi)\sin(Kd)/d$、$C(0)=AK/\pi$，归一比为 $\sin(Kd)/(Kd)$（零处取一）。例如 $d=3\pi/(2K)$ 时比值为 $-2/(3\pi)<0$。原谱非负并不排除相隔两层的互谱为负。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 在 $[-R,R]$ 上可取 $b=e^{-L^2R^2/2}$，故因子为 $\sqrt{2\pi}e^{L^2R^2}$。窗口虽无零频段，远端乘子却迅速趋零，逐步扩展恢复带宽会使这个界的放大因子无界；11.2 节最后的高频谱差也说明不存在一个无带宽限制的统一常数。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 用偶性，逆变换为 $\pi^{-1}\int_0^K(1-s/K)\cos(sz)\,ds$。分部积分得 $(1-\cos Kz)/(\pi K z^2)$，在 $z=0$ 连续取 $K/(2\pi)$。它实、非负，且远处 $O(z^{-2})$，所以可积；由 Fourier 反演，它的变换正是所给连续三角窗。取 $p_1(s)=e^{-s^2}$ 与 $p_2(s)=e^{-s^2}+\mathbf1_{\{K+1<|s|<K+2\}}$。两截面皆非负可积；不同部分在窗为零的区间，故乘窗平方后相同，所有 $C(d)$ 均相同。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 两窗变换为 $e^{-isd_1}\widehat w(s)$ 和 $e^{-isd_2}\widehat w(s)$；(11.1) 中前一个取共轭、后一个原样，因此乘积为 $|\widehat w(s)|^2e^{-is(d_2-d_1)}$，其中只含间距。交换窗口会使间距取反，故互谱取复共轭；当径向谱截面是偶函数时它本来是实数，于是交换不改变数值。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $P_0=1$ 给 $j_0(t)=\sin t/t$；$P_1(u)=u$ 使 $j_1(t)=-j'_0(t)=\sin t/t^2-\cos t/t$，其中求导可在固定的有限区间内移入积分。由积分在零处直接计算 $j_0(0)=1,j_1(0)=0$，也可由上述式子的极限得到。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 半径零时所有方向看到同一个随机量 $\delta(0)$。因为 $Y_{00}=1/\sqrt{4\pi}$，所以 $a_{00}=\sqrt{4\pi}\delta(0)$，对 $\ell>0$ 的系数全为零。故 $C_0(0,0)=4\pi\,\mathbb E|\delta(0)|^2$。在谱公式中同样看到这一点：$j_\ell(0)$ 由 $P_\ell$ 与常数的正交性给 $\mathbf1_{\{\ell=0\}}$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 任取 $k_*>0$，设 $r=\pi/(2k_*)$、$s=3\pi/(2k_*)$。此时 $j_0(k_*r)>0$ 但 $j_0(k_*s)<0$；连续性保证在 $k_*$ 附近的小正波数区间仍异号。取 $\mathcal P$ 为此区间的指示函数，(12.3) 的被积式在该区间严格负，其余为零，故 $C_0(r,s)<0$。它不违反自谱非负，因为这是两个不同窗的互谱。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 径向核线性，所以差图角谱为
$$
C_\ell(W,W)+C_\ell(V,V)-2\operatorname{Re} C_\ell(W,V)
=\frac2\pi\int_0^\infty k^2\mathcal P(k)\,|J_\ell^W(k)-J_\ell^V(k)|^2\,dk.
$$
它恰为零，当且仅当两个核关于测度 $k^2\mathcal P(k)\,dk$ 几乎处处相等。原来的径向窗无须逐点相等：谱中没有的波数对这个角模态无贡献。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 将 $C_\ell(r,r)$ 代入，把非负项的和移入积分。由平面波的 Parseval 公式，$\sum_\ell(2\ell+1)j_\ell(kr)^2=1$，所以结果是
$$
\frac1{2\pi^2}\int_0^\infty k^2\mathcal P(k)\,dk .
$$
这正是把 (12.1) 设 $x=y$ 并完成球坐标角积分后的点方差。壳半径的改变只重新分配不同角尺度的贡献，不会改变局部同一统计场的方差。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $P_0=1$，积分给 $i_0(\kappa)=(e^\kappa-e^{-\kappa})/(2\kappa)=\sinh\kappa/\kappa$。故
$$
C_0(r,s)=4\pi\sigma^2 e^{-(r^2+s^2)/(2L_c^2)}\frac{\sinh\kappa}{\kappa}.
$$
当 $\kappa=0$，商用连续极限一，直接积分也给 $i_0(0)=1$。若一壳在原点，它在角度上恒定，其他角阶的互谱全为零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 式 (13.2) 给 $i_0=1+O(\kappa^2)$、$i_1=(\kappa/3)(1+O(\kappa^2))$、$i_2=(\kappa^2/15)(1+O(\kappa^2))$。两比值中的共同指数都消去，所以 $C_1/C_0\sim\kappa/3$、$C_2/C_0\sim\kappa^2/15$。一壳在原点则 $\kappa=0$，$i_\ell(0)=\mathbf1_{\{\ell=0\}}$，只剩单极互谱。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 三个谱的 $\kappa$ 分别为 $rs/L_c^2,r^2/L_c^2,s^2/L_c^2$；第一者是其余两者的几何平均，因此标准化后 (13.5) 的 $1/\kappa$ 因子完全抵消。径向因子只在互谱中出现，等于 $e^{-d^2/2}$。角向指数相除后为
$$
\exp\!\left[\frac{\ell(\ell+1)L_c^2}{4}
                 \left(\frac1r-\frac1s\right)^2\right]\longrightarrow1 .
$$
这是因为 $\ell=O(r/L_c)$、$s-r=dL_c$ 且 $s/r\to1$，所以指数为 $O((L_c/r)^2)$。三个余项都趋零，故极限为 $e^{-d^2/2}$。归一化并没有消去两个壳的物理分离。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 同壳的 $\kappa=(r/L_c)^2$，于是 $\ell/\sqrt\kappa\to t$。式 (13.4) 在分子给 $e^{-t^2/2}$、在零阶分母给一，公共因子消去，所以比值趋 $e^{-t^2/2}$。比值一半要求 $t^2/2=\log2$，即 $t=\sqrt{2\log2}$。这给出在角阶约 $\sqrt{2\log2}\,r/L_c$ 处的半功率尺度，是一个随壳持续变大的角阶。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 由 $P_1(u)=u$，$i_1$ 正是 $i_0$ 对 $\kappa$ 的导数，故 $i_1=(\kappa\cosh\kappa-\sinh\kappa)/\kappa^2$。对 $\kappa>0$ 作比，
$$
\frac{i_1}{i_0}=\coth\kappa-\frac1\kappa
=1-\frac1\kappa+\frac{2}{e^{2\kappa}-1}
=1-\frac1\kappa+O(e^{-2\kappa}).
$$
这个固定低阶的修正只是 $1/\kappa$，并不与 $\ell$ 在 $\sqrt\kappa$ 尺度上出现的有限衰减矛盾。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 记 $J=1+\epsilon\partial_3 q$。按可逆换元，
$$
\int_{\rm box}\delta_{\rm s,\epsilon}(\mathbf s)\,d^3\mathbf s
=\int_{\rm box}[(1+\epsilon d_{\rm g})-J]d^3\mathbf x
=\epsilon\int_{\rm box}(d_{\rm g}-\partial_3 q)\,d^3\mathbf x .
$$
周期使导数项积分零，假设又使第一项零。正密度本身的总数守恒与坐标 Jacobian 的积分等于盒体积，两者都在这条等式里。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 只有 $s_3=x_3-(\epsilon f/k)\sin(kx_3)$ 改动，所以 $J=1-\epsilon f\cos(kx_3)$，$|\epsilon f|<1$ 足够保证严格正。精确关系为
$$
1+\delta_{\rm s,\epsilon}(\mathbf s)
=\frac{1+\epsilon b\cos(kx_3)}{1-\epsilon f\cos(kx_3)}.
$$
一阶展开并以 $x_3=s_3+O(\epsilon)$ 替换，得到 $\epsilon(b+f)\cos(ks_3)+O(\epsilon^2)$。正的密度波旁，$f>0$ 使 Jacobian 变小而不是变大。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 取 $\mathbf U=(k_3,0,-k_1)\sin(\mathbf k\cdot\mathbf x)$，其散度为 $(k_1 k_3-k_3 k_1)\cos(\mathbf k\cdot\mathbf x)=0$，但 $\partial_3 q=-k_1k_3\cos(\mathbf k\cdot\mathbf x)/(aH)$ 非零。可以将这份场加到任何满足给定散度的场而不改连续性方程，却改变红移的 Jacobian。因此是「速度的非零 Fourier 系数平行于波矢」失效了，坐标数目守恒仍成立。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $D_+\propto a$ 给 $f=1$。三个倍率 $b+f\mu^2$ 分别是 $2,\ 7/3,\ 3$。功率乘振幅倍率的平方，且假定同一波数的实空间功率与方向无关，故轴向功率与横向功率之比是 $3^2/2^2=9/4$。它不是振幅比 $3/2$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 坐标是平移 $\mathbf s=\mathbf x+\epsilon q_0\mathbf e_3$，Jacobian 恰为 $1$，因此 $\delta_{\rm s,\epsilon}(\mathbf s)=\delta_{\rm g,\epsilon}(\mathbf s-\epsilon q_0\mathbf e_3)$。Fourier 系数为 $e^{-i\epsilon q_0 k_3}\widehat{\delta_{\rm g,\epsilon}}(\mathbf k)$。共同平移可改变相位，但乘的因子绝对值为 $1$，模平方完全不变。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 代入命题 15.1，$P_0/P_{\rm m}=83/15$、$P_2/P_{\rm m}=68/21$、$P_4/P_{\rm m}=8/35$。在 $\mu=1$ 三个 Legendre 值皆为一，故相加是 $(581+340+24)/105=9$。这正是 $(b+f)^2=9$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 两个谱分别为 $(b+f)^2P_{\rm m}$ 与 $b^2P_{\rm m}$。在 $b>0,f\ge0$ 时，取正平方根得
$$
\beta=\sqrt{P_{\rm s}(k,1)/P_{\rm s}(k,0)}-1.
$$
已知横向谱只是已知 $b^2P_{\rm m}$ 这一组合；任意缩放 $(b,f,P_{\rm m})\mapsto(cb,cf,c^{-2}P_{\rm m})$ 同时保持两个观测不变，故若无独立归一化就不能分别识别。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 记谱为 $C_0+C_1 u+C_2 u^2$、$u=\mu^2$，给定读数依次为 $Y_0,Y_{1/2},Y_1$。唯一插值给
$$
C_0=Y_0,\qquad
C_2=2(Y_1-2Y_{1/2}+Y_0),\qquad
C_1=Y_1-Y_0-C_2 .
$$
由 15.1 节的展开，三个多极是 $C_0+C_1/3+C_2/5,\ 2C_1/3+4C_2/7,\ 8C_2/35$。若允许更高次项，例如添加 $u(u-\tfrac12)(u-1)$ 的任意倍，在三读数上完全看不出来，却会改变真实角谱的 Legendre 投影，所以该反解不再唯一。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 当 $f=0$，只有 $P_0=b^2P_{\rm m}$，且 $j_0(t)=\sin(t)/t$，得到
$$
\xi_{\rm s}(r)=\frac{b^2}{2\pi^2}\int_0^\infty
k^2P_{\rm m}(k)\frac{\sin kr}{kr}\,dk .
$$
一般 $f$ 下，球 Bessel 的积分定义给 $j_0(0)=1$、$j_\ell(0)=0$ 对 $\ell>0$，后者来自 $L_\ell$ 对常数正交。各 $j_\ell$ 由其积分定义一致有界，且谱可积，故可用支配收敛；$r\to0$ 时只剩单极。零间距极限没有方向。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** $L_6(\mu)$ 的最高次项是 $(231/16)\mu^6$，而 $L_0,L_2,L_4$ 的次数更低。故 $\mu^6$ 展开中的第六阶系数恰为 $16/231$，所给额外项对 $P_6$ 的贡献是 $16 A(k)/231$。若可靠观测到非零的 $P_6$，仅靠本章的四次角谱不可能描述它；但测到该项并不能单独确定多出的效应是非线性速度、几何、窗口还是别的建模残差。

</div>
